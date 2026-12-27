import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 85837127663781805736230924) (lf 810731499300421656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758931077) (lf 93467883945996) (lf 13758931077) (lf 13758931077)) (lf 13429788193594113032268)) (node (node (lf 110510650499207) (lf 927848735823216664) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 981870486713892892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167947789) (lf 101167015591986) (lf 5167947789) (lf 5167947789)) (lf 2023639)) (node (node (lf 11745222795) (lf 117658683621420) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 1080976068271767592) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839069209) (lf 107764488110136) (lf 5839069209) (lf 5839069209)) (lf 3227907)) (node (node (lf 1677910035) (lf 1135039058432458864) (lf 1677910035) (lf 1677910035)) (node (lf 11584825526706189451290) (lf 9298077846437966217268) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1990819) (lf 3473719))) (node (node (node (lf 1597575) (lf 3277175) (lf 1597575) (lf 1597575)) (node (lf 121508719730829) (lf 7527082313574408159256) (lf 121508719730829) (lf 121508719730829)) (node (lf 7896134315035445444742) (lf 8117414146134136815628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911055)) (node (node (lf 5033517067) (lf 878297595318222876) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 7600959364060951412764) (lf 129205167022219) (lf 129205167022219)) (node (lf 1504262753983447054) (lf 127555697705016) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 2056315)) (node (node (lf 9731956873) (lf 1080959579020197934) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025301) (lf 900818886352863276) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 134153036005436) (lf 138003407790235) (lf 138003407790235)) (lf 3375377)) (node (node (lf 7896026202252887867526) (lf 900799095143464976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126003273486385306) (lf 7896125307828606435400) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7449927719) (lf 3260741))) (node (node (node (lf 13221568645) (lf 89619861667856) (lf 13221568645) (lf 13221568645)) (node (lf 1269903) (lf 8043681219631762702360) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 101165002326036) (lf 128106595131529) (lf 128106595131529)) (lf 16443662547)) (node (node (lf 24740957921293) (lf 10939105320) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 113254932512808) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 134153572876356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615733)) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 927851479636181036) (lf 101717107957911) (lf 101717107957911)) (lf 16980353243) (lf 3490077)) (node (node (lf 720660063086346376) (lf 7896017190651223769104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091067) (lf 6936606350433440595976) (lf 16980091067) (lf 16980091067)) (lf 62129453998121) (lf 3490127))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 13355901063) (lf 13355901063)) (node (lf 352291) (lf 810733698323644444) (lf 352291) (lf 352291)) (node (lf 129207314784459) (lf 107763280150566) (lf 129207314784459) (lf 129207314784459)) (lf 16443662517)) (node (node (lf 702640716170477700) (lf 138549404860456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30240126951443) (lf 900819985864507432) (lf 30240126951443) (lf 30240126951443)) (node (lf 134155184144532) (lf 134155988795496) (lf 134155184144532) (lf 134155184144532)) (lf 1056891)) (node (node (lf 10182836931263069331460) (lf 1080973872671359048) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638497305) (lf 9298059828740921819182) (lf 31339638497305) (lf 31339638497305)) (lf 942187) (lf 3375405)) (node (node (lf 14698111123) (lf 8043483061248158040088) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 134149546344456) (lf 680003) (lf 680003)) (lf 7181262891) (lf 3375457)))) (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 103914386186381) (lf 918817891967926296) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687883271) (lf 107761535320076) (lf 56630687883271) (lf 56630687883271)) (lf 13429788193593710182444)) (node (node (lf 110511187370117) (lf 1080947480969109528) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 7379481341585722294300) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793849485) (lf 111062620389426) (lf 121509793849485) (lf 121509793849485)) (lf 16577781975)) (node (node (lf 13892968591) (lf 131952334995500) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 1080981565829988392) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 7305793462074738245692) (lf 51133398278219) (lf 51133398278219)) (lf 3293443)) (node (node (lf 3691175955) (lf 6641512492847125954576) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648923) (lf 8043744285419708792884) (lf 103916399648923) (lf 103916399648923)) (lf 7047258181) (lf 3326265))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 7748515293456293724172) (lf 1646665) (lf 1646665)) (lf 1974385)) (node (node (lf 13624254603) (lf 878301993364799516) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578863022218) (lf 7600977378459460927516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813011087502) (lf 111063291478076) (lf 113813011087502) (lf 113813011087502)) (lf 8255135803)) (node (node (lf 10805715081) (lf 900827139937992756) (lf 10805715081) (lf 10805715081)) (node (lf 1098979476296319124) (lf 981883680853491756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820175514) (lf 8117477227315245695044) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522833)) (node (node (lf 1677893641) (lf 810727101253910544) (lf 1677893641) (lf 1677893641)) (node (lf 33539064504349) (lf 9298086864632337252424) (lf 33539064504349) (lf 33539064504349)) (lf 16577798375) (lf 3211591))) (node (node (node (lf 882786900221427845) (lf 810737552788455440) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2214830097) (lf 7896125281440327368728) (lf 2214830097) (lf 2214830097)) (node (lf 1044945627757707400) (lf 115458653700116) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16846315731)) (node (node (lf 80999653353768227677749252) (lf 98966985670696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 138546786959400) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 127556637229126) (lf 16443400389) (lf 16443400389)) (lf 68727329235005)) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 963882476215304236) (lf 100617327796375) (lf 100617327796375)) (lf 139103053766813) (lf 3473695)) (node (node (lf 828750302635262088) (lf 7527091316375616405520) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091061) (lf 81372987424776) (lf 16980091061) (lf 16980091061)) (lf 13282160193960214593576) (lf 3277139))) (node (node (node (lf 22541129293831) (lf 89620398571544) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466531) (lf 927827290380107804) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 120957419880486) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16980549813)) (node (node (lf 918820095354028164) (lf 98966985670700) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 900822184887795752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5839151127) (lf 7231925408891845099558) (lf 5839151127) (lf 5839151127)) (lf 1720445434587955310)) (node (node (lf 10537312403) (lf 963882483530252364) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 9297978767246163886132) (lf 12416639157) (lf 12416639157)) (lf 1925349) (lf 3457327)) (node (node (lf 8043618171440365453450) (lf 783709901133512728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 6936741458422261956616) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 103914654638229) (lf 1080947480969183256) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486189767) (lf 120955675049996) (lf 127007486189767) (lf 127007486189767)) (lf 7449927727)) (node (node (lf 900799099506311300) (lf 1135014318682636312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32438747504683) (lf 7600869292068403839004) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 127555295051826) (lf 112713499443340) (lf 112713499443340)) (lf 16577896633)) (node (node (lf 18143082815497) (lf 810743601377476654) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716799950966136852) (lf 1135039055815114792) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12765696388745191309338) (lf 8560172059089269456956) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3416479)) (node (node (lf 10268893319) (lf 8043465042451602014224) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 9298140896832749518900) (lf 138001394393243) (lf 138001394393243)) (lf 16443580645) (lf 3506491))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 270351) (lf 9297978751853001097240) (lf 270351) (lf 270351)) (node (lf 4899528713) (lf 8560181039900245147660) (lf 4899528713) (lf 4899528713)) (lf 1990771)) (node (node (lf 13624369291) (lf 918841536836894748) (lf 13624369291) (lf 13624369291)) (node (lf 3020251149) (lf 9298077833243826683932) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 127555966140476) (lf 1728595) (lf 1728595)) (lf 16980598971)) (node (node (lf 3422724115) (lf 981891933230809140) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 918834384642424876) (lf 31339772796967) (lf 31339772796967)) (lf 8389369947) (lf 3326229)) (node (node (lf 84122774184073) (lf 963849490866208784) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 9298140907827865796680) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3162443))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 4765048839) (lf 4765048839)) (node (lf 270353) (lf 8855364980474223640600) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 6789203541226405904404) (lf 50033081294923) (lf 50033081294923)) (lf 2007157)) (node (node (lf 81000834017453136398098436) (lf 109964249595944) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384971407) (lf 837768490630152232) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832672917) (lf 120959835799626) (lf 14832672917) (lf 14832672917)) (lf 139105067245757)) (node (node (lf 15944596496403) (lf 963877535123947578) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277862) (lf 1135024762163740716) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 139103053652125) (lf 3211559)) (node (node (lf 3959644179) (lf 8043699229632225706000) (lf 3959644179) (lf 3959644179)) (node (lf 1548473) (lf 97865662087176) (lf 1548473) (lf 1548473)) (lf 15638241481) (lf 3277145))) (node (node (node (lf 40133315338245) (lf 810737553325326360) (lf 40133315338245) (lf 40133315338245)) (node (lf 88859811084653856798556166) (lf 783712100156801052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 103365502009386) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549861)) (node (node (lf 1140973575) (lf 107214597963820) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 927851479636181032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 108862791794726) (lf 135804116066455) (lf 135804116066455)) (lf 16779231470)) (node (node (lf 99516071190661) (lf 963883583041880142) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 7896107282434980642868) (lf 12416639129) (lf 12416639129)) (lf 1925351) (lf 3195187)) (node (node (lf 51129237020685) (lf 900803493189976088) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 103363220307976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584178221) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 121508719763613) (lf 7600842268271616311320) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 9002758782482003574796) (lf 127008023109831) (lf 127008023109831)) (lf 16175194319)) (node (node (lf 1138699) (lf 89620667007004) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 7527091322972686172188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 108863999754296) (lf 1695823) (lf 1695823)) (lf 135256306679992)) (node (node (lf 1224996691971784716) (lf 918841538044854318) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702859460787) (lf 927837185984806956) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003542139083) (lf 8117477222917199183932) (lf 138003542139083) (lf 138003542139083)) (lf 3293449)) (node (node (lf 14429642899) (lf 702640709660016656) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 7600977392753112088630) (lf 138001260044443) (lf 138001260044443)) (lf 7449944167) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 1319067) (lf 8855274908481676066840) (lf 1319067) (lf 1319067)) (node (lf 7047028745) (lf 120955675049996) (lf 7047028745) (lf 7047028745)) (lf 7986896947)) (node (node (lf 15944059559947) (lf 1080971123422527516) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 100059182366760) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 1605700) (lf 16309215443) (lf 16309215443)) (lf 16846250171)) (node (node (lf 5570453523) (lf 1135006073083625524) (lf 5570453523) (lf 5570453523)) (node (lf 11437233557518980268054) (lf 900822184887795756) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241755165) (lf 3375389)) (node (node (lf 101715631349909) (lf 6862999522521609830416) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570745373) (lf 8855419052257054507084) (lf 68723570745373) (lf 68723570745373)) (lf 9076870068535266164902) (lf 3342667))) (node (node (node (lf 13355786375) (lf 981891930814890000) (lf 13355786375) (lf 13355786375)) (node (lf 10805780625) (lf 9298140881439586730008) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233316286277107722) (lf 93469628776486) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13724936101522781798452)) (node (node (lf 86321394720901) (lf 117660831105064) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974417) (lf 963869282075574312) (lf 1974417) (lf 1974417)) (node (lf 120960373522580) (lf 1998964) (lf 120960373522580) (lf 120960373522580)) (lf 139105000128700)) (node (node (lf 10182728842672787832836) (lf 1135014320964337722) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 7379508373079091216430) (lf 1515577) (lf 1515577)) (lf 876645) (lf 3195179)) (node (node (lf 10537361547) (lf 702645107438092312) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 108860778528776) (lf 1597507) (lf 1597507)) (lf 876619) (lf 3473755))) (node (node (node (lf 40134926082057) (lf 878304192119652376) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 900805692213264412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241755211) (lf 1392682) (lf 6241755211) (lf 6241755211)) (lf 7986667575)) (node (node (lf 9731956875) (lf 112161125400620) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1135017065582231592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135254360244374) (lf 8117414167024857743410) (lf 135254360244374) (lf 135254360244374)) (lf 3162371)) (node (node (lf 12147990677) (lf 1080981571400237142) (lf 12147990677) (lf 12147990677)) (node (lf 1515673) (lf 7600977391653600460852) (lf 1515673) (lf 1515673)) (lf 1990891) (lf 3326259)) (node (node (lf 85837127537679366701088780) (lf 981868287690604568) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 112713432342661) (lf 134149546344456) (lf 112713432342661) (lf 112713432342661)) (lf 8389533741) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 86322065875085) (lf 819738698689380376) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 97865930522636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429734147099646853164)) (node (node (lf 110511187370119) (lf 963859940656201752) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 1080949679992438812) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755149) (lf 103366038880306) (lf 6241755149) (lf 6241755149)) (lf 2023607)) (node (node (lf 13892706443) (lf 117660831105068) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834773) (lf 1135019264605519912) (lf 33538661834773) (lf 33538661834773)) (node (lf 598041) (lf 7748515317645549535288) (lf 598041) (lf 598041)) (lf 3252619)) (node (node (lf 1677910023) (lf 1135039060579942512) (lf 1677910023) (lf 1677910023)) (node (lf 11585104750433446281242) (lf 8043708256622689763380) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 8929278100447367282850) (lf 3506487))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 6936696433977169445004) (lf 7896017195049270280216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486430125394151096454) (lf 7305793435686459179020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911023)) (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 837765199679471754) (lf 8043681221830785957916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 134152767569976) (lf 131405532717255) (lf 131405532717255)) (lf 8389615707)) (node (node (lf 88520417976457) (lf 1135002774548742190) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702859460757) (lf 918833285130780716) (lf 134702859460757) (lf 134702859460757)) (node (lf 1126020867820241098) (lf 7453376426261984362564) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3408145)) (node (node (lf 1253401) (lf 918813493921382416) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 8855355999663247949896) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7986798631) (lf 3293509))) (node (node (node (lf 10000375941) (lf 89619861700624) (lf 10000375941) (lf 10000375941)) (node (lf 1237135) (lf 8855337958876459368472) (lf 1237135) (lf 1237135)) (node (lf 127556839325892) (lf 103364025614356) (lf 127556839325892) (lf 127556839325892)) (lf 16443662515)) (node (node (lf 42333143965709) (lf 4496654376) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452175) (lf 117653515894824) (lf 11745452175) (lf 11745452175)) (node (lf 14832787653) (lf 111063962566726) (lf 14832787653) (lf 14832787653)) (lf 8658067573)) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 963880277192015916) (lf 135802102669491) (lf 135802102669491)) (lf 14832853149) (lf 3522845)) (node (node (lf 828750302635278484) (lf 8043591143241168617488) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139100906021045) (lf 7305541231908302716936) (lf 139100906021045) (lf 139100906021045)) (lf 108807456308923179341512744) (lf 3539279))) (node (node (node (lf 13356032135) (lf 734172511369134104) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 837755296490520604) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 108862791794726) (lf 120410282221707) (lf 120410282221707)) (lf 16980549875)) (node (node (lf 7526974222789667537028) (lf 138551552344104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 63225610018867) (lf 963870381587218472) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 6936741474914936373286) (lf 1761367) (lf 1761367)) (lf 1007735)) (node (node (lf 86321931657363) (lf 1080973869248479299) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511025036863824265240) (lf 7379517383576880857140) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 876579) (lf 3506477)) (node (node (lf 12550627467) (lf 8855139800492854706200) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 6272640657369000624136) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 121506572230797) (lf 927825091356885016) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 108861046964236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999)) (node (node (lf 110511187435657) (lf 1080947480969371672) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333122668064743462) (lf 7527055294175667142684) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 121509793800333) (lf 1458226) (lf 121509793800333) (lf 121509793800333)) (lf 16577781943)) (node (node (lf 7600842263877932630150) (lf 131954482479148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 1135024762163740712) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978075) (lf 7453367414664683094076) (lf 67626206978075) (lf 67626206978075)) (lf 3318163)) (node (node (lf 3691175943) (lf 6862873421732043227152) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393267) (lf 8855401024664405458996) (lf 138001394393267) (lf 138001394393267)) (lf 958565) (lf 3359035))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 8117414155484147122316) (lf 7527091320773662916632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899528773) (lf 8117450174931155845132) (lf 4899528773) (lf 4899528773)) (lf 1657395039200723048)) (node (node (lf 11476787339) (lf 837759151358033948) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 7896125283639350624284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895118) (lf 1540156) (lf 130855776895118) (lf 130855776895118)) (lf 16980599027)) (node (node (lf 720655664502898824) (lf 927840490224205876) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098981675319574676) (lf 1080962874132037676) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126020317460381850) (lf 134153572876356) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391763)) (node (node (lf 3825410069) (lf 837748699420786704) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 8855401035659521736776) (lf 68723570860085) (lf 68723570860085)) (lf 15638257863) (lf 3260743))) (node (node (node (lf 1105927) (lf 878300893047848976) (lf 1105927) (lf 1105927)) (node (lf 270365) (lf 8043699234030272217112) (lf 270365) (lf 270365)) (node (lf 127556839325832) (lf 127553281785876) (lf 127556839325832) (lf 127556839325832)) (lf 16846315699)) (node (node (lf 81000833945388945089052676) (lf 100066497314856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452239) (lf 810743593928343592) (lf 16040452239) (lf 16040452239)) (node (lf 14161584277) (lf 134153707094086) (lf 14161584277) (lf 14161584277)) (lf 8389369917)) (node (node (lf 14161240211) (lf 1135007172595253302) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 1080976068271767596) (lf 135801968418983) (lf 135801968418983)) (lf 16980353229) (lf 3490079)) (node (node (lf 1269787) (lf 8855337954478412857360) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 8117233999950018412552) (lf 16980091037) (lf 16980091037)) (lf 16175145191) (lf 3293523))) (node (node (node (lf 22541666164743) (lf 107212584615960) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 981870486713860124) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 127554489745446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007269)) (node (node (lf 918820095555379332) (lf 98960543219756) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619602099) (lf 1080966172666970152) (lf 102816619602099) (lf 102816619602099)) (node (lf 7986667591) (lf 7453286337776762372134) (lf 7986667591) (lf 7986667591)) (lf 2056439)) (node (node (lf 12147925139) (lf 981896882039767116) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 8855274923874838855732) (lf 101717107974297) (lf 101717107974297)) (lf 1990885) (lf 3506479)) (node (node (lf 1286173) (lf 810731499300388888) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 97865662087176) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 121506840682645) (lf 1134990677302935576) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 127552744914956) (lf 113812943986823) (lf 113812943986823)) (lf 7449731119)) (node (node (lf 900803497552822404) (lf 89620666974236) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90068884532267570048622626) (lf 8043591149838238384156) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120960038027404) (lf 134152364916786) (lf 120960038027404) (lf 120960038027404)) (lf 16577798329)) (node (node (lf 10035172900632860393480) (lf 878300895061114926) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 810743593928343596) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 7453376421863937851452) (lf 121510733439179) (lf 121510733439179)) (lf 3449251)) (node (node (lf 12282175639) (lf 8855121781696298680336) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 9298239976024551850036) (lf 102816351084699) (lf 102816351084699)) (lf 15638241477) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 221199) (lf 7379535382582227583000) (lf 221199) (lf 221199)) (node (lf 7047028805) (lf 111060070252556) (lf 7047028805) (lf 7047028805)) (lf 7852679251)) (node (node (lf 13624500363) (lf 927848736091652124) (lf 13624500363) (lf 13624500363)) (node (lf 4094009357) (lf 9298140883638609985564) (lf 4094009357) (lf 4094009357)) (node (lf 12470512451469747699730) (lf 134153036005436) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846315739)) (node (node (lf 5570207763) (lf 1080962877555081268) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 963870381587218476) (lf 30239992635415) (lf 30239992635415)) (lf 6241869853) (lf 3375385)) (node (node (lf 101715094462613) (lf 1080943082922672144) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661785629) (lf 9298239987019668127816) (lf 33538661785629) (lf 33538661785629)) (lf 16577781959) (lf 3195211))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 10805813401) (lf 9298086838244058185752) (lf 10805813401) (lf 10805813401)) (node (lf 50033081278475) (lf 7305757411287486660628) (lf 50033081278475) (lf 50033081278475)) (lf 1675407238955417700)) (node (node (lf 86321394720907) (lf 112161125400616) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 900818886352863272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482261) (lf 1720402) (lf 16443482261) (lf 16443482261)) (lf 139105067049149)) (node (node (lf 15944596496389) (lf 1080966176089964602) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986675685277846) (lf 1080983764853276716) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1135028616763637916) (lf 3309863)) (node (node (lf 6107127827) (lf 8855355968876922372112) (lf 6107127827) (lf 6107127827)) (node (lf 1548449) (lf 101164197019656) (lf 1548449) (lf 1548449)) (lf 16175145161) (lf 3342681))) (node (node (node (lf 22541666230281) (lf 819744752580083736) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 810733698323677212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 107763548586026) (lf 1679437) (lf 1679437)) (lf 16980549813)) (node (node (lf 3154255887) (lf 102265520603180) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 963880277192015912) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135254360342726) (lf 6936777505910978658346) (lf 135254360342726) (lf 135254360342726)) (lf 8658067569)) (node (node (lf 10268876933) (lf 1080977173353726030) (lf 10268876933) (lf 10268876933)) (node (lf 12416622745) (lf 8043681235024925491252) (lf 12416622745) (lf 12416622745)) (lf 1990887) (lf 3227955)) (node (node (lf 51131384569877) (lf 918817891967893528) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940559313576148996) (lf 8560136001704948105224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389533797) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 8855220865286147522584) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 93467883945996) (lf 118211393151111) (lf 118211393151111)) (lf 16175194287)) (node (node (lf 2885787659) (lf 85766403620892) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 8855256896282189807644) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 1507384) (lf 43435743043599) (lf 43435743043599)) (lf 16510779576)) (node (node (lf 1224996691971784712) (lf 963865988708352046) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702322573461) (lf 963865983540641836) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733373595) (lf 115461338054716) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 12282159239) (lf 6641530507245635469328) (lf 12282159239) (lf 12282159239)) (node (lf 846779546229620890) (lf 8855355989767643299894) (lf 846779546229620890) (lf 846779546229620890)) (lf 7986815079) (lf 3178821))) (node (node (node (lf 4630683653) (lf 13086588963) (lf 4630683653) (lf 4630683653)) (node (lf 1319063) (lf 9297996766251510611992) (lf 1319063) (lf 1319063)) (node (lf 128106595147973) (lf 91269397528596) (lf 128106595147973) (lf 128106595147973)) (lf 7718199347)) (node (node (lf 15944059559941) (lf 1134996726765027356) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810471) (lf 102258474057768) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 115461874925636) (lf 14430134419) (lf 14430134419)) (lf 16846119099)) (node (node (lf 82814444134824463330082835) (lf 1135006070465912884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512781245968695318) (lf 918836583665713196) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 8389369885) (lf 3391773)) (node (node (lf 101715094446217) (lf 7379508356586416799760) (lf 101715094446217) (lf 101715094446217)) (node (lf 95509714816837451367415836) (lf 9298140910026889052236) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1908841) (lf 3359055))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 11208351879) (lf 11208351879)) (node (lf 1319065) (lf 9298239960631389061144) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 97867675353126) (lf 120410416455883) (lf 120410416455883)) (lf 1675407238955302964)) (node (node (lf 112709673787525) (lf 119857706909736) (lf 112709673787525) (lf 112709673787525)) (node (lf 16107552912) (lf 981883680853491752) (lf 16107552912) (lf 16107552912)) (node (lf 134155184259220) (lf 134154512400466) (lf 134155184259220) (lf 134155184259220)) (lf 1139548161054572732)) (node (node (lf 10182836931263069331474) (lf 918844288233209928) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772813353) (lf 7527082325669036064814) (lf 31339772813353) (lf 31339772813353)) (lf 942181) (lf 3244331)) (node (node (lf 12550643867) (lf 702645107706527768) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 1114120) (lf 565315) (lf 565315)) (lf 876587) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 900827138058944536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531652258) (lf 918820090991181852) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 120957688315946) (lf 51132458688525) (lf 51132458688525)) (lf 13798700558169410289718)) (node (node (lf 9731956871) (lf 112163272884268) (lf 9731956871) (lf 9731956871)) (node (lf 1482805) (lf 927853678659469352) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 120958225186866) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 12147925125) (lf 1135024766928781398) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 7896125296833490157620) (lf 1531963) (lf 1531963)) (lf 1925315) (lf 3424565)) (node (node (lf 85837127663781805736280084) (lf 1080947480969150488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369576645) (lf 81373255860236) (lf 15369576645) (lf 15369576645)) (lf 7583932461) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 103914386186389) (lf 837753097467297816) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 101164465455116) (lf 1630279) (lf 1630279)) (lf 13429788193594112835628)) (node (node (lf 84122371432581) (lf 963877532842246168) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 1134992876326191132) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793849541) (lf 107764085456946) (lf 121509793849541) (lf 121509793849541)) (lf 16577880279)) (node (node (lf 11745222791) (lf 119857706909740) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299827) (lf 1080977167783411752) (lf 64325524299827) (lf 64325524299827)) (node (lf 189121771929624) (lf 108863999754296) (lf 189121771929624) (lf 189121771929624)) (lf 3260675)) (node (node (lf 3691192343) (lf 5756068777307456864272) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446215706) (lf 8855364995867386429492) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 860261) (lf 3522871))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 8117288054694580748428) (lf 8855247886883911794712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466154191170060422) (lf 7453367388276404027404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040714415)) (node (node (lf 10403029131) (lf 878300893853155356) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422562) (lf 8855337961075482624028) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 107764756545596) (lf 113813078204559) (lf 113813078204559)) (lf 8389615675)) (node (node (lf 9731940489) (lf 819754099167117364) (lf 9731940489) (lf 9731940489)) (node (lf 846777897163571348) (lf 927840484519739436) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 990912328639266970) (lf 111063828348996) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457297)) (node (node (lf 1677910025) (lf 1080943082922639376) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 9298077857433082495048) (lf 1548349) (lf 1548349)) (lf 6912794663) (lf 3342661))) (node (node (node (lf 13221601413) (lf 107212047745040) (lf 13221601413) (lf 13221601413)) (node (lf 87971266216078) (lf 9298059816646293913624) (lf 87971266216078) (lf 87971266216078)) (node (lf 110514207752328) (lf 108861583835156) (lf 110514207752328) (lf 110514207752328)) (lf 16577880275)) (node (node (lf 42334217707533) (lf 13086588968) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452267) (lf 119852807585832) (lf 16040452267) (lf 16040452267)) (node (lf 16443482323) (lf 1622086) (lf 16443482323) (lf 16443482323)) (lf 8389566557)) (node (node (lf 12013723795) (lf 981884785264377910) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1080973869248479276) (lf 101717107859607) (lf 101717107859607)) (lf 139103053766861) (lf 3359007)) (node (node (lf 828746454143238280) (lf 8855247882485865283600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 76974940848136) (lf 139100906021021) (lf 139100906021021)) (lf 13282128667113555558440) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 878287699444989976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368227) (lf 900805692213231644) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 1359910) (lf 129206375243915) (lf 129206375243915)) (lf 16980549861)) (node (node (lf 918813498284261508) (lf 95668450738220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 63225878454323) (lf 1080963973643681832) (lf 63225878454323) (lf 63225878454323)) (node (lf 5839151175) (lf 6789203551122010554406) (lf 5839151175) (lf 5839151175)) (lf 1007727)) (node (node (lf 99516071190675) (lf 1135017070347386952) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511025036863824265240) (lf 7896026217641687826484) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 106994141370981130044981282) (lf 3359023)) (node (node (lf 14698111115) (lf 9297861658262689251352) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 6567788562548890320904) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 121508719730843) (lf 963853888912719896) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 1146892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211023)) (node (node (lf 684626317392527492) (lf 1080971123154092056) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 6862999529118679597084) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 115460666966066) (lf 120960038027460) (lf 120960038027460)) (lf 16577650871)) (node (node (lf 1187857) (lf 138549404860460) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 1080983764853276712) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765561280206010400794) (lf 7748515319844572790844) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326211)) (node (node (lf 5838921751) (lf 7379382255796850196496) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 9298122882434240004148) (lf 103916399583387) (lf 103916399583387)) (lf 827461) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414157133615890572) (lf 7896026202248525037592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 7453376395475658784780) (lf 57729259987013) (lf 57729259987013)) (lf 16175194345)) (node (node (lf 13624270987) (lf 900827138327379996) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 8043699236229295472668) (lf 33538124898317) (lf 33538124898317)) (node (lf 130855776862350) (lf 115461338054716) (lf 130855776862350) (lf 130855776862350)) (lf 16980599019)) (node (node (lf 1204243) (lf 927848737702264884) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925844) (lf 1135006070465789996) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 115462009143366) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 3825410057) (lf 900799095143497744) (lf 3825410057) (lf 3825410057)) (node (lf 33539064438813) (lf 9298122893429356281928) (lf 33539064438813) (lf 33539064438813)) (lf 15638257831) (lf 3293511))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 2214797329) (lf 8855355973274968883224) (lf 2214797329) (lf 2214797329)) (node (lf 127556839309448) (lf 134150351650836) (lf 127556839309448) (lf 127556839309448)) (lf 16309182643)) (node (node (lf 81000834017453136398098442) (lf 102265520603176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96218744414351) (lf 900815587817930792) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443400341) (lf 1654858) (lf 16443400341) (lf 16443400341)) (lf 114852675792889672658288700)) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 1135019264605519916) (lf 135801968320663) (lf 135801968320663)) (lf 14832738461) (lf 3522847)) (node (node (lf 3959660571) (lf 9298059812248247402512) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971869) (lf 91268592222216) (lf 139100905971869) (lf 139100905971869)) (lf 15638257865) (lf 3178841))) (node (node (node (lf 13745036271621) (lf 783715955561054232) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239724216359) (lf 1080949679992406044) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 134151559610406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443547829)) (node (node (lf 1171471) (lf 107214463729708) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 1135009369000722472) (lf 133602945179827) (lf 133602945179827)) (node (lf 5839052823) (lf 7231952430489609371686) (lf 5839052823) (lf 5839052823)) (lf 2056431)) (node (node (lf 99516339658901) (lf 1080976073842098252) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 9297996781644673400884) (lf 12416639129) (lf 12416639129)) (lf 1876163) (lf 3522863)) (node (node (lf 33537051025421) (lf 819738698689347608) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940561512800755778) (lf 8117396129536604045320) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1126030764498567338) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 103914654638221) (lf 7379481339386699038744) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 134149814779916) (lf 127008023060679) (lf 127008023060679)) (lf 16175194347)) (node (node (lf 900803498022609030) (lf 107212853018652) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 8855247889082935050268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 103366441533496) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443580601)) (node (node (lf 10035172900632860393480) (lf 819750800632234030) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 900815587817930796) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139091) (lf 9002902924058358759484) (lf 138003542139091) (lf 138003542139091)) (lf 3383707)) (node (node (lf 14429659287) (lf 9297843639466133225488) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109995) (lf 8855337975369133785142) (lf 138001260109995) (lf 138001260109995)) (lf 16443547845) (lf 3309885))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 188431) (lf 7527109335172172431384) (lf 188431) (lf 188431)) (node (lf 4899512329) (lf 7748542315054057996300) (lf 4899512329) (lf 4899512329)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351112876580225036) (lf 95660598984744) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12470512453668770955282) (lf 108864805060676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846315707)) (node (node (lf 5570224147) (lf 1080971125033140276) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258023) (lf 1080963973643681836) (lf 65424633258023) (lf 65424633258023)) (lf 68725718605853) (lf 3424537)) (node (node (lf 101715094462601) (lf 1134986279256424464) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570810925) (lf 8043708269816829296716) (lf 68723570810925) (lf 68723570810925)) (lf 16577781927) (lf 3244363))) (node (node (node (lf 10134560903) (lf 927848735286345744) (lf 10134560903) (lf 10134560903)) (node (lf 10805813393) (lf 8855401009271242670104) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 103364025614356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1675407238955417652)) (node (node (lf 112709673787531) (lf 113262784528424) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433745) (lf 918833285130780712) (lf 1433745) (lf 1433745)) (node (lf 16443285653) (lf 1802332) (lf 16443285653) (lf 16443285653)) (lf 139104664395965)) (node (node (lf 29139004497941) (lf 1080971125435793466) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685179542) (lf 1135026961187029036) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 193522637176864) (lf 3457321)) (node (node (lf 6107389979) (lf 9298077826646756917264) (lf 6107389979) (lf 6107389979)) (node (lf 1515681) (lf 103363220307976) (lf 1515681) (lf 1515681)) (lf 1080992019110461640) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 878301993096364056) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 819740897712635932) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167996997) (lf 108863060230186) (lf 5167996997) (lf 5167996997)) (lf 2023543)) (node (node (lf 5301739535) (lf 107214866432044) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 981894675969933352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211594469526) (lf 120957688315946) (lf 118211594469526) (lf 118211594469526)) (lf 1056893)) (node (node (lf 12147957909) (lf 1135020368882270286) (lf 12147957909) (lf 12147957909)) (node (lf 1515701) (lf 8855337974269622157364) (lf 1515701) (lf 1515701)) (lf 1892547) (lf 3277107)) (node (node (lf 51131384569869) (lf 927825091356852248) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940561512599404548) (lf 120955406614536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584129069) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 121506572181645) (lf 9297942723055982067736) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486173319) (lf 101164465455116) (lf 127007486173319) (lf 127007486173319)) (lf 16040943823)) (node (node (lf 5033271307) (lf 107212853051420) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 7379535384781250838556) (lf 129205167055019) (lf 129205167055019)) (node (lf 1504245711217672206) (lf 115461069619256) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16510681272)) (node (node (lf 1224996691971768328) (lf 963877534318641198) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916265447573) (lf 819754091852234796) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003542139035) (lf 120958896275516) (lf 138003542139035) (lf 138003542139035)) (lf 3293453)) (node (node (lf 14429642887) (lf 7526974222785304559632) (lf 14429642887) (lf 14429642887)) (node (lf 1126003273486450858) (lf 8855337977568157040698) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7047274567) (lf 3195205))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 9463472261) (lf 9463472261)) (node (lf 1319055) (lf 7527172385566955733016) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 93468420816916) (lf 110514274869385) (lf 110514274869385)) (lf 16577896691)) (node (node (lf 24740152582149) (lf 1135014318951071772) (lf 24740152582149) (lf 24740152582149)) (node (lf 1360147563759878158) (lf 109955994976296) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16309248211) (lf 120959433146436) (lf 16309248211) (lf 16309248211)) (lf 9298289549712696230074)) (node (node (lf 10134659219) (lf 1135014320561684532) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 1080966172666970156) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 68725718491165) (lf 3440925)) (node (node (lf 101715631349897) (lf 7527082309176361648144) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107381) (lf 76974940848136) (lf 12685107381) (lf 12685107381)) (lf 62129454243881) (lf 3408207))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 13355835527) (lf 13355835527)) (node (lf 1319057) (lf 85764860084252) (lf 1319057) (lf 1319057)) (node (lf 129206509478091) (lf 101166210285606) (lf 129206509478091) (lf 129206509478091)) (lf 16980549875)) (node (node (lf 112710479126669) (lf 131952334995496) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1080962874132037672) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 127558113624156) (lf 134154513055892) (lf 134154513055892)) (lf 139104999932092)) (node (node (lf 10182836929063844724740) (lf 963880284506996808) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 9297969756748374245422) (lf 31339772813337) (lf 31339772813337)) (lf 876647) (lf 3309867)) (node (node (lf 14698127515) (lf 6641530511643681980440) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 120955406614536) (lf 581699) (lf 581699)) (lf 7449960523) (lf 3539291))) (node (node (node (lf 79791760605869319544422404) (lf 918823944382414872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 927827290380140572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996941) (lf 127554758180906) (lf 5167996941) (lf 5167996941)) (lf 2023667)) (node (node (lf 11745239183) (lf 113260637044780) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286643) (lf 963882476215304232) (lf 33538930286643) (lf 33538930286643)) (node (lf 712777) (lf 103366441533496) (lf 712777) (lf 712777)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 1080983770423492698) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33539064487979) (lf 8043699249423435006004) (lf 33539064487979) (lf 33539064487979)) (lf 1925283) (lf 3359031)) (node (node (lf 85837127663781805736280076) (lf 1134990677302902808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495621) (lf 81373255860236) (lf 13490495621) (lf 13490495621)) (lf 6778626093) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 121506572230805) (lf 900803493190008856) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834057990151) (lf 103363488743436) (lf 47834057990151) (lf 47834057990151)) (lf 13429788190295175299116)) (node (node (lf 110510650499205) (lf 981891931351760920) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241161) (lf 6641611578635998052380) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 108863597101106) (lf 112713566560397) (lf 112713566560397)) (lf 16577880247)) (node (node (lf 13892706439) (lf 119859854393388) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 1135020364117164072) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 134152767569976) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 5838675991) (lf 684626311150501904) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 9298086853637220974644) (lf 103916399648939) (lf 103916399648939)) (lf 7852597349) (lf 3178809))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 8117414157133615939732) (lf 9297969744653746339864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 107761535320076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855513644349823500462)) (node (node (lf 11476770955) (lf 819744752848519196) (lf 11476770955) (lf 11476770955)) (node (lf 1053937981793255562) (lf 9298059818845317169180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130855776895174) (lf 108864268189756) (lf 130855776895174) (lf 130855776895174)) (lf 8255332411)) (node (node (lf 10805715085) (lf 837768497676632116) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675520925874) (lf 963869282075574316) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1126020867820241050) (lf 7748542345840383574084) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490065)) (node (node (lf 31337759285257) (lf 1134986279256391696) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504365) (lf 8855365006862502707272) (lf 33539064504365) (lf 33539064504365)) (lf 16040927463) (lf 3162439))) (node (node (node (lf 13221666949) (lf 783715955024183312) (lf 13221666949) (lf 13221666949)) (node (lf 2214830105) (lf 7600977376260437671960) (lf 2214830105) (lf 2214830105)) (node (lf 1044945627757707400) (lf 1212436) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243)) (node (node (lf 42334217805837) (lf 95668450738216) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419407) (lf 131948911886376) (lf 11745419407) (lf 11745419407)) (node (lf 14832787605) (lf 115462009143366) (lf 14832787605) (lf 14832787605)) (lf 8389566525)) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1135017065582231596) (lf 135802102669479) (lf 135802102669479)) (lf 121510733389981) (lf 3408159)) (node (node (lf 828750302635278472) (lf 9297969740255699828752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058205) (lf 8559919828922833928200) (lf 12685058205) (lf 12685058205)) (lf 13282160193960348811304) (lf 3227987))) (node (node (node (lf 1122313) (lf 89620398538776) (lf 1122313) (lf 1122313)) (node (lf 1400995) (lf 918820090991149084) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 115459861659686) (lf 129207314800843) (lf 129207314800843)) (lf 2072821)) (node (node (lf 918820095555379338) (lf 98959536521251) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92487031301390908245950482) (lf 1135007169977434152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986667603) (lf 6936777503711955402790) (lf 7986667603) (lf 7986667603)) (lf 974959)) (node (node (lf 10268876947) (lf 927853686511222860) (lf 10268876947) (lf 10268876947)) (node (lf 1405154423445192728) (lf 8855256909476329340980) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1892581) (lf 3408175)) (node (node (lf 14698373275) (lf 83565836828696) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 6789149491433807593480) (lf 1663171) (lf 1663171)) (lf 16846250187) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 981868287690637336) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393167559) (lf 115458116829196) (lf 118211393167559) (lf 118211393167559)) (lf 7584210991)) (node (node (lf 7379382255801213173892) (lf 1134996726496591896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 120958225186866) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577896681)) (node (node (lf 9346855575561) (lf 138551552344108) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299797) (lf 1135026961187029032) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696388745191374874) (lf 8117450201319434911804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3350935)) (node (node (lf 10268893331) (lf 7526956208386795044880) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 8855419039062914973748) (lf 138001394393259) (lf 138001394393259)) (lf 7852564549) (lf 3440955))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 270363) (lf 8855256894083166552088) (lf 270363) (lf 270363)) (node (lf 7047028807) (lf 108861046964236) (lf 7047028807) (lf 7047028807)) (lf 16175186152)) (node (node (lf 11476885643) (lf 918823944650850332) (lf 11476885643) (lf 11476885643)) (node (lf 4094009387) (lf 8855355975473992138780) (lf 4094009387) (lf 4094009387)) (node (lf 1071970524325265550) (lf 120958896275516) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980599003)) (node (node (lf 1812111379) (lf 963877534721294388) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 900819985864507436) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 134155183489116) (lf 6241869901) (lf 6241869901)) (lf 3293461)) (node (node (lf 84626873552489231146975240) (lf 927820693310373904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860077) (lf 8855419050058031251528) (lf 68723570860077) (lf 68723570860077)) (lf 16040911047) (lf 3342663))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 4764803079) (lf 4764803079)) (node (lf 270361) (lf 9298077831044803428376) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 6936723450620822208532) (lf 1663051) (lf 1663051)) (lf 9224480056519836713138)) (node (node (lf 81000834017453136196747268) (lf 109962102112296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 1080959575597105192) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482309) (lf 115462277578826) (lf 16443482309) (lf 16443482309)) (lf 139105067245789)) (node (node (lf 1220629) (lf 918836589504331834) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 1080981565829988396) (lf 828762948696850582) (lf 828762948696850582)) (lf 16980353181) (lf 3162407)) (node (node (lf 6107144219) (lf 7896125277042280857616) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429913244) (lf 93467615510536) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16175145189) (lf 3211609))) (node (node (node (lf 22541129293829) (lf 878297595049787416) (lf 22541129293829) (lf 22541129293829)) (node (lf 88858040197222780681601030) (lf 1134992876326158364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 101166478721066) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007221)) (node (node (lf 1140973579) (lf 100066497314860) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 918844280247222312) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 9002839861568947552294) (lf 118211661586583) (lf 118211661586583)) (lf 2023663)) (node (node (lf 10537345173) (lf 1135019269370642508) (lf 10537345173) (lf 10537345173)) (node (lf 1515703) (lf 7527172400960118521908) (lf 1515703) (lf 1515703)) (lf 1876131) (lf 3162419)) (node (node (lf 33537050976269) (lf 837753097467265048) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953832472922519257092) (lf 7231970428395444469768) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389533803) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 121506840682637) (lf 7527055291976643887128) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497927) (lf 6567788564747913576460) (lf 118210990497927) (lf 118210990497927)) (lf 16175194343)) (node (node (lf 900803498022609028) (lf 85764860043292) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884532266470469812234) (lf 9297969746852769595420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960037978252) (lf 107764488110136) (lf 120960037978252) (lf 120960037978252)) (lf 16510779624)) (node (node (lf 1224988445433233416) (lf 837765199141748782) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996995733) (lf 918829986595848236) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733439131) (lf 7748542341442337062972) (lf 121510733439131) (lf 121510733439131)) (lf 3211529)) (node (node (lf 12282159251) (lf 702640709391581200) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 9298059833138968330294) (lf 138001260109979) (lf 138001260109979)) (lf 134155989721284) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 1288047087359016974) (lf 7600896311467144855576) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 57729259970569) (lf 8117477196528920117260) (lf 57729259970569) (lf 57729259970569)) (lf 7986896979)) (node (node (lf 1155085) (lf 1080953531236483100) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 98959536521256) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 111063828348996) (lf 14698602707) (lf 14698602707)) (lf 16846250203)) (node (node (lf 5570256915) (lf 1135006070465789987) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258007) (lf 1135007169977434156) (lf 65424633258007) (lf 65424633258007)) (lf 8389369933) (lf 3473689)) (node (node (lf 88520954912905) (lf 6641611572038928285712) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570810909) (lf 8855365009061525962828) (lf 68723570810909) (lf 68723570810909)) (lf 15503777959) (lf 3293515))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 11208302727) (lf 11208302727)) (node (lf 1319069) (lf 8855419023669752184856) (lf 1319069) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 120956211920916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1675403390463279156)) (node (node (lf 112710479093899) (lf 117658683621416) (lf 112710479093899) (lf 112710479093899)) (node (lf 1974447) (lf 927840484519739432) (lf 1974447) (lf 1974447)) (node (lf 134155184259268) (lf 1900648) (lf 134155184259268) (lf 134155184259268)) (lf 139105000128732)) (node (node (lf 83417800140907063963435012) (lf 1135009371618508858) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986125593821334) (lf 1135039055815114796) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 843877) (lf 3162411)) (node (node (lf 10537361555) (lf 9298140877041540218896) (lf 10537361555) (lf 10537361555)) (node (lf 12617973920) (lf 107761266884616) (lf 12617973920) (lf 12617973920)) (lf 1925227) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 837759151089598488) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875364007) (lf 837755296490553372) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 111062083518506) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647)) (node (node (lf 5301985295) (lf 109962102112300) (lf 5301985295) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 1080973869248479272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135254360342678) (lf 7231952437086679138354) (lf 135254360342678) (lf 135254360342678)) (lf 1056881)) (node (node (lf 10537312389) (lf 981902379597906006) (lf 10537312389) (lf 10537312389)) (node (lf 12416622745) (lf 9298059832039456702516) (lf 12416622745) (lf 12416622745)) (lf 1892515) (lf 3309875)) (node (node (lf 85835946946058649289785356) (lf 963853888912687128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13758963909) (lf 127552476479496) (lf 13758963909) (lf 13758963909)) (lf 8389533773) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 121508719730837) (lf 7379508360984463310872) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489772093634) (lf 103363488743436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943791)) (node (node (lf 2885902347) (lf 783715955829489692) (lf 2885902347) (lf 2885902347)) (node (lf 129204361715851) (lf 7527172387765978988572) (lf 129204361715851) (lf 129204361715851)) (node (lf 1504262753983479822) (lf 120958627840056) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16376463544)) (node (node (lf 9731956877) (lf 981880387217866798) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 837768490630152236) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407855771) (lf 127555966140476) (lf 138003407855771) (lf 138003407855771)) (lf 3326221)) (node (node (lf 14429905047) (lf 79167790317584) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486450842) (lf 9298059835337991585850) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7047274535) (lf 3227973))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 10000343173) (lf 10000343173)) (node (lf 1269911) (lf 7600959361861928157208) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 97866467393556) (lf 128106595147913) (lf 128106595147913)) (lf 16846332147)) (node (node (lf 42332338626565) (lf 2953117731) (lf 42332338626565) (lf 42332338626565)) (node (lf 1360147563759845390) (lf 112155286667304) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14698569875) (lf 127556503011396) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 918844280247222316) (lf 101717107957927) (lf 101717107957927)) (lf 14832853197) (lf 3473693)) (node (node (lf 6789122479188201341064) (lf 7600869285471334072336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107357) (lf 6789032397843495747592) (lf 12685107357) (lf 12685107357)) (lf 62129454227497) (lf 3457359))) (node (node (node (lf 11208417415) (lf 1134996725959720976) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 783712100156768284) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 103365233573926) (lf 113813212455051) (lf 113813212455051)) (lf 2007283)) (node (node (lf 112710479093893) (lf 131954482479144) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284441139) (lf 1135006070465789992) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269451923604) (lf 134155183489116) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 139104597278908)) (node (node (lf 10182836931262867980292) (lf 1080973869248479267) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772715033) (lf 8855337970971087274030) (lf 31339772715033) (lf 31339772715033)) (lf 942183) (lf 3326251)) (node (node (lf 12550627475) (lf 7526974227183351070744) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 127552476479496) (lf 614467) (lf 614467)) (lf 8255266891) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 918841536568459288) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 963856087935975452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241755205) (lf 134151828045866) (lf 6241755205) (lf 6241755205)) (lf 2023655)) (node (node (lf 13892722831) (lf 113262784528428) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 981896874993221672) (lf 31339638579221) (lf 31339638579221)) (node (lf 712729) (lf 7305793459875714990136) (lf 712729) (lf 712729)) (lf 3219847)) (node (node (lf 1237015) (lf 1135026965952036954) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 8855355988668131672116) (lf 67623924949035) (lf 67623924949035)) (lf 1990851) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 783709901133545496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369609413) (lf 91268860657676) (lf 15369609413) (lf 15369609413)) (lf 8389238829) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p27745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c6c2c195038d360e37b860d094235f631587150f75351635686ab0b0503ae2f1862681cf039c00980ea84fb099413e4d2584ca3512619cc331afa3492619c475090230ca6c0c23302312c6e4d882d5163535fe0e785109afb11f423a8c269af7183c3154d798c1e09b415f47c782121f1a6bbc0a908dd35d635984bd0a4d1fa63f587e89ae7010c036802c9ae3064c12d836d038d35be35481d5070535b635c8d6b8c2a1bc26b4c6bb0de1359e02384029acb173434b4d638cce1b6a116c64d029a0bd2115c22b047208b26adc5651ab6181a6b0c5a500a2103238bc8270e2d357e08682da9abb1b14241860687db0f6c1f64d5b900a20943f74d59807a04940724d3d87b60fd2550c5db0562180a544c6c70abd29a612981c294bf0384407c203041e0912404c3f10c0e1ff63cf87f1903e20223d9c215024603823d8c6c70cb11d5e12d81c28e0f1c1c40d86588df70a5c3ab86fb0f360fd23d6c68d033e0d4a3d4c1b7036209123d3c58f00760fd23adc64b0d760bda3a8c13302bd1d3e346819f09ed1c4e34786f08dff011420146098d5e149a302c0a701c1025e1338bce812b025c008809484df0f9c13745998b5a0d1402f827e8abf18242ac860486cf01b412281b302f90a662ec84790c0d09be2f580b308d9001e00380050f5901c605382c1054d01be0be802300da049c070406d827e04f4122402f85321d3a004c26f01e601c4037806d01ea0434076803306ce311c2af871307c600bc00480030f6211cc2438ccd0bb2115c3d986ff0ea21ea42cc875b18ca331413280630fe2080c10780d70f4d1fc624383f715422a243e3c62509551ec601784d501d6039410e821b014e02a436f8cd519b231e465587f119991c0e31284ae8b430abc63d455f8066311c389802f0ffa0f8c0178009000611cc243848b199a335c66a85d908ae1ecc3da86ff0e061d443e3855f18ca09942d08203041e035c1228d4d00be04f46a787b08b43299452f8a6908760b24256455f8012001c002800104e2157c26585a119a51ff607580e5043a086c05380a9199a33546558c7902de11e41578a088fe31b1c157847916991f26030802c8f6f09a418d8d3c8f6335440d047ad8c6a0b9a3d3c245027a00b23bac2af0ee91e263ef87ac8f0f0b0416d45a38b461d5a38ac83510191c2e41287b08d871bec3d34599800e00042cf8270853320943fd426f8e2600cc62382990d8611cc1b38713090e33342ec8003001203d422b87b10df620142458cd5006609bc2c281eb00e201bc0868233046200c401786c50c0e1c2c15781f70e721c5441985988ef720943ab4713806a32e2361c10d03d60d9c01780ea8b3316143fd87130b8a1b0c36085990b361ba23bac0070006176c14a4773832a0912387c70f0f111c4e3fd88190e251dc638387c88eb70024000859d08151d6637f87fc8e2717142af865284df09bc038806f01ea0434076836703d600d40178d5d01d60384227801b004a32e466b8c650b5a09f416484ab07ee2bc2388c7070ee909be0f5810d005e09bc1b3870b81c2029c63c426f84de07ac07980f5021a0d9c0178009000e000c6ae80eb0bc211cc14a84570d4f0d943ae45a3904a20122d0c50909690b9641387508533135466c426f81e601bc003800104de0b942cf82710ea21bfc3ac87f10bb603cc1198231006200cc004800700060a641d681f70e721c543c583830d4e16142b242e583d603cc03780f5021a00bc00480070006000417282710ea21bfc3d9836701d6038423980a9199a178422b42e583d603cc07a810d006200bc00480070006157417283ad05321d7438587b71abe3032172c5a10aba155c13781eb01e603d40868233046200c4019802f0012001c00181f70e721cec38a87110f16203c1728367806230321b2c70b0f6d0b9607580e108e602a466684570f621edc37d870b100a1d7414c83830dc21a94315860084df0b94079806f00da001c000826f04e21d3c3a886fb0dfe1e1c2d1837d06ca1c4a137c0f300de01b41b3837d04de1c4e65583d11935168e3b88759000e001400182e90ac20a621b2c33106c509be003800106620d942d1826e8bfb20943a745a38e9e20943c343678abe1574003800500060ba414c87730623207c3ad42e581e601bc00380030002176c6ad826f0ea21bfc3ac829905ca0004079806f000e09bc3a886ff0fe21ecc01881eb01ea0434017800900060c442b285fd08ae35746064311800203cc037800704de1d3c37d88190f0e00c41d98033046608c40fb873d0e261dec39c8715106601b42ab85a10b4635641b383109abf03ac23984571abb03840548ccc9ab700c41d98033046608c40fb85db0e7a1c4c3bd87390e2a20cc079806f000e000c000833506620b8c16f83110532162c3ab87590df61bfc40c875104e216846acc6530d861b043744d57849e01cc2aa8d55823a354e3f3872590261c926a8c199033a00b26a7c19b032e00b26a6c191031e00b26a5c6af1a9307742934d4781e6046a6a2c06304fd350e22d84aa9a830c4c0a082f49a7f099416682a29a7b050432182f49a7708ec11f82289a6f07640ee846e9a6b08f412082289a6734cc69b8d349a73326c65582fd191534de69b8cb29a6734cc18582fd192534de1808c829a6b3254699cca3060a3202698c05b00be09121f7c3db07dd) (q (ReplayFast.packedGroup 6 0x38a177c6b503be0bbc1d148318e8620c273ec1d50d520e1273dc1fd1c56046273cc3f7088939de0ea85109ceb15347254e7387ee1242738c23d04860702737c19306a939b62d68e689cd7116c2464e6980ae09f26c0cd8103f9399e2d6827c822738ac0894e6583ba14a2731c60d093d39862db84249cbf09040954e5d839e14d472dc6a30a21396622d85289c93092c7244e5784a605bc1124e5588be02d2729c45b0f8d394622d8e4f83ce1aec2944e4d881e12b437784f89c970fdc24b4e499c32362c0fe4e478fd21daa722c0f5093d390e0e681fc9c830a4463c4e3f815203a271ec1fd1b16155271dcded012138e63f488149c6f1eec3904e358c260afa719c5ad1ba138c608d8e2f9b4618aa716c1fd023a38ae392873e9c531dc43d04e278d46143a712c243038d388e3fc87e29c43386470fcd530235383e06e82249bdb014c02a82449bab1c243a44d559aaa38626dac2370fe9368e39488169b3f00f40708d9d803602326cbc58f1c1d36361af8c9a9ad709b462e4d6584a6385a6aec0d70059297e30c862e9073103c27c483781ea046a41ac7930fd920ce0a6864d05ed20b62c586cc80df010c037482b849237b2413c04314bd20261ed8808904b09946ea482184c6368a40fc24b1b19206e0198d9e9027162c6ae4811890236d23f5c6ad1ad50fd61ed83f48fbf0f6c6cb47db8bc236723d9c03d0f651e6633f8d6480e3099c038429384c20a4a14bc261052d0a561308294881b0f74206427384be09ca138c25f04e1115e1ef845685d3098c17443f187b60fc2259c3e10965102e1ee840a8e571e6439547938f321e4a3c2c7990f091db63cc876c8e531e6439442378fd608da3a0c7eb0e811f063f587c08f2f1fac3ed47278fd61c9a007c797001d1c7e3cb871e8e371e5c38d47798f2e1de2384c7df0e111c763ef871c8f971f7c3e5480b902620423dfc8130f7d1da640987688eab204c3aa413b905a04ea3fcc82d10551f5e41687d68f1b20b43c647f3906a1fca386c8350e191f5641a87d48f7720d43dd478b906a1e2a3bec8350ef919ee405867a8fef202c40d47d190161f423dac81f0f691f3e41387ce8e9b20943a646f9904a1be23e2c8250f891ba641c86e88feb20dc37447f390661ba233dc8210cf515963fa85648fdf1fcc2b2474d8fde15923a5c7f90ac91d263fb8564846f1d2c11b47458e9208da395c74d046d1c363a2823682771cac09d400f8e1a003a384c709001d1c16382800e8e031c0400746fd8dfa003a37cc6f9001d1cee12585550fc620b439d81cd03f620ac35286cd0fc220d43c583070705387624b846e88ab0f7c22a445987be116225ac3e10969382e1338e0a9c371bb436e4dd184ca37426edc2671bb537161b98dc49b2b16dc6ca4e1984a236926c9c3e71b2536663268d989aef0f9c6bb47a787b61e9a3adc2690eb535861ee8d609acf0f8c6b346ff87c61bfa6a5c5491a950a8e13382a2854f099c15342a584ce0a92201c3e3080511c61f3847088d70f9c235446987ce11a26a0c2691a8109fe132827e84f7099413d428184ca0a02154c267055134fe0558d3e85e309a417842f584d20bd2260c3e9098109e61328278884b0f9421242f984d20be2179c26905e50bde13482f68557099c155442787ca109a211c3e50845107e1f2841e88430f94210446d87ce11b2237c3e708dd380e30c8d429a6f0f9c69b4dfd87ca380a6dfc3711bf9208e1338dbe845b09a4116459984ca1662396c03f1ba605f20afc13105ce1cb40af473590461cd270bc16f03811d1e3a382369c2b36b41f9476f8ede209440c86569c2701cc5e9477f90461dfa708c05b0489383e32b83f31c1b1e8c40e4e0b858602ac1534e098e5e2072703c5b50b5a1a62702c05700c61122701c0630b6e109a700c105020200b21f9c3db07e537fe2ba802104f937f63418dfb83260d4a6fccde90c5d37de35785490db537d60e681fa9be7079407c82449be3092c3f681fb0e871e643a14def8d620e726f6c0c11b0207e26f5c29d073937a630b86150b05379e0c9834e9bcb015c6f1c03f0119378637586d69bbf0fa41f184dc9bbb1a2427c4ddb87ce17ac2c14dd9808618120dfc239047e06fa3afc7970ebd375e00c8021011937566e78dd09ba700740464dd180ae09fa6e7c5b50b621bc2173c26305cd3736358839e9b9701f438cc8010fbe1c626e4c259038d371e13285ad04f5371612d876587920f5a38ac0f30c1e1bdc6bc862b0e2a1d926e1c0f3057d37060ed82289b7f17ac05982a89b7b188c30f8582986f13942824c2b84c2026c14b46fb85621bea612cc25186e11d46154c3788f2309661b847f184936ee375869c9b731bcc3664db7832a13da6dac03907e936ce11c823f03810fd62c683f48df712042c685db07b6098404d80390df51e8e3ef87a29b6308e411f81c68e5f1f7c3974daf8c5a1bc26d6c7a50e631e5c3984dab8ae215cc35e4d258b6e34926d4c6ed0dd609dc1ab824305a5369e30780f30579369637b85549b4718d4098815d05ce1cb66cd872c9b431a4c3784d9f835205726cec0a10529366e412876e9a5703fc09541c98b16163469541c5838a08ec0e44d99829a13026cbc03507e1365619f8d249b2707740ec846a9b23354401681d70489363e41a87649b1b15540fc8d8b8fc63626416873a9b0f) (ReplayFast.packedGroup 6 0x130426e4fb1867e0bd400e8fb0a00701047f35001814e0a9a7ffc12501193ff62ce8d5a9ff71b0c6b04d5584a235527fcc1390c761d2a7fbc6330cad3fd6011817c9fe705040be4ff19a7a3b7c0674fef886e1f7a7f6c59f009a0a1c1384feb837602327f4c4910aa53bce779849e9fcf015c0494fd582820bda18dc64302820c6c17b4dd3802a374a3a8c6331faa1d42383c7070f413f96547853316f91c6615887189fc715e42604fe19f521e927efc4d30db13f7605985eb08e13f6e32182f69fb3006c0704fd782ba3f5670486589fa70f1c11349e193c214cc29d8a589d4303dc7504fd18ce61b5a7e7c24b1f8f3f1c2aa4fcd9b5a05623e7c7cf0f393f2e10e80e69f931bdc70c8fc79c7218aa6ccc3e91b31207635d81e70741001e2c78819103a366c3d1800707e539860318e609e9b0f0c6e649e19e9a278276dcedb0b85397e11c8e5e9f8b16b47d84fc3858209f27e0c5ab08453efe2bc82a88f971f2c3bb4fbd8dde18ba7ddc2a70ae209f27dcc5eb08dd3ede1c382f69f6b176422b4fb3861e1ec40f7881d0e5e1d42615c5db056230aa7d8c33f04fd3ebe35886d89f5b167c79042e585ca1bf27d5c33f05e93ea6398815c8ef306a403e42e9801a0ba23a5c2e90ef21d2a3cac7890f293e9e00a802301c93e962ed86029c53006c07248139c5212ca3d8c6330f611c662ed881280f701ec38c85c29f4716742e14fa18eba1c747bf4f9f8af20aaa7c7c2a51f1e0a8a7cec14105f13e6e02781a700f93e662f580b305553e5e2f084569037382440d4f9589663e4e3b887aa9f23174c34b4f8f8ae2006c1404f8d80b210927c5c0a10bc211627c4c14d0c9a0be27c3c4411f0b01042014f838c6a04c47c1876f05cd3e0e1af815d1c12195a7c0c64305e53dfe04d80ce9efb10d41f94f7b88520fca7bcc0a705453dde2d584249eeb18ec09c84b29ee706ac0ae4f7186ee3dbe0ba81c29edb015c13c4f6b8d4a1fca323c64b0c8d3da6061824903f919c62ca86fe8cc7198c3388dbc9ddf16ec77784489d4b03dc7524eff8a621a8c37a824b1d360edc77f47c9848a3d1c3e44f6783ce1aec2934f658cce1a6a7b1c0f901f600b27b0c08500fe00b27afc1cd1ebb1a941c14f5b8dea14c42aa4d9184a236427acc679031a0cf27abc53b03f93d564fe8f538bf227ea6b9c0a704ce35ca774c24b1dd12d567a88b550a662a127a8c5310a762a027a7c4fd13ed3d3629889e49e9706140c38b329e93075c1114d29984a11f42408d289e8f052c0a38244956714dc29c852f15653d167a285370a76277a7a2ca4f0a7227927a1c1db04893d060ed83a09e7f077423085289e7b153406f8401092d385e1298d5d1c2d3cee2a68e8f1e1600b2768c2a70c3a3b4279cc625021212b272ac1031ca93be60c68ef89e6f0bec7828d329e6b0754799c78b070939de3548e769e63076c6e64f2f8d523b9a774c1cd0d5214cc1c28ee903f9360612487270e823602795c0c31e553cb607a8f2b84923b02794cd5302313c9e0b3817300593ac675881189e4b00f40704f23896e13da78acf1503c20bc2790c04d04e53c7e25f84d89e2b08b478a82f29e3b17a41544f1b82aa091c0fd4f19861a0c1c19d4f179dd207ea78ac64b0a4d3c4e01f808e9e23065c1a74f0f8f7e1f9a786c34f0d0e0bda785c1d702d20892784c2df1add3c1e16f83829c47388c6dc4f0582820bc2781c19f09f13c060ca84f89dff388c3664efd8f0a1ba267cc2f105be33e277bcef7096e1bac2934efb87d20f9c2924ee78522369c77383849abb153411f8191031e395c7478d5c9df319e419d4ef7896e149427b84631aa13ade30687210e4e1eec40a8eb69deb00740be4ef38e561f0a778c1e104893bbe033811a9ddb20c40fe4eeb8a7e3942774c7410f213b9e3c687669dcb010c070473b8a761cea70fc0731c3d3b8e0ca883886cb128424f859d06ca1162770c4b70e9d3b7e38f87a49dbb1c243ae4edb8eb21e7276cc22b1a6a08a4095803f01023ae276bc03f1bda00b276ac1bb007e3b4e6f6808c9da317ac2554ecf8b661092766c3f7091d3b2e20984a89d9334942254ec78326070a762c4d50dbd3b0e35682a89d83046439287e71d353afe3eb87e29d7b093475dc0730235364607a81188e23152c24b4705889e1f1a0c1c0d91b2106060c1818105ce1c443824e97839a3a5a75cc1d703b200b274bc3b11d2d3ade250842f0c553ad60ee82289d6709141a482d29d631c943a24eaf8fae1ef2718c5c100ee38c2756c25302de070a755c1d702d2089a754c6eb0db937de6fb84cd044d3a9e2288ea58c26127a751c6b5073e191e32386f09d43184c15e474984ae37021b2c3650e913a7e35c83a08c230ec43084e9d8dde0b4a74dc53b0dea155274cc7e710161c943f08d8f01e6183c6bd8dc3050e046a74bc6a507093a5614883849d270fdc2264e039c06116c08381030a4a12fc0164e9182de071272cc1dd1cb13a3e06f817704493a363ac88069d170304744c0f3052204646d38e879b1e1c82742c6a908a21442741cd4f06a93a0629d882c9cff1aec295482d8496030470c8e490fce08cc39281188c231a940e6853b0dea092c3f087e30f1636243fc8385070607ec0fe86cd105a026c2ed86350262030c30188050ef6366c3a6829505ce19dc30887f29c8b183472240e38086))) (q (q (ReplayFast.packedGroup 6 0x37560288dd499bb304c1438bfe98d333741438c68a2db2bf427f89f290cf219c27f88d6994304cc76e4c6b98d62f7c5e6828517a531ae6508289050631aa650cc5d050e32828b5c5b104f945a623a8ccca2cf16c4164827ca2cb2f54658828718bd3f1e37b8fc6a2c7326c8b0cbdb050631926bbc61d1aee449a8afcbdb19ae0a1c63244a3894603aa8aecd4d038d44f6134913ca2b71794313515987860e828abc017004a03a28aac2911d41454e37785af21be44928a8c1cf0a66409a8a7c6690d35453622d84a8a297035406d8d4ea29308ec121812aa28f0f941f18444a28b053426e51438d46073c29a850e906b3a6c41a8e96a2833c8c2a9509d8b5e427289fc23f048602d46a64e3d8a821b5a694c2511c79309661284831a5138f606185391c7909ce0288272a27b426c016513b807a023a89cc6f5208d44de20d80649ab717646ad50058a7e4012872c6ef21ca40da89ac14309ad44ce419831b09b144c62098064a25f0b7c873509b828a426a896cfdb1066137219cc185067144ae2d78426a253190c17a512781fe12a2688c0fb00c92fce25d84f696e72ddc2988b7297df2fcc219843917dd2fce688843517e544962d7841ea19b437486651238bc611b2890c0a50146091288fc04501c144762f282a6a2370b7c77c5119815e091288bc3e907c6135a88ac011003603a2889c19f21b60d5a888c53f0a452df629b853116f9443e1f48f6712fd44362f282a4a21701540d051098bf217ec5c044bd897a07a2883c539103d43862a190e0a20b19cc36c4f5984da3d62881c6ef1f2144062d385d4a1ff109c2224b1981e62c6287ec5730af2189a87dc35306a2066c13e5057873a415c1cf50f9897213da87bc23f0c113fe61318ff8a1eb103c27950f3897a116c29150f1808605f2877c54d045543b6132826906a143ae2f29000a1d31bb436c4f6b9ed61a941d888290d99439e7af83b1039a3c5a872c40f219140de3109036a1c7006401380e8a1c312f46a450df89ee13cc0ce8422a1bb0fa41f284f2a1b709a41f4864d0b054366434886b0b05435e0c983711b9143560308356a1a71aa40ea850ea1a3193426e50cf835230ea866cd5109f1432e25c8db6a19312e427950c781560a9a862ce851d5e3a9a418c6a3039e1b3441881faa187153424b50c18efe0cea85fc5510db942f60ee85470a5142ee2a48e64a173008c00e810aa16f067c1ab50b583761132859c6ef0d2d37c66f88554a1630dbc34c50af99b2311c1838c8aa15b0ef417c8328a157016425450a987820f2417b50a78cf23bf47ac4e1199ae384465c4f4d85d63d3238bc23f06ad1bf638b86fca14b092c721c3ad1c85428e5ed8cb9086e335a850c06d0341427e1c98244a13b103c313509b8292091284cc19f06a941ee1e286dc845f052483d4201870e0ca20ffc1ff045e080284bc4c50e9d362e29d8e9b1b16080239dc6f50e75425684180630c4a40fa849c3311909017e02f827e9f6f0c647db509186f2025265ec0a51979423e4198356a11b17e42fd8ba4a117151436b5089997210d45ed508789fe2eaa842c1e70745420e031827ca10317e42fd8b029fdb167c7f6802f805e170a83fc22101c141f60f381dd079d41ee1c482f6a0f314fc25b84d6a0ef131427950758026006c0494fd980223f62839ccd90602322a65ec20901c11e260218cbc8ea71d4c3c48d60a0e310ac6624bd7a0e22f5c2158bd8a0e310c421a8cb4a0bf004c82f506f871a0aa2836cb2d0bee2c8a835c14105e941a611080e6a0cf01b40be4cd18a96153c0734cbd843605f401180e0996f3d1c26040d193ce13fc56140cd819a32f423c8cb6819b11d423f8cd08007034400180cca0cb10fc02c8fc0859f0b3c3135063997212046065061814e039282fc01b011d41760a282f4a0b72b1c58085ff16213b6e76d83f0a0b3006c1535057815e0a9a7fcc3e11ff13e0e1868f82a0ab178c70e48098b1a2022829c5870cad1ec618787b09f67162c7d94f5784963d5a6aec23b1ab91cee1d5873a90430c1c41050298a6640a2828c1251e493a9e07b8ea69d0b07547424e8f8a9a3a3a740c3b91d010a5615882949f5b0a1c7d64f5f87623d7a79fc5471e7d3a6e1258e9a9cb3151c72c4deb8d7237aa408c3db10211f6e13087da99e316742cf8cf09fdf16247f74e3f808a121c71f42958136176c14a504f8a2611ba76cc2551db1413622f810309513c0e3468f02a097169c2d486f09f8716b47e14f878b263e1a824c5930dfd411e2aa8f0f094141160308420a08708fc11d8224a083178c238503f8b5e108a81ec05d0489127607a849ca077095407d82449c2310b46624d199b9e09fc0c88e109a1f191c17b488581fe0912441c883110a160a685cd0b08fe11d468c4d0b9a1e11e468550398bd602cc2a8854908dd40de30e8582a06b03d430684a0a067029c1544ef18dda1b5a6f9c2591be63bc47b0503184ae0f5a817c66f0d3d40b63068fc8a0570ddc0e15029839e408a813c24b03f540961288f5aa047092c0fe50218c6a0b9a409c4e50c7604e4409501f8f8a12ca80ec4e51ee9406e18a82f4a033190426050178436376280ac03d00ae3ffa809c0a705820a8a808c4c90d2d403e011801501c140361fb80e49f3700cc7cd500b8a9a0892804c21b1dc93dce0998f72a00f00f40928090a00b) (ReplayFast.packedGroup 6 0x65427a50dd8d02437294ac667222d4a4e31283e507ce04242575291847e08ec113528f847a0b4a946c1bb0d3d16862d08caea517077477d52899b223a1c750470382121c0a304cfdb10660524304516786de1a0c1a983510336459c3784e078d060d4470390fa9fa7095c7e9528786e23b1a100c201065940ae0ca902aa50b0054009820d03d14a0e9418c4d060a30fa941c303061e324a940c9eb0a062b4a93fca0124fb140c590527b86da379a93cc24b0a6637c26f9c0851be549de2d986811f193bde29f8ef6a2271a3488952758d063d926fec7c71bf949ce0a6874ea4e3066492e4bf38d022fca937c6ef0d3932fe2c68585197d199632e86650b0549b615382a324d717a41cf52698b661a042135267843643c2932cc4b06063242931c03b07e1498607f80f908d90ba62c4859f1db50a5e1be82e9052d44ae30c912aa4bf1a0434e525d8d0213da92dc24b0a6615524d6c5ad135949663ea82330a1d385691291ce935b064c02f40799c2a056a03bc9ad00ee267c03c898680ef01dc03a89e6935b2af44d68073140d42de34690b69f433e846155021881e481a6fed0211bf9495e2e791d48e8f02cc2f582a6827704ec3a351d18d0647420fec1cd076207f292ac0e122e542fe1e590be9d7f092c2998da51d7e143a8f7c2a3020647ba929c6670dad494626782269d0b191c17c47bf88a21aa40ea8e850a221f6411887bf093d493e0e68380a09f138482784dc83c3078425f8524a49b11dc1f7524b858e09f28fbc38905f1393607f8e4d081e45242228487224d047601f91f6822f045c118811ca493061439552478a5e1144288c5551d7e1442371c6e30705491635886dca4870a8c1528023247149062079126a0b309ec13c857120b1205e3c28816a47f0a8c88cc0ab223148f613680f30c1e370c743811a8f031d543c0523b86de1a0c34e4e8b84923a2a91cc5710af20bdc87d487f90fe21f401642e782720b9a91bc6ef22d60d52850d0a10489032e76f80caa373099c8dc50218e9e34927bdcf031e7e420a410c68306a50b9675c822284e30b9413847a38b3e170a3bbc131104240840d18777012a1e8c7bd52358bb6181a829c3ed1c1a414a919c26101361be26eac25f1ba948c631984b4a45f00ec61f522d93f629b40aa8adca4570f44641522981e63ac2913c68109e51d961ba8764a44b19ac32f8582a447188c37852218b56107a906c1e5241947ee01e91faa43f094c0e04eed9dda1b3290ec4c90919486e1b7903088cf1acc2c184670a5148660f386bb073d485e1bc921584b60f5a909c5ab1f1920e63408838a4231644317520f8c4210642564ee3881e3b8c37784a6a41b0784016511188c24442905c619220139fe0f38e7e9d2f0a4474b46b38d661adc2c152098c3212aa903c0ff095948162d486850b05480e1608f3ea403016421e8092a3ff010421e91a895130acc54451fd815203928fdc0a90059048e05291210f52048c89d47d18fa21eaa8fcc0a3015212aa8fbc143005947d63408db683a31dec04f829703a21be2173c63b05cd47ce03f8dc8a3e3176422c416181ee05828f7d10d1f3212aa8f6c6830de13ee60598fb8a3cb018c8f251eb8b9e172c2c151e98d021a620ffc017004a039208ac24d02aa030c0ff873d0e7e1cd439281af046a04528f3ca1f00e626ea8f2c5b70845478e03c807713113c761c78f1c9e2f191c1794e97839a3c5c74b46458c92191437844fb8d0a1bc432484faa3c316b413f463d8c7e18f437851df84920ee406081fca1e71acc87947cb8c6a04e481087cb0965477635883a2a3b7174c31751d982d205dc7004e3581ee38d28ebc61304da370a8eac67f0cfa160a8e9c375238d47461b88e6ea39f1a0434b51cd8d02103c41c82430959472e2e9869ca393042431291b70f8d471e1e39030a38b17342e88d44a387103c79c51c18d0213e28dfc60f01e638c28dec5b30de146ee6d98224a373099416951b790460b4a80cc4e120321362210c05d084105863098ea502c20afa8dac3e707c612328d9c16f044d46c6048805300b212b28d7c2af196146b620f91ab884a017425551a980b202428d3c3c706e640c28d2c54f0dbd423e376862e833f067c781874f1e7e423a8d1c54f234319cc36f519f8cce1a5a8acc5cf0b9635120b0c7c10ed5056e0b0800502b543e62d5843f0ba93f3e37b8fce9be735346f94f7d80663df23d8c58b0f613ece01b8fb2859f179416750e18d624562865c68521f1432634290c8a1771acc87050998d5e42ea84ac6852195420e34690989e7f16dc8414f318d6e3cfa1e2c3c51e611f261f287c88e97098c3a54ef79df63bda0c0c1850301380e77d8e028b6316c484a519d82ea13828cdcbaf0a662a928ccc601232f1ff41f65195802a007404951939412140c59f51918b4e164c2ea518f8a2e07a28c6c58321b213fc4804c0998120ac46395189a3120acc8c5c2af180146268b88c06a227444c3a75187815e0e4c0a481e8a30b005c00f8092a07f016481f5183836a09128c0c5a70c4d45fe2078f02a2d7015c8b5517d847e149a7fdcffb0f3545ee5ff82ad18b131a601d8c4697bb31a45ee4d7981ee35e28bcc5b104f50b3e2d882cea2ef00e46cb517598de0ac46025173981a0ac463c517185620acc6384f97977a0ac45e740a181423e5a8b7c25d0ec9)) (q (ReplayFast.packedGroup 6 0xd8446c41d3892225a2002c52d03a60c7c10f884b11660c5c649831f043e14b442588b321ba15ec2ba81750ada15fc441831707c63214281858f11da18cc32b8d971032001480f48b3805600640be9297125d212e1d2857f005600641f383e90df60c5c7f988a505ee39fc49884fd039e053c49491470116212c12488b303f61ce4478870d09d20f941f48cc691e313b438646fb87ca23b42728c86863f377c0e9c57f0056194436a84d3063e23c417a82f7070e0dbc1bd90dd125e0f940e984e511ea302c37d8c7491eb0f8c1f28cb483a70fa41f38e7f12620e941f18cbb127a1a8c341852d07ce0fa447a8929239624d46dc882f193a303c6678c490f2e06ac01c924d0a1e1e940e98fa891eb0f941f4842b1a5923c647888f4863f0c7c18c88f491e30fa418f90dd125e23c42728c8c91eb0f8c64288ed11e248bc61f842b07ce32046018c891ee636b492648f187ca321a476c3e919191dbe10f817c85cf163c31a876f05cd237e341835091ab05d426e48c583b60e6a459c0f5116624b4949891291731d6c29148b381e603dc4258637125922b61f183e70921227626e86d509b121d6307860d12324a4c4b348618b1a0ac430187fd0fbd2166375869a84e71694139483f8dd61b62391c52f218918de1f283e7224d16fe6bf86e124b516f6128811885c7174c22142e184a208367948554817b0b542bf802b236a16f4106832f0c6e0bd416b8859017a24d4013857b003223b42fc82e3127902f605e857f065e00ac17a88c50032009c2bd82e105c70f142a882a901ca45ca170c8df0bf2238a05ec72300420cbc2ba827f0afe00ac17a883f0a5a4a4c1ec83e307ca0f9c2a68c3311f6259c4b680f50c1a094437b90471f9230346788c8b199a31942df80bd013a0b8c17085d91ba9216616b883f0a5a4a4c1f183e5116622e407a860d112a094437b8e191f9238c43f388ad0e4a3bba31bc2d7065e18dc41f852d252621648e988b3117a22e437988d5112921762fc85f711f5216631b889d10b22234448857f0ada15ec2ba85f921b121661e382570afe00ac1b9816d0e460c9495182228c6f371416b91d310ca20fc29692930c6e1d92106c5bd236a20fc296802707c600641f3820d10b221841e4885d25260da416b863707ad218643a836905ae21848e988b890c34a4c43091d31165218643088d523a6225246ac0f5049a01cc08d87250fce1552430c6f3238e22f231bc24d04ae22cc44a8637117121668da85bd041a218442c4875a3a622a2430c20d10ea371443248598b7a474c46a4723804e00642a680e4841b1c8c43088d5041a0f441b78858841b40c42b6857b04ae0b5c2bf802b0aea08341df82f711e223d486c88910bf22232478c94d129217e447848f58326379c163824491ab0b5c44ec8b9117a17e444e48618e46218243ac02b0042009c1f1801907ce154495080e5186621fc1b6894090c315fc015886110ca22a490b90a91b7d21861e5921b10b3485c43a4723907e009c1f1801907ce068c3918dd710b20dbc42ec8a90aa20394619894090b34a84452889500e60d845e947238e46068c41f8dd710ba2534471807306c2216242ec723034620fc6eb885d00e6218242ec85d10c3231416b85f911bd21761b0885511e221661b78bd290ab0ed45e983d117a91c8e49e88ed05ae17e449a45bda36a16f4391484589fe43744b847238e4607ac013801901c2243c1f183e705ae242c2fb849111f51c8e16b883f018207ac013801901c20924296929307ce0fa44228973130603d408c87231b12477c0fe81cf12aa39fc4be4845907e0304124852d252621142fc897512b203d40e683ad1cf521161f483e71cfe2112428c0c1180d21160f587bf87c60f9c7f445bda36a20fc29682d70b7a07ac013801901c20924949884506f21efa422d29307ce0fa4060884512e636443918d89214a255473f837512fa24d41d99028908b03049498851108a2352428c37901824a4c6eb883b00e62204422cd911aa6386241dc0c1177916f60f582d7004e0064070883f0a5a4a4c2de83d70472096c6eb82490f7e030441d83b3075a211470c8d550fce1c946c8888100e62352422c88d11be24d44aa80731e9a2efc1af8948907703044168bc1111a01cc46f47bf8afe15b42bd857511fe242c86c88c50c6f03d470f8e188b7b07ac013801901c21afc296857b07c60f9c1d283c1055216f42a28c3324aa23ea2dec5bd121625f44b980c11b2238ac81445bd87b21bdc4168e19107623fc48388f5118a1f8407a860d205a073c35487f30f7e16fc2de8eaf1d7e18dc6ad483f907e0b5c42e483f90aa20fc125852d0dee15543f18d89108a4aa44288859074a0ee41d9886110961ac4882485987d20f9c73f8859039e14b49539022a55314b485292a7818e214c2fc854b10c1426611c83d690ab0b5c29692a923a615fc01582f5252621541f3885d0c1a1bdc9538551078a426442988510f7e2162954c36f05ae4a84953c85d108a17e443051b587c60fa48da866709ad46d6013801905ae4a9c8da80e4a54f0f8c1f38495184a25bc47d85f912d94a966eb9146a547076c17c52a184ae0f2c1eb529f80560f8c00c83e909b2135c337817ca53b13fc4324c9f99be323c1808c9ea537030460646119d361cec3084eaf9cc63abc6bf5299818607f294bc3e507d2) (ReplayFast.packedGroup 6 0x661ad8f58800b008400c800503da225445280bd114237fc1bc91d11152009e1ad8d6a800b006418f802709fa00141f183e9005604ec26b84d90ca2053c0e98965005600141f483e309ae194426c814f03a614cc0e790271b121f8c09d824b07ca3694171898283a714cc125884a8277001494a402b8042006400281d3027600ac37a92170cce443c1e741d3800a445a015c13b0cce00aa09dc1ed003100ae0138019000a0f8c1f383e909b2053c09d8e7f1df6148c015831b03961a8429d8dbf127a25644a682df031a19e4471838306b643043c7413b8496009c00283e307ce25fc6c580b7092a04ec4b5402b829e19441f383e91cfe3bec291831b03961a846df90270e721d043c5882f0d9a24f44ac8f071299009e0108019000a0f8c1f383e9116a135c26c8651029e05d4497824b0cce25ec29d86f5076e20c44bb8e7f12a20c6c8738dbf05be250a010c019000a0f8c1f4816f09b1006600283e307d2135c0108019080e13fc94f8667251622440e985310dea1a8c328857f0ada15ec2ba8257017a009c43783a5077e1b3486c802b10f1101e0108019000a0fa41f184d70ca24a7c333928b12f625dc29886f50d4602f448e8257004e0e941df86cd12062544015c82905223cd2013c3e307ca13a2010c57f0ada15ec2ba84fd0a06220a00cc95d09fe21ea002d0dd080e008400284ff09fa21ea002c02b000a009c00c921705b241fa015d0dd0042101c00284fd0ada009c2ba80bd242e0de446885d51bfe08848288c6a8043008400287c3004e0064072802700321534070402188ea4374203802b0042009c00c84ff111a139c23a90dd080e13fc44692a50c6e11dc306852d07c60f9423984b5088616ec7e744e790fe17ec4354477908a220223ac3e307ca0b8a203c47708ea101a23bc97b08ee04343b785f9120511de23a8005004e00640704475800a085c10e82211bbe15fc2b6857b07c615d41f2921711060f5c281869508862572203c0050a96438a1ecc23f0385091e3e783ee800b001409d824683db0f8c1f481ec863f0e9490b4247915a0014271852d0056008401383e300320fa427f84fd10fe256c18f86bf0cce150427384dd12d6092c0a781cf07b216ec2e9896d10ea3f24429863712ce091c1d286f71be10f661f183e5251a112218fc3e307ca0c7c171896c863f21744b7413b87c60f941f4813b063e11f461484e518450c7e1f183e507ce0fa41ec413b890211d41f283e707d230b42728c34800b43740028407027625ec1d2852d0afe15b42bd857508ee220c12784ed063e24bc6ef86510a0e22d42a689690bfe240a283c24f0dea14b41f383e902aa20c44bb8e7f0e762542276c0bd123a0e941f183e9077a474c3378951116a1374481814f1d2d11de09d83e307d211dc0f6892e88ef0b746df894307ce0fa416f89511cfe0efc3df445582ea0dcc192413b8a9604ec4b44407817a009c2bd8903026f0a9c8c44005800a437409b8407116a15344b484550afe00ac01083e30aea0f9c05e891d2436250c17a828111b209b46748ceb08ee305a274c3d70d2a110a273c4e70a9a153c4b744e79162152c45e44b5805600840138019253a153427f887e880f001409b840708aa15fc01586fb24360bd224dc073247911560bc866f1bbd101e27f921710c907b633788d482770f8c1f38c32826f437429683e707d2141c09b8977049639fc2a0895112f61a947af86f50762439c3c5814f1052377c32886cc826f141c002813707d204ec2728c0e82770f946054137826e04ec0f643d99a4e139469141ed87ce0fa40f684e5199d07b61f283e7198504ee0f784fd07ca04ec27281ed09a631120f6c4e507c60f9465a809d07ca00e423b83ef0f361e8438587f708b215642b08ccb1b2e0edc329413b87ca0fa466381ef03da13f412584ed07c60fa465d809d07b200e423b83ef0f361c2c22c84550ac6101c24d813b0df104de27e83e507d213a404e87bd007211dc1f7879b0f421c2c3e287f708b215642b085dd0bbe346c125852d09ca139c25a8133026e07ec629873909a61fcc68a86f50ca51ef61f183e507d234342728d088a0f141c86e80050f791f0e04591468f7b1f0c27f84fd242e22043de887a8f8715fc2b6857b0aea25c490b88830a0625743dec6372549141e45685068edf25e416c88568a0f141c0f590dd000a14b4123855289d30f941f383e91a26139468b4247839e092c3b792170afe00ac010856d004e15ec2ba8019110621fc12384511d4e184c07b87bd1de61f5c274850c8edf092c0e781eb00560f8c00c83e9034613fc4b4866709ba05f405e891d06ea3a9c07b92750f8649244a14247817a21ba002d0dd00090866341869a800b0f4400241d389fe221a002c00505f615fc01583e707d208640e982f505ee39fc93a87be83a71bec10c8c03116a0f8c1f38903018e074a10cc247000a0bec1d2852d0afe15b42bd8575043e08642a1854f1bbe19443b786fb12f6220c4bb86f5250e1a8c4a186cd10521e2c78483bf12a11dbe2bf802b077e0bda123c00505f6068c18f8ddf0ca213fc123431f805600643b74247800a0bec1d2852d0afe00ac1f383e9063e0bd417b92751cfe25ec4bb83bf116a0554123884b8dea20c218fc3e3190a001418f88b50a9a25a42408c02863f068c17d802b003207ac0aa817d18a2)))) (q (q (q (ReplayFast.packedGroup 6 0xebc43d88a308aa218a43dc26904ce02f43b791a710ed21be2c0856f0afa15dc90b90d890db0ebc422486b91560304427486583f6099c1d7829117d120ee486885f004a005c070883b1175216e42788f310ee01cc423484b84d2099c46083b9075e233405e8892907b213c05e883c908b0a44638445584d211523dfc26906ea216a3dec7bd0f7e23cc1d988aa8f7f0e9c1d488988f7b23a449383ad11451dbe3b788e9124e0ebc49c476f8ede0eac1da88f28edf24341d3895686ff06548e043358cce1a7a0ffc6f70c1a38bc6c841fb83fe07ec19a82d510810cd60ff837f066a23021bfc1ff03f60b5c1bf876f079632aa3b7c8c1021a0094133801724a90dfe46e88c10bf2238219ac267055e31e2156c267055a31e2199c37f06660cd46da41ff83f60b5c0fd87bd108a1efc16a857d0ede0094236826503fe30cc1e891631f0e212a3dfc7bd03f60b540ff87be908b07ec16a801f04ca005c42288649097212c66b485b8cde0c9a425c26519360a14632484586de0de40fd88450f7a099c0ff917306ea21ba3dec1fb0ede212c3de885b10d621b42dd869506ea485c43d8849125621c437b80f50c1a38bc75e487b84d221e6655887599160c1466c486f803e005c0468269108623cc47488ef10d20b7c0398bea90db007c132801722be0de4046486b803e099400b8865a2c6485c046485b90961ef41e881fb0ede007c132801722c6019c048885b108623f407a860d0dee094408d87210e4e1eec40a90350c5610142dd885d87ee110a42dc02504ce005c42d83cb24a9216e0128267002e45cc070821b078e216c2fc893890b709a442bcc8b1936214e17f8c468f7b07ec4258269003e00941328267002e242442983d122c602346f3894722e6038405e83c712661ef44a948539212216c422895310a622dc65583a723a624ca429c025002e07ac06083ad01c2307a425c2d503f5211e1338f96908b09a4133839b073a090437691b88f8733745de47bf84ce45cc47c476f821218948dc46fb8ba6297a0fdc8c70f7e21b441889150df6245c1af876f0f7a24440fd866f19451dbe3e183750ede2442418c36f0f9f09a413288de8f7f09a413287bf24f624523dfc25b03f61bec48b802504ca005c1bc87bf122237143eb8923113e23944188f5f108a211c07080c10bf2248446387cf066219bc60c48458f7e24446e28923108a2392418c6fb122e0de43df89110fae227c0e68dc5124623943e187910e8220c4423884585b217e4490483181823d5a3dfc3790df61efc48b47d784d205b41e383248f9f1bec48b8025002e0b641eb88e5108e1ef448883c7113e03840608c048f7b0b7c3de47c38df6245c3e18375074a1bec48b82690f9e244419383250ce6248c1d887d68f9f1bec48b83a90756227c95089228f871f0c48841fb83f60e9432886fb122e09a43e78911065623941d687d782f2227a0d7c24d00e606ba3e7c1fb0df6245c3e1c3a711c907ee0fd89110ede07ec48886fb122e09a413288df122a1efe16f88c70f7b09a41ad8c808edf1bec48b826906de245416f922a8e7b0234371c07317a907ee0fd889f0ca209a41e38179065507ee3b789230ca209a43de891103f60c1c0aa830d19020de443641fb8ca21dbc49187bd0df6245c0f58029002e07ec2968533123e1abc6b186e310da05f41e887be8dc71dbc49186510f7a244437d891704d209941bc91d1122a0b7c640835b118d07ee3b78923049619443de89110df6245c0e6826904ca07ec39c878b0dc60de48e889151e12247c2a08c9e8dc71ce43c5873d0efe244437d8917039a07ac014801710da05f43df835906de24540c282df0dc60cea3dec26906ea0f24193476f83d609a4014801f004a099400b87bd10da1dbc0be837511be245447285f912420b64463884701c202341af80c100e62efa3b7c1eb0ca21bec48b87bf06ea0f443b747bf84d2099446f8329122a24441ae82df02aa31423dec6bf0ca20de490b86fb03d60f3c3c7c2690f0b05d419446fb84d2099c37d83bd073608e41ba83d68df709a413380bd113e244437d839b04720f5c3c2837902aa21b23c2c26904ce02f437d8def073608e412087851246227c48883b718851e1600b921720cd1dbe44f8911076e00a400b837910da05f437ec15518851bee488826904ce02f444f83e3123e073c1d283c1124614d437e886d1e361d0c37d46fd92220f04491826904ce02f444f83e3123e1dbc32883790dfa1bea3b7c3c1124609a413380bd113e0f8c77f891e8dfb1e143a1826904ca099c42c88df0d360e7448a86750d0217741d2891b122245440c68f188df70f8c48f86f50a66092c3f6855487c7079c1f146538c3e0b4a31bc6811e02065412d82d906f2361c0e1803f2351177e1b491c68bbb1bac1de9099073d16960028e5f01b23ae22bfc3cb0db9001e31a80070cad15ee01d858f1f0515d600286670dd6471434b456d873e0e6c2b1c5e92001156600285d31bf1141e51284ed8bf2289a274c21d0152038a23bc03b08ed139e33f85b8896b00ec09984779f9a0fca23ac0410121101e2a9901887d3001435a86b923d50f9e2d28dd487cb307c68e81f118a90f8e13482670d760e8a18dc37925410b8e341835483db0efc818407d8dfa01f209dc60f1f9d02f61df88c4805703848c44021876237d2002d0dd0009) (ReplayFast.packedGroup 6 0xef449f4113817a0ae40fd802b004a099c00b83bd0fae212c070811304da213449f88a7052203046004113804a005c05e82b90fae0384132826710e502f615c81fb056e09a4012826504ce005c4488de706660b6c089826d055a02f407080271092228c0608bfe822707ec00f8267002e044c49f829118de227c44a85d30121044e0fd884d01e600ac134802504ce005c1f180bd0782251407088a71296211c12480c1039e14d4033811323bd0cce15c826904ca22446f381fb109e0ccc44a8291004e0b6442a402783f609940134855805624fc4a383c111490cce1338332909f0ae413482651122379c0fd8267124a09b416c884f18d60494439484f926609a41328de7124a15bc2bb82670baa022c6d882ad0bf2477449c42ad83f609b4132826718ba31641ad82ac85730ae442d889105b21f3c43842b990b622440fd802b003e009400b808d108e038415c83bf112a0a44156884f10ee255c039836110a922561328267012e3162423c26504ce211c44a88a1850621ce5ff82b118b121c60fd826510e609b44388c5c90e700ac0fd8267124a251c43985f906c2252c63783c1052224fa04bc26718de0a0c04b485b805607ec00f8017077a0f241e8885b011a0b643e788a090b700ac1e383d107920ef40fd826904ca216c16c88df114322841368947114b17e44a548a183f609941338c5d18b20a44450485b83f600941328267002e038442d8847112a0a441418c5890e30d7c1ad8870914324fc1af8876913f09941338c59050a31f244ac26722e922461e8802a911f022c7c2488d824a125a3dec7bd09210fbe01c83ee910f304c1588c7c91071abc71e47d786e61f5a440c14923ed21fe0c891f290f714fc879486f800a0adc0fd8e0090d740142704863849637c20c0c2630301211629f8e02907735dc90347bf820e44c23dec4970a8e11c2199c12522e50ae61e5802a855b07ec493829111d100ae01582ad03f6099c42282b900560ab40fd826904ca23041368ce705be1efc47442b98572486c01582ad03f6099c42288ee85770754797402b84d2099c0158def0576213c156801f002e2334199808d0dc621da199c26904ce00ac6f788cd055a212c43d42bb85720aec06e826904ce00ac6f78332857709a4133802b1bde0b644a9894f0bf623ca156c2ad04d2099c0158def11e60aec1be8c8a8577099c63c42ad83f6099c72082bb05721ef406e82ac8f7b1ef41348267005637bc2fd894e8f7b09a4133802b1bde1ef441d81fb04ce39044a9483b85b20aea3dec2bb0e7b0b6448442ad84ce0ab48c5471788e608ac1148d371d8a30922efc0ff09550aee38b82b903f6099413382bb1082210c14883a71092177c426826d18b10aee38b82bb11820e9c3df88c885770ae438b801f002e485c3df921b011a0aec47783a712490aee0fd826904ca09b415d88e910d20b7c0398be4857707ec14883a7057621c238bc2b904d2099c0158def03f6007c1328017109e1c5c90d88cd10ee023449f807310751c5e015826904ce37bc0fd8265109623cc466893f04da0abc62c4333a31223ca15dc1fb04ca099c136807317c50ae615c826904ce00ac6f787bc857321ac44c824b04d2099c0158def11e6073443181fb04ca317c64182bb05721c5c48486f70666219238bc26518be007c00b871711de0b64425884311821cf443447178e2e07ea436c5331afd21ae43182af03f60a441348267005637bc1328c5f03f623341368831127d219641888ee90c709a4133802b1bde21fc3dec7bf0f79217e29a8f1a8edf094c8d9471784da2302015c1fb04d200a41328267002e1c5c01588c1121a09b43b780bd11321efc43788e903460edc0aa817d189d1dbe01581fb0e2e2304136826904ca23cc3df876f11d20b7c673402b805617e442f871703f6099413388e112ae09b41488c5890bf1c5c01581fb04ca17e4470826d18be00ac2fc826904ce02f445d83b30f7e24e238bc02b1062252c2fc88ee805700ac16c81fb04ce23744c0890910be09b44a3871710da254a38bc26904ca099c1ce839b0dd61c5a42fc26904ca099c42f8953017a22dc1dc8c5e90bf07ec132826705220ebc671483d84760f5a22ac2571d6900ae0fd801f04ca005c41e802b118221bc0d1808d08aa23bc41dc26d1799115600281a30b0209a42b7857d04ca15dc85b918c805720f4134801f004a099c00b883b08aa2f54046884b110600ac43d484b84d2099493d445584d2007c132801711c22204466886508aa023493d88ca88ab07ec134801f04ce005c148886519e6023416f8455119120ee41e81fb003e005c42f876f08aa023441d85df10c621ac136884b11c121ae4a583af127d218e1328bcc9077009400b80e110762ef41d7886a90bf07ec134802504ca099c00b80bd073a0e6c07086eb047e45ec1ab885f11c209b44a5485f83f6212c1dc826d114d20f6134826710c6210c42f888707720ebc41e4887908607ec134802504ce005c43f82912312213c05e80e0910707ec133884490c7218c46088e1109607ec1338883108a2332441c8c1110309a40128267002e00ae05e802a90c709a4133807310de2204431888f08aa24e43b783b3017a22ea440c1fb04d2009413380172312038405e903110fe0a4443b836d10f521fe1338c7090f707ec132893f04da317a431c3b9076a)) (q (ReplayFast.packedGroup 6 0x199c0e18515000a1c4a0f8ccd503e23032002c0d50aee11cc249800508c636ac1bd917319aa30346238c79006e07c47d04c5998160ac463a4c1198f60ac46084aa38a7614c45514c5583c6077c0164333888211d42c9833298a71a6c33e82f4986b164c220920b008230d2278c4f11d9d3146058846e989f21c40954c49832609120f2c02303ca1d6c2954c4582ca05c443748fd91fa310a61ad20723610016094812101663f7400280931bda079c41145dd8bd6099c45842eb85d60ef42ee4c2d9bb61242614c4b72221308e25b853f1ecd307e1c38832983306540e14c1790de0b4a609c2c10e8d303e1208d931a6e1874256464d829a19347d54c0780aa0204600c053104d2fae01f906697d31ac41e086da97cf1a0c8584be581ea18347184be384ae076c1df8222979b2f045a28b3f0bee2d1a5e0d08d174617fc5d9452788da11ac2f38526977f091445b906697772eec0d681a918812eee5e981ab17912eb6129904303852dc63228cb695eb0f348d14ae9807e3faa566c8b10d352ace01e8ffe93ab2bc45778acd15d21c8c57a49838406419a4c0c7c71da125fe2f2809692672acc499497d8c863eda4bdc3eb088525e613681608443088482849778ae615ac2ea4975839e49e23e5c4e50f9525ce245904892e313fc5b8496f89161bfa4b6c0571f8925ae01182a892d310bc4ae496780223bd23e8c9550fa230da383c3170e0d001e2c78331000d25962d5842692bb13944aa8f931ee9256e01f817c92b3086c24b49578b5a1752404c561101101e601d807892ab13946b0495389ca3fea4a7c94f165125460dd8094929f14c4596400da3e20034918494d8962136a4a5c4ff0a062eb24a4c7a700763f824a3c1791fa525164ea853113a1250e16b8a8a9283049401e8e29012124fe581853115fd24f600d809092730de47b2493392662ac42988aac926b0de40e149338a6614ec5dd493196fa2e02497c0111c5124b62a586671bc124ae2978da4908b1bbc310861d107b198434d448f83ba2114200848e8bbb0da42ee883d06a5208641e882092530dd48b74927837a460a336c03d1da5198633686610559249621d90cb2249248e10a8604924318d42c586c7123f176c32c88190ef6366c14b491d8206041c42d47078282499a1fac58f08fe1b1438383f482bb05740cc84f49237122483446e5857a1b9474a48cd81823b02460c6af2115217e340869a9083073c42f43e380560e940fd8267004e210407983d1118231e414888cd07c60f040f688db11c2224c0e785350492030473d491984a6395c0b783d8922f1bdc315491581e61a12489c4cf089914f6124853d2531234e01388d284e712dc27a4187830a061c13949119b12477a487c0271181243628a81c09203151c0ee89009217018481e49098ba21734156490781863602482c6671105240e3eb82249203095470748ff88de179c36e48fd99660c1c641454984ae0f2c0ee8d4b0a9237da47dc107005923e62ba8d6286d70dac76348f58a961b7a479c253047e088c478c0d301b214523b7c54303ba1dba477c4b71e46150487b48ed9eca467c3338ef11b4123a679f87c723c923960e7824b0a211a161288e2082bb13cc781868505e90006000800b02b9238e2bb85ad0b56019401647538b9e0fa435981e88b931bbc34c45c781aa04aa139c75304e5155e2e485570b8d1de6019877891b316bc8de448f8a9a0774422845b01be123a002c0051be51996002866491ab001492b48d1800a385208ec0050239232e0029224919300148fd4467800a119a359c0050d65231e0029204917b001490642e5800a0b9245dc00523b1060e0028182916f001475c48b5800a4712459c00522b122c600291d4915b001474148ab800a47aa454c00522b9229e002913c914b00148c648a3800a452a44fc005227d225600290e4910b001481b4877800a3b62331c0050cc521ce0028f6090e300147b14865800a385a42dc0051e4d21560028f3a909f00146b9484d800a36f2421c0051ab91f5e0028ed68f1f00146f44649800a35122c1c0051a9d14560028d4c857300146a8402d800a00b2156c0050b05044e1d58f08817b192428a84c0812f001438985e92449009e08980970056007c1328017017a0ab442183d1004e21a4046835f0571009e04b82ad1086009c01581fb078e226412483bd11e607341e4890d01e60f4c1e880bd109e24040c6870d0fc23a6a156c027017a044c04b802b03f616042b7857d0aee0ab4479884d06b20d7c86c82590fae1d9416c890d12121a9430786f30f1e213c48086790dd21db471a88fd10aa1bbc2fb88f908b6177a42ac02b0ade15dc34e869b0baa0c8c04581c4909f1a0481583230d351e3e48689090de607ec307889904b223cc15b8581005200942be89050d7a07a43c789010d0206541bf86f11b92221484e903e8f1f14d433c8f6b0ca21e3a426c0970226009c15688f3017a07ec01583c907a20b6448689090d4a183c37990a71202212634088478cde1a6a013c0bd012e23a401583d1004d0ae60398be6855b0ef4015411383f609b405ec865012f00ac1e881fb012e0a4408980bd05b200ac1de83c912a617e44ab409783f6025c136826504ce316204bc2b904d209946f38113017a15bc2bb8267055a316404b8c6f0116227c199c2d90ba90ab601581fb0522) (ReplayFast.packedGroup 6 0x163c82948618bb62182091c01b0245074613081d08b7f14cc2df468d8a723f3a0cfc68d033d408e12991ba9fdb0a1c7f64877805621da80fc7ad04ee436a6cec0131b3909be239826e9b3320746cc4e3d85b20f8c71e500d86523e2426e500589ba13842a184c09fff302c64d451b8a3612427fdc49108e23fae29f8496927b004c49e4c8f860a323a13ec571003609f2456d0ed11593fa632284f6919f385c6c288ce907b172c46a883c9fc334042158d0491af00ac438416582ca070a27dc19509f5233e46784fd11ad3f4e15c84f69f9b09542a182289c7b1e3c71e4ba189b23d1c80c40bd817a1382524cba109fa140c5244ba1974228f27e2c37f032a41940e34fb7816217b21e1c32907860be27d9cd3104f9036606980d9005923de7818b4290d321a428188f69f5b080c72f4fa98822119a7d0c6af0de13e563c7862e96872d0c27e850314193e4e84786d89f0744ac317487397aa0a0c62f417182e2059401641df83be21ca5a1ca0709fe2d0a7bec6430f1d3dd6937862e9ee716348cb86029c5338a4864802d08ca0ab27b5cdcf04f53d8e79f85ab21aa10927b0c8d91bbd3d663178a5f208137c631686930aed2d2650484ff16912ec630b8df095472a8c5538533176137be0158229045600fc45b4d09917a1492065c03901960fba535c52f0a7229aa2d2c02b0b4a089a28fd1f9084d137e28f84de82930e5c0a482f898a322f4628485581ba09548a48e5f025640ec42a4adb9cbe34ac6f74ad7961613fc4fe4acb9bda3422391cad515a22b5c565872315b513ee27d8ddd05593d5e02092009c5306647144f518aa6087c26e4f4d87460f3a79dc8b10aed00be2cf802f1f593cd60368f4709b93cbe2b884269e530a9c057877320e92f3e5e782af17a931f68d78c7c80f70a1c03d451b88e2146c24b4f27816222f42384f19885e331270bce1711513c26662843117b53bee24390489deb31e41578caa9de7105c0164ef198de0abc64a4eef8b1a1b148cc4ba189fe2e82776c515005a01b40e14edb9ace13442494ed98bd20a9276bd071197122868ba88a11f2d3b3e31a8cd89d8f17a43784df9872637e2762c289110d3b061518d27247d3afe4f88af389fe2bca75cd16505661f0a05ec0bd09b93ad603288b69d5f18f4323832a9d4f090c2554e97848608f40e14e83815e41ba025c04b13ed39061c382f30af240ca71ec5ed055938c682585d49c5f02bc1544e29897613d2710c43b1c7e449a70fc6b90d6a242270bc043038935761d186b51ab938561c3822d0a4e17b2707c0a90bd9215607c88549c071bbc34d4e01a4e61eb26c5c5ab1bb935b63788d6d1b1537fe0b5802c9a37346c91f451d87221474942418381a6060a278c5e909e137e61228145828a1d4a35dc6bb210937de01e8cbd0cd937d66e291ec9be744840744df18c2a232c8814d278036349a6f7c90b084d13c61c782a4894b13c425282449bd3030454a4ddf921610926ebcd3104f1375612a822486af1bac1c583568da71b4c3784dc58dd60e2c1a94dbd994632041838c409b6b44540d04dad9b9e09fa6c9c3470de10576116815c9b171ad41564d778a762a3a6b9c6650b91357635c82ac884723642114d5b856e07ec14d838d0a2a09126a9c8bd0a513546022900c9a9f0adc0fd86230c3e353646590b28bcf179c3784d4b899e1a7a6a2c661065134b634886f0978710e42178bc29a4f008c0d04d238c8e350268dc38d048913c603084f09a2f02ac0854d1584a6088a2c4c0390b1109be1378c328adb029c2b682a29a2702940704d0d84fe22dc2c182448ef3090411e822688ef1bac34c400b83523df423b87a500161c6c3bc4c0b9816311a684c1a1048933ce12987728b13162476d4cf1996210dc5ea4ceb837a06d4890407b809a167c03d4cb3861a32ca674d12101c9339e45b824499c705040164cdd824e047c1224ccf839e1a8c7764cc780a642aa661cfdb05e6329e0cb82e298eb192436b4a698a2a29a2615c1450341302e1868cd88e032af427e8ac28b530ae427a43e78d02437a188c8cb159902b605880ad0f51012e27e84ff13e1001683280050096015c2d484cf098613447c3848b090a330c29f801d003615340f48c47199a334c1ef837b02660f9c6658c6318163ecc12f8037013a329c380838d062230ac63a4cc3800a11046f6812904b602523a9c64705e916a600285a90252330c6f6401f803a007c00d85cb0ea5330e2c98441198617542b885a9000a049400d8f87092611c4290904a99870b642d44c9f8c5a44022eec5e708e116a6002805500a6419422080950b5218b42ee8951037a470464f84db0d26331c6618b70998f110404a85dd037a010471d4cc38a3e1bc264fc6950bb932261cc82a88eaf33543658caa8bbb110404a800500aa1d5c2208095000a41941bf801f00363e1c2c984d502de1a6c6f088b120a2124c2ee846122e632247a88cd499132d4427e8b468fdf485c04a45a98882025400280550b2617542d4909104b6118c26a81c285570e6415547b58d5e07a22bbc3e90de100362c585d907be142431987ef0aca1ed43b8800c87cf04cc1ef85d919b23034632809d006e18cc2c583e68667139409986331f2a2552002c0410882024c19980050b52118e1bc869a800b0ccc2d38577088211d4020809304b23e1c26a84cf0d2a))) (q (q (ReplayFast.packedGroup 6 0x14c45c6482984ba0b5408f923914463c4232ec9f719360d6c1b0865d0cce46f232ecc9b06c227dc34782770b9a174441887cf1052197445a866523da21348b382db23460f048548a23194d20a641882770ba220a437691670c86242442688850bca20bc52d82db106209748d1822f14360b8c45085ff1146293250dcd311ccd20be2dd85f9143a294c37b8d7b101a363c4f68e3490531a3c13b85d1106219442e687130d42387c359831112fe28a452d8a3914ae0ed437a81d50a621b3441788290fd21e2c74a8a1b05aa40944c94a2984ee174441885cd0622178c2fd85f9149e28ec52c83f7074e075451489951dce28745198a2d05c629061218652946717e4818917113ca27847244a2d879e095c2a68495058e086c5d04a29a34621541e74a239cce007491c49f799362164701869b23da1a044fb90e5142a141c49685fb144128561af84ff16c927de8f6835b06c228bc4fb85fb125a28aa4fbc35b23da0d848de47cf8ba21f3c8418f7b0f5a38043a7901f1fb6187c70f871293db09ac8b147838f061fa470c852d0dad2636692805f23811e068e585d30d063b24635428b85161e0419e450189aa113213bc50104ee23a64f388698a062af213bc50104ee2d0c434868111d21a7434d85910b96197c26288cb21be1e3c92e85e31d4d23a62808b430d0209dc34d866b098a13d491391dd18d514064c688e923c614024c6c8e90a0226342818a22931b23a4701885919361bc48f68f7c91d3140413b84cf2111140664d88df0a0248ea46fd1b523b20d6c1b08a288a03326c28088591c061a6c8f68681236a28b475f4501993609dc46f85011d7e27c41ae909715c1140664d82771ada140246fd1b5212e25c2280c3e30b221944296835b06c228a44c688df0b9627dc35086cf0d66291452083b50dea1b3441787e9204913d63a78d2509e613d42da805e84ef09dc64d43e98bf22be213bc9ed0a020fa413b927f06c2281a1f4d23b23ca46d213bc5011e9e27b46b683e30b221a3c1f491b504ee25c21f4c59106b60d8451488df0b9627dc31f83e90d6622cc1568a33148229144bf82d70a6228541488c7a91bf164488089770baa290c38985ad0bf2237c52286b1198514064f688e923ca48ec34e86810a01479691d869d1efb1a0451648e99e9e1a3c4f68d6d07c647947be863d1156178c8b188e91e113df62c8878f241619048a98f089adb27e416c85910baa16b48b149f998d636ec91d82d51ed527de2c887131efa459a4f6cf4f250247ac1f189ed1d7e27c4340835d0d3a2b842c8827693db47c41f192810a06279c33389fd09fa27dc5f9865f0d1e16447a985cb11561e3c6b68fdb13de1eb44f685ff05be27cc61489f90a6233ea13bc65f17e63dec3d6908304ee21347ed8d6d0ba947ae8f592811d7e27c41ae82d51ef62b828f5d1eb23e3140c27e925f13ed47ae16c91e58b2217542d58f08a3c7140c27e885f13ed288e27e885f14453d3e7a78c9aa3bf164c8eec5ab0ba947664f8835d15c13d3e70188591e9e4a0434d91ed0d0246d4280c50109fa288a280c50106be2d927a7ce0310b21a6c8f68681145a3afc7a7850106ba2b8a516c36106b628a427e8a2ca37747b48dd91d5a3aa0d841ad8a02a3ab279c1ae8ab8a38b47141ae8f54a38b2b942fc8ae6a37b28bc2fc8a30a367478c8d951bb94022adc8dcc35f163946d65b18a1f06be2b4a8d9c50313d546be84d82f6a103468c81880e6a0b7420482d51a79ece08b490c51a384ba0f5a8ccccab188e0c0c6455197910a129a8c6cbff03de30ea289c4dd0a2613828c5ce1f073945ee41187c69fc721ac7f150c3a1862faa28cc497092214642ee515d904a0b4a88ad1150849456601e9015182d448e3178a5f2245452e01f8213040e3b4a8a3cf3510d545162ba86f0a27f110426e513d8d2e19144845131981a0acc655512b88fa3332767cecf1915445e2b88dd10ca5273e4c784ff139d23f694188fca22b36ac46c51119f721f1a286c1cf0a19443e208845d055940f611f903ca1bb138486e84dc9be703a46938df2a20b19bc2704dfd9bfa3cfa788d09b1e21440e30b85b8a1ef11840f450f384ca0d145df4dd583ba3752873d0b1119537562a18dd4938313fc5a74989931213fc4e050e5944a13fc5c5497192e2287a827ce4f10653f8e26e84e1209e144c7f150e3a13644a286ec517098143662f1846ea10b1a7c70190848bcf43f431e45e38bc6179a86ac5e30c42353278fc53f1e3d43467ab8c34a197213491b50c9a3da36b283fd07f1685430637785df24d142de0a09144a16317a42f28d2ca15714e45534c579a3a30e40f78c569f3f0e4c7cf82f8a14f15c42b4857918591a2e3458e68a1333674866508d8ae215a42ea508ba1a221aa842c43f240d41fe1fb8b48a0e31bac34b506da0da3e62837cfb924323e62836d2191fb9414e05e8da0a087221425646a78fb61a9c7c54b4d964e13fc5004b3b969a2c8c53d873b167540fe5398b2d07622c7a81ec23b0445002e21a800a980f006c60348e58a662392490c3051241218624088608247028c09142e580560b9281bd10920d923ce01588f28b8f03e42e34c298d6e30a261acc350009406e321901a90430dbc41044e9891213a20a4c64b029140ae21f921297e706645f9477785b20f8a183c3070eed09c612f8270a04f) (ReplayFast.packedGroup 6 0x118c26a86d293f31bac33e8e3c91ab18b416c83e30b9e174c46a8827136217ac4fc8edb10be30cc57784fd15f9209e1338043014e1454413484f84b221fc0e28989109e04aa4f6c4f10de11b4e2468bd70da627b24c4c23d1c49019620b806491ab172c46a80970d35080600c8db104b635c41008dbb1a3231aa48dc5ab1bbd211e37b89748f03380c2c891008cb7090c42c8e030d3622c421382db2292213c70746558ba21952313c5cd0ba2189a32ac25b038e06446b891e10b9a174c6c381c51c2e189c16d86550af20c4232ac0a90e0e43fa313c19104860c4442d861f084f0a7c169427789e21bc482586268403006412d81c7032235c432d417b8d7a0f3c10f852481b718943818109236d006606d902f003105ae28486a681b705ec00c8a0d02f6006442480d10cde2164701916301b60b548f68dc681b7006406d817b121e2124068843b0ba641fc1fb916304fa19bc70188590b9a164c2dd82db1e72474c5ed8311219217b400d878108d605ac4418f4481b700640bd80db141905ae5088a0b205a261a06dc847088a17442e68a1b02f6243c00c866f10b2380c42f91ed04020c4406d90631691036e2bc91d30cde380c2e885cd1ce63fac4c48c2d08ca11740b58655084e0ef41e980da840319bc48791d30402039c8408127077a37cc021900c840317342e883110af2474c3378e0310b211144c4804302d6080409391a301aa0ef413b802d0bda43dc48542018402246a423c019088a34943418846943705ec00c85d3141b21245a1427787a60ef416a8276932f031c06289969407097409549ff8c4a042416949ed94ca268457c8f2d15e125ce1fb80e69237471c1f1832d064e0f5c6ec90b70c8e0be411c8e9f055909f6160887305d60a9413e82a291433f8c2f6451f81521772141c32d077a4032100c17920123f6428f417b803219bc141869f0ba61a6c33e8e0310b247b400c82d907c620f42e785cb04020b64450832d064e05ac0bc817b05f2376468983a091430b644508329123617b41c38f89201a25cc26d491b92363bec27048a185b205e40bd900901ce18142328e3c84030a0c34f85d30d361a04025867d1c0621648f685cf0b9600644ff88a11bb6280c194820105f2008c4f64a039db627e46198a4893ff0b5c13d49f99db61242025cebf0a06012a4f6c2d705450a0e00c866f050522961eb823921c121ce16090588a0b006c00e918f12150a0e34f80190cde326c452916100320a0c701885923a647b48f08dc705aa3f62123c2470a0919568d183d7251e0b6a141c8a5193619548c489ed10e60acc5de828317fd27b616089ec8cab00644528655193527de60a82b118fd19568b9865522c127b68d182da853b0a7416d49c1921226c62f285e90e25196e8f091628cab0b041de83d309e23e3c8868d3f0de20d3468d43f9a1360be206dc1e9121501261fc80db0091156e32d855b0ca9262643590b7065125fe339854b07921b7a452c01912fe27ec33784ff114925fe00c897f229e1a0449685fb22d925fe4178c9b035a2f6a452c85f1611228e0bd8dfe8e2b0b5c79f465d8a623d6c34287e104661f5471342778b8e0a8a037c11f00dd006600c865d04ee497c06842778e2a09dc32e926f23b51c5632e869f0cce197400c925f15ae3d4c32e925f00321c5240bc0a70f9f0b1488e465d8cba09dc2e980190f9e27ac56e84ff15b21a047b288a28f9f326c32e82770ba600643e7866710b2380c34d91ed0d022294496881713f51f3e64d865d04ee174c00c897f1eaa174c27f91c50f9e20a4584497f90b2380c34d91ed0d022b5c7a988a586ba13fc57148a38bf22b7a417c5f913f920a62fc8ad6902f17ec4f9471595ae13fc2fc8b088cbb09dc00c8ab719364754341869b0f9e0342145ca0100e626a200cc277003231ac764923b0033197400c828b23aa46e4500428b80320a2c347865104ee174c2e8865d10621f3c5a6865f0cce0d8441440198cba09dc2e688a3051600644c69162803319442e685d30ba216ec5a6865f0cce22942be882f1422280c5098a0d0032261c128871512fe27fc426871280330b544ff860f0032205c48b482f89fe20bc599810d05aa2c6c6e38d6a91470a2c347865104ee174c2e8865d10621f3c5a6865f0cce228c414ca131052261c128897f0e26213416d497f8ba628442e685d10d42387c3598a05141e0eac2988e231eb5228e27f8829105f384c4d848298b9a09748d182d521f608bc50d9162851709dc2e685d30ba216ec32e88591c061a6c8dd91ed0cea19f43408b4d114a2f4c14592a1125a2d243c08a11140628344ed824b0a7236943f2877f2236006477c8a0513fe0b741e08dea8f0313fc4e0807314fe2c6c307868c8d833c5c13682df19c90a2e2e985bb0d82280c50689ed031a0a2a360c4ff1e9627040398b5116661bdc4d882d51636371c307826d19de0cf43608efc8e0f22142ef465d84ee1e0464d82770cba36ec91d869d0cfe31ac4fc8d251b5a09ec224801b058235447628f968cbb27dc333865d193627dc383850706be2d9c33385f916d11c1e32e89f70e0e199c283470793ee199c64d81ad0cba09dc4fb87cf21ca20c42e888290dda459c3218909109a17947cb82db23461c1c5dd48298f9e20c434785cd0ba21c4c70f86b3062225fc7cb80b71052262427f8d551712)) (q (ReplayFast.packedGroup 6 0x380444782590386064c0c784cf0cde199c32f9129234636ec11f81250d3a0f3c33f83a31bb6124a700d1dd1869077e0f181de9bff14ec5644deba2961cb26f1c3a7076a2bb2677ccef14b9356e1618d5a9bbb35a41a192189b972b142988ac899f742ec2334cf5849a48a23a4cd1d1a5e33ec3a48cf481c705e407144bb804612ec7e9415d9e06057210bc0e7042e33a26e4cbfd1b332c945918b131652431458f4d8b8a4e14926c3c20502f926be07980f7135d042e051810a9a2f33bc1da8a6e94c70ecc1d38a6296fb13fc5c6490d8106243205ac0b523810a066e78280926324c45be852f1721275e29b853914dd25164a285370a5e275a166c2cd1a2d25964b28444988b08f41218c4503850a161428cd69af707bc6234d7399362f6c1448cd69ae322c434e85cd062131868498c609adb173c79d400d88f20032615cf37061522961e088a4924302bc7cf477783ba3f32247c777091d1d261578920820f041c76546898d1230aa213c3bf0e910406080842699c70f047d742d18bca0b42134c26919c525861f182d912c11cf639e83e291bb0f8c16c88dc9ad70e2470a4d3fa18e3ca2686c2651a19333e1248e7a8b4b09542d245358a6a333a4c1c239130523fe05488fe9a3311fc77740b5847e090c05a4cef876e0ecc5644ce587522aea670c8b70451337e596853b14e5330e0098ff499671f3c3784ca782ee05a40164c57a01e43c21f2c3e518ad2b8e0a0906b15c60bc2651c0c3157d0e561ca86f0992344444ff4ad194c22adc1d68ad0991f03045914c89818a266a168c2d1218d31fe69a8d3b1d6a08a2185cc7f061632cc621430b86160c246264c7f992a328c1878c4098f7022463bc083005931b664d8cd9061632aa635c443089a01646f1455b9c12156a26dc22d09b5312e84d82f0985b42742794c2b882a13ca5fecfe50a5e14e45494bd3895612a4310842488eb015c23a4b9f82062e2644284aa96d308bc1124b1b988e00dc60643e596360f925b3d0b721152d9610882051bd92d8e45e852a963332ac0fa8c0c8983135c58c84c096b31cc40ad46d3841e1b4a5a8c2f10c960e8259cce1f073d2cce2a68d3a963707cc0fa8bfc963344d42704afd9dbe3fba578c241047a088a570c22d09b923ee1a0834315c21bc2081c10311f52bbe6cc8832943f426c74249bb96b2287c5ba89bb16c62b4c24dc24d09351e566488c5b050e2f42109c213040e091205ac0b505710eee3ca83ba95c7192c7a04ae1848a0e5c8d74ad9a0422aa2532c1dd0a4929663588f169477350417a818f0381052613d8dd70292373a519cbe119c20a1c6364a2d97c20c145e84a298186045a511cc4b061e3382067cf7f019e027463b4a1d89ba08b447e4a1b991e337a506cf391a4a27fa4d6c9ad195527e6859875311f926b666c830f188d180e7198d2508850fc61f886028f6b09ec6e786b104f609e46eb8dcf003600743da49a1875a0ee45cf41bf840a06fa4cbc3bd242d25ae0578c88872b17a41ca896b1d0914ae359852a8b8701342cf85c2919b09444664989a2423b92478c1411a1d236e16c83e30c2a185c6b948d58956465c083842484030e5410048cf906e2c6408d48c7932e299c06089a2912729e41d88b3890ff0b641f185771a1d213e0ce8107226d209e763903287e31ff41f846d1956e1b4456f47519856427a369c1690406242c01646d1877229821e1c3c30659170e6e585c28d1b362c15688c71fd1196e1938f9d06591956212922100ba11742554627a35648822c0c6c70ea10a865638ac90bee2afa100c5e90d79074e1f48af682f7373c7d9417389a2113206ad09b05e9006600c8e9102e600640e280d50d3e435c3db887f1b7636c490b83230d3a19fc0bd83a303a505ee90b866706460f3c13388cb0542216a0b9c17b05b6035434f86670032035493789891b6235c46dd825b1a320b4c0e2921702ea05cc6ad83ce83a7199c1e7417b81aa3dd2074c1951e06377413f40d582f61b4c00c898901d2189c12c812b00321b4c0bd80e90c4e37240ca8259131207146d8865b01aa1e0448d84ac81ab0064369817b01d2189c71080d522ae195206ac20100321b4c0bd80e90c4e096406a8e17112637240ca818f038a262401583a50b02053c346848908b6236c26084d70ca2199c0e988e08d1b123425584d31c05189e4c482db04b618940e389ad05a503a631380191312096409580190c4e37240e280e90cb7086c01588f081d3189c00c887f1b9206544b282590da616ec10080e9119e03548248bd715e22bdc5328aef0c1a1a32074c62700320714021887f1b9206544b290d723c2096436985d1088a39e48ab80e909aa196a313c17b0da600644c483e305b6096c6b881c70322478432982d31c06169c465417b82f6213c00c409784ce025a0bdc8d50da600640e285bb131208046d8882705b6096c90b82c50c4e246c0bd85930da20efc10f8823092a30945eb8aee8da31b445eb8abc8da32f5c25689a115e22bdc53280c103fd05ee4bb908d242e099c2ea88b12446118c1c786d1099a0c8c411817a8c4f0064369825b038e0b6c16082670c4e071246acd8700311b4e00c81c50402262446a85d31b0e1b4c8b987008da700646c380b700320714100898911aa18b416c83e30b96173c2e98db104b6485c70b891b043602a48fc80e713f2) (ReplayFast.packedGroup 6 0x215a05ac681000e0cc44698909136202d22bec85f08e302f417d81290242049403f83d10d2a11c491391c102ba08fc47e8beb098e08a2238c0bd05f601fc34a83d1000e0cc4469812921a20484524808701023cd450e910b177d02f605e83d108cb02bc64d40bd90ce02f213bc845095902f61988007024a44c459140af84ee001c19888d306b201fc86881290242216470184651492021c04085d11e6a00b40578d711f6e02f2057c359015e02f2232c35910bd09de16a8591000e0cc4469835902420b648d1865f208609dc03f800706621a3c469812505b2179c23280b522e6464a05ac125010e24242f180b488cb01fc8b98b4884ef1a3c4d8827687df43b41a8864305590cc6092807f21a2418a05ece0310b2217c8f68aca81633c74659400780fe43440928007092100a645a86d8800f0fbc014833108e2193c003807f21a204a409085cd0afa008c23280b111962b2c5b380bd22cd15f609480290662193c0408471010e01fc86881212082177401687131e690fbe01483310c9e02041f784718afa0094238464f80fe0b643c043ef810e17442e68e28866314fc03f90d11119001e03f864f114e04948688497098e0c5c191831d05aa39b417d8473000d0b9e5638ac5108e2972003c9531dae0b9c0038bff18b6319c631881307dd0b9e6428bd3197633043e58cb4800f0b9c646800719b50b9e3b88c8719960cc4173477192aa1eac36187710f3640741f78c0292a7257476b8c99180a317464e895307dd257667b8ced19fe340c7f0895c914f193c433c37523451e0683a908d08e113d627a8e9d09e5193e03f90d10252048409290c2805301fc8688121024a12b482685a70c3a1e0404380810c9e4214377807f005200b4013849720ee219a014c0291195193e09081290102021c45386ed0dde0f4434a802b005a3d1c32789088f03413409084ad1e7204a4092807f05b225dc880859119ca00fc3c0837507a20dbc76880d51acb23f48c4927e99cb01fc0498121095a04a46f6812500fe434424b82d912ee4654376904d229a3ce42a681e90f020dd41e8836f1da203541ce4781824212b416c8780992f010c03f80dd02f931862e888d098a30efc8d34bdf812a00625e9cc61192d2d8e00a801d01210d1e1a3827a83f3092406181f8962b0a1c8674ad19a4a375c11f91c08543416c150406f80fe01ba54ec0470805298e0158ca694b317a41534a2d9a76370491f4a0d82aa000a201c5930805212e8748a590db11ad662580d503b61ad442583a09343029c768497981ba16be12a8e5f0445128e2d784a2834301840d0490fa07a48fc81e8f4281170d0404582448d4f142423c86a691eb03ec07f8f2f24c1080632382010de1235e46085dd0dad087e1b6827a8427087c46b821291e70e1c6254165831e0592345c34f0d1637ea46cd0c724d648fa44fc8d9084922762e6915b1b41224e8b48cb8872702c41c986f0855702bc37885e90555223e8bd8a0c909740042b6857901a91b6e05387cf05aa158c3784649a15a0cb2290cad114c6339452e446f85662f521c9c52108dd09be7cb8c09086e221a12cc02b0c921b6a09dc2c91b25022e05783931f7e46ba042d09b04dd01fe425812500fe099c487407f827602140b78dd5123215342a782590386063c425807f1832022c44782d917c644544498977211a401435e904b1195224e7088bcc810b212c042807f027605bc12c81251c01212e09d816f1aca23cc0e247fda2be275209dc13b024a38223d3ca2d17a9181e2c586070ffa1e9a3b9d0a31eee2f5a388c66711e914a6294853717bd14a66bb8b808a270f4400c413b8276485a262c4c513422a9c1d78a9c898b224c5a3426f81aa43f43a941df9eca199c44e86ef11062dc209dce09010a077c1bc813b04b2064c4258c490e22070a09dc2d51c12022c042807f03be0de4447825905b2048412287a90ee6063c4bc813b17a61d1c4878b1512ee40ac82184ad0b22380a09dc245031e1dcc13c90450a26099c278874704de14a429684c50b76423482582a51196265c7ff8a8f16fe04ec5ad44c58d3e49bc333866b098a139c5b184068a27063c487889f162a423423485130cde199c8948b418d760f3a58ac69f1b7619bc33391291e9925e60ef82591c12048412282d5010a223c248874712f23954487851492f30b5444784910e8e113c70481df024209643b982450116411476b9173157a2cbc58a897916812cfe62c842b18111c460b3887083bf077c1bc8e3483bf397c120823f04b20b5468d890f03be0f3c12c8241047e0b5468d8e5f0e22022c042807f111e0b64724908d1272314493b8c3322e63b5c59f4e4986f20cd2388ce5f048208fc447825905aa1c4468d83cf03be243e8b9890e9c6b08fc12c8f6e9c4b24b47b24cb1a4ca32c268bcd170da1388e2d58ada9c43154c2604e178aea1b6270ac01b1e5d384e3758fdf1d51383e73082d313fe44925d0c69520a514a62948ba0975b145442d81c2911f0de444782d91c12022c5d6869e9c130de400c4e0187a20b92479c3d111e533267468fa297bf14e454b4bd997b22f7c2188cc896a33d9c41182a90d6e148a51dcb51147521ce8c488731d712f6621c842f17b12486122909b12412eb62c98e00911f165426a84cf06f207144478e0901ba2eb2704c2d90b2a13541bc81c50116))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c37b860b027e14b40a185bb0c5607fc40a80b70f82127c227847b1d9a29ea0a1c07f1a9e0b6a09fc0cb13b6297437b807f133209443058da51f923a642dd8d4f14e1032e12c8a83049e182c44c81df0196266427f8a7f031229ec1fb81430c46187c6a788cb0b7641e409f8fc88287093c54181df0196266427f8a7f031229ec37686ef14e2050c70c852d11da2d5461484b71859050e37b824f0c16226c44b87e10fce1fb40a18d8f0e4a202c0b4862a84b322645d881de842718643128d5f133201fc06589da840f113c73941df8a0629e2065c24f019613fc53f40cb88520b64541810d11322fcc0c48a7b07ee077c0438081024a00b46068099019632e20efc2d91506062453d8e931c9a39e42dd8a7d080a360c07b82d514e1062637b860b0dde17dc542919f11de16ec540862b1c7224aa0b4c585049e03cc6e18da70b7a046c026859f0bb600c404d80750b8a1fec2fe86f903a23c840c4872a82871f9c39280731d3220dc538862514f904fe376852d24a62d5209ec5bb089503f6033801881f303e4725913100fe005c05a817d17e62d0a07cc01704ba01fc07c80fb816a419a07cc01701f603e4134802b10e2050c69a80fd17e604fc68480ff048249b4898839b1b9204f443c84d5184904fe0158017027e090407c80ff03bd04fe00b802b027e280c12e807f0242465483a809320ce1f5c02c8c0e827f005c0b4813e83bf21c40a18526827f01fc00b887702fa0b547f98bf3198604fc936839b04ba419c07f81e112ce04840e984d5231221e46e4416984ba01fc43b817d20ce330c09f814301fe149a05ac01707a200ac0b488710256097403f80b5003607641b790a0827b01fc5a440b587a204ac16a825d016a134451682aa816b0f4409582d504ba01fc05a84d3145a462412c40b587a200ac00b8169005a21c409e812b05aa097403f84d7040e084c3eb890b03be02d48c4869308922d0a05ac77709ae153486c918901690aae8c4807f04b321dc5a1413d82560b541e8802b002e097403f814310e2132c263877719c228b45b8801b2312415424a8c25169104ae0bc813d024a0f44015825d04b204ac6f74259827a015402c91c0827b005c1e8802b02d2097409e80d3189d04f600b83d1005605a4438825d05723eb412240bd87a202f409e8259054f44c455e4259817a04f40158375002e047c03f89f104ba01b4833898301b233740ce8af2827b00ac1ba813d002e097403f82a700da419c43b82d501b2034c64b8983024a3374369819b03be112c571839b0ba2173412c8cfb1075096603f825d00da419c43b80d300561b4c09284450996260c64b82d504b2362c39142a7802e00ac438814301f203ec13480ff01fa09041ba813d029e0b641538d8b023e34d4936839b2312148417342a7827a047c725425980fe0974036906700560b5443b80d901a61b4c4c18125088a40ec26a887903361ad209ec37507a204f20e9c965089904f61b7813d043a01ba09ec25d00fe0b54015812b002e074c0be90671fe604f409f88d9231203420e9c01704ba01fc0b4820710e22b2c0e9412b80fe005c263825d24e21a0492e922702fa21c403084d301b204ac0038696826f48fc1cc82ab0bca415a05ec429017a132c26a813683a709744488c4e826f01fc16c804b239e477c91340bd8852005c03f80bd000e0dd409b896702fa2fcc3b94137817a001c1e8802b04ba05a409b80d90406242c5eb4137817a05a400383d10056005c12e8c4e817b005c851842900fe024c02c8e10802f004c02182d507a2096405e801700fe0b640258681054e04dc8cf81d2826f0b6409b42a780fe005c0098043007e0b541e88259017a119402382d90a0627ac0bb89d907662fbc09bd08d026d096605e801700fe23a20efc23f054644749368ea306260d0406a40bd83be005c01f8043008e097420280bd05b22b1c0958d2b089a03b456085bb1b05078e52c86f0817b004c0218047007e0f4405e844c802f0f4401f804305aa004c00881e31e7e005c12c8eb9017b0b5412e82d91c46103c05e918884b30b541e8825914b2462212cc25d1a56108a00bc2d503c6005c009801104b21d1c153911d0bd21bc42bc85690e0e49a2075c519092203ac378425983c600fc021825d04b2388c01f804700fe11345a142598d0200fc02181e307a20cc4207841508361a5472f914909ee11941b785d1045a0e6c0238043002605dc25b84c7092e11ac61282591675119600b80130022228a20dc047007e1134198c03f0086078c008825d066249742038d2b1f81101e26686968663010c01f914883c7010c01f914907a2010c16a801305b2077c0f1908d23820a9c8c4807f1685078e0ef83d1007e010c03f836f238221cc5a141df807e011c22240bd854e17a444e40b580fe30cc5a4400d8b3e0032057c07f24fd001e03f82d9024a0484094800720ca10fc815841b21f225dc84680930b2200fc05783d106ea0dbc16a80d51a7e3592057c00720560b6487c859110bd001e003836f08c9001e003833111a604a4057807f21a2048409280bd05f611c405a8a49010e02042be8f351596442c01681d9117a078c5df840703be30aa2bec07f14921734465807f136245d45a4419980da361c85040b588e202f417d80070662234c094807f238206640ae823f0afa197c05a90750fae) (q (ReplayFast.packedGroup 6 0x1fc1f181c3038a49bc34f8dbb0112145416d869d104a19fc08088ca80bf01fc1f182530f061a540e181c5011214542e6928700be174416d865f0ee11e0e3c187850b9a174412992871c661e3403f83e304a6020c0448eed08c619f43b882da8f1b01fc1f18089010622dc12991828f0b0de474b478386f207123b3c0890ba91d46297893e85a302ac1688a591b4112fe03f83e30fae22a2236c7b718a5105625382d1095110461bc81ec83330b148c040fb847e346a043c019010306641b7819906ea01fc0cc82d5000e1d9c22183d10056049409481210102021c07d91890e8e1d44860841521ce1a5a07dc07f024204a4092819907a2001c043841121661a5c103868101f62d32208c12503320f443c084bf01960b54003876708863cfc2088783231a317a208c19900fe1a44094812121c60b641e8878105aa001c3b384430056020404387470bc6128c696863d0f0a10542088f27233e09141cd8acb1a4e1af478f846c8f0b00ac4654783892230cc5988b1704da2afa3c0c1250252048405ac0b504251d9e0cc83750ecd1dde1e891308ecf06641b7807f033204947ab82d507a204a40908081010e001c3b387510eee42cc10380fb23122d323bbc07f010e0204090812903320f4416a8125000e3d5c3b3875109aa133c25f91890ee70f9406547678d0240449134647805623e2103c647040d1d460158ec10e0631543a8926c8333066464d44ed84fe15cc1fc43818d06490c1c7838722cd06661c0800706b2497c817923b03322854003835900fe40bc16c925f0332439491d8767066a13b20ccc07f0252001c1ac869f0cbe0484817923b01aa468c040808724be066442b4767a3aa2d321c0c00706b201fc1c08767205e2adc91d91d487030e0400382d906b240bc56e923b06ba2b923b3c00706b20cd4003835924be01fc414438186b2468c03f82d913f6279c1c083c1105d0e061ac91a300fe0b544f380870ece04a4090877307011d9e03f82d913f624a4417438193de27640e689e713d20a441d289eb20ce0e043b38ea113ea47bc63c477380fe0b644fd92a1105d0e063c6885307011dc6156884d02011c8e36a86988e07349c88c43478dd6373c1a3434386861d4a10cc36f04311b066dd926f21910aae11e824305551aee01180130536305a0adc1f302b519b61868948811f016421e808e8c9f16ac21d85d48c47001c21f91a88bfb028c3d445dd80ae401a037c06f18ad058e03f8163201d024e10d806f0f110246048807f012501e60d4843500f117166758d9c8b7b47fc61a40fb80fe0bec07d88fc8b4f121c37f459f807a32f449e87b31c7515f60dc81b31311149e69891e0897f0954043808105c911ee23d8b7e8977433425d8ef2805300ac014447ba05a26f2238c24103ae238a20dc41b1f4e0bda232c6b120f5106e5b4822a881f383c3814391a0663a0c112436b845207645314331805631fa173c4770dad0aae01f81c284b30ef40f441f583ea032a109c07f002e419a103c8fb01a905a62b585671f6105961168f671e29050e11f825707a2050c1118161824a19b20a1c055048608fc12b90a102563b5209fc3770cde2162065c0cb027e276c0b28a73242e0de403f899914ba058449c866724ea0f04375868114ea050c53b8a7f06b62a0c3c1911a82c304fc4ed807f133209440658165242e058454286f5079e05a454182d714e203cc08d87250fce15542968b551ece35a472784bf0d061d1c3a986ba82d304fc4ed9217019605941e78379003201fc31482db02d2183453e8109040e1ea41c4838d072236fc8ae4207827e276c1bc80cb02ca29cc12d81c3250e051442b416586f2096c4cb866f02ea05941b58e850f0905a60b48a85027e276c90b85f714f601fc31482db0dea0de400c899904a205847e4862b0a5a2d5440a8727106e29f422d8e510e060f3c8ff81df82ea44120b4c13f13b601fc31482db06f2006452e825b019622642dd85c10d3e48ec6dd8a790cd6209404480831ae204045d64161827e276c1bc80fc828704fc4ed825b14ba29d4539835b01960de490b82d7078229c43da86c114ed04fe52e81df150605a454286f5049e032c09f8143133217dc0398a7b02c229f408484ab1a86113c5408b550d461444119868482c3077c5418169049e03d430688370d0a13fc3908b5514fe1eec25b868109421014279414385aa04fe5388a5d027e16ec0a18999247629d413681df150605a454285f714f6140c53c80cb09fe29fc8108e9314fa049410381608287077c541824f00e648f491d8a74827f077c5418a710c1e29741278143133201cc48b8da3027d050e0ef8a8314e2183c52e850314f2032c48b84ff101a29fc6c78143204229d46bc8a7c83bf140c53c80cb23b506268f688b317cd05a6065889909fe140c53f8a790aea1a04378414386de3dea09fcd4714e1032e09f8a791132032c4ed81431506185430b84fd1a9a29fc84a88aa82871bbc0b48f65028505a6065837913b5050e0a18a850bee29ec5aa813f14f222649378e030b4e232c27e8c2914fd050e06589db00fe266409f8a790c16050c5418fc90b8229720a1c0cb13b6050c54283790c5a236a0a1c0cb13b601fc4cc861914fa03d4128813f14f2182c89c84fd080a0dfc53f413f913204fc5d88a82827f18a41098a7d0196276c03f899901ea) (ReplayFast.packedGroup 6 0x2ef2212c2d907c61e3c30c8fc100c224920cfc5cf0b9610a40cf86150c3216c48899124833f10a416b868305b20f8c2bb85cb033e3d8c212801d10fd2a16613842905b2025421a8bc49507417c49f8c011e252a0616c83e321be3f4c22f8a7fa1be13dc121920888ff11fc66a4a7d89261d1c8b94a7b8d8a2fe23d9d05f007a44ec65e87b31bd90d361a68244942b285468780230b6a426a53cc0a71e49036e06d82da94ef006400382da94eb110400c4a7387a229c62de801894c716447184a5d879629722dac2c3054509fe1a585b504fe00747424a5d8a9e190c12b83d7111a0c5475582f681f303e41eb4183823e060a516c2d907c61e3a50ec1250031213615b81fb10992856162910c940b06cc0d88018927f0154789463b832624fa0afc63b02bd280e10388fc93f3164431e82ac93df086c01586d293d70314065480f80aa014c40749e9896e29924edd03716562dfc2ff8b929383076c1df8226921b004400d890c83af05bc0eb42e584a601fc90f8083011233a417247859a2a07643c2453582de408a124c2490a6926ae33e869a9217242c7e04049810201224cccd311b59260e28991a292cb2fec1588c3c92bb0ecc37e495399360a161428c6492a30b248b548ed92b61cb40409194885b00fc7f380811bc90e2679184b722f90dc602c900686af099c4e04341885a31620dfcb4501822a920bdd21706820dc43418389037e05ec7b283ce837f096c0c98dbf06e21bb41ab928682f7096c8e8837123da373c1648e69037e05ea1c4c25b032647446df8371071237141228dcf11210d5e6fa88f08683064c12d8f70816b05041898343016a23b41ca8da111e225441a08356816b17941629001016925461898da111e21ac418981410686348c4788ddd04010b46316887e816b0c4c13382d106de0f5405a8c4b1be20b6a4a4d1191dd924fe1298ce692433ffc7c08856922f1a0479145bf808216fa487d10f171122de45b925085cb094c1724607861e1204363860691f715e441e44159e721d1c20a48f9890e47f2476cfc30582006c1a381e28c9f164c32748e38592399a46dc0471fe5236616084f107a603ec0bd42fd85fa0c2461f48d594da030456347499b161d22002c4ad0009234e16c80190ba60252463c13102ad22ce825869c9037057457742af855e30f2408c10309511e5e1ea8ed28edb0b6403f89fa8cb30abc1be89ab140a01cc55d4033835200cc40d42e9886e0a1c17446078cb21584303476b9ab2171609285c4811b020404646db87aa34ac069442b885645da32cc58b0cb2383440845e79f72486441142978d8e162c2ed9235100a1dec6cd8635052d16fe02c843d01210d16242906e81a70dd4069834501ee0f4416a825d00fe0b641b780af0b7e04843c08085233116fe8af8ad11685034e1a283750d2a034c057434581ee0f4416a82d922620d1484690011de90d1609283d105aa32ac8af82af068e1b6c63c413d868a375a07bc13d0b7e03dc05e83d105aa097416c83750ed6034c8cc85e70eda42c4705476d811603523b5cadf0bf22ada2b1caf1121d04f616a80f7051e0f4409e852d1166158c2c145bf81ee0a3c1e882d504ba0b645828acf1d421dac3f487970eda2c4409e85410a9e152c5868a6d160211442df476d85b22c141478acf1d421db43098ac70dea44c416c874700fe047c87585631ef21bc433a86e90d462c3490c8ddd1cfe393c2a1909b124212dc29f8db4916b31cc1578ca4827b0f4416a86dd111a3b6407bc0f70b5e04f2459c2d9021a44c455a8ac1158e123c750824f1c8e36922d7c3d11de904f605e8125021a04f424743e5988e00cc5ed413d988e06a45ed40f7817a0f4416a82d9021a462455a8ac1158e123c07b860d0dee093c4598abd010216bc06583e50a5a411c7e78405027922ce281848e81a70f4443c89ad07a200ac16a825d00fe0b640a0801710e205f405a80d3010922a62ba85838cce1b62237c46f177902d612e80b481a7034c101858319b9229e245906891470cfc80d431986323f6a40dc1310c6a3f5a3d8c133061e206c3d8489da4e21d3c17a4771886a06a425a4025804a1dc207dc24101f506662f28198881f0424207489b8482260a44cc0811c99225e003909086871bbc1a1408f8082023a448c05b249522361e09244859b016c1664885800e25422e3c0810b8d187e00380948203187c080487785f627e22c7c6b91ad50c1e2c7830690cf0bec50e4853910a2352369c0430da50fc62c683f08cab16ac32a418384aa060a423c02b19c11f260158b388c4f16ac31344af8056462a247c9e700fe267a203c1dd0a86258472c845b091e1bac3768a6503c212dc4238bab095e101c12984ff1485101e4b08e8f12361f2406b84072015211e11e8e8f020521161198d28905f05bc60c4829918e032c651899e838f019c0e3481385220eb47744259878e0962310c11b1b46245a20ec66b0ba21a7a20cc7c70c42129c20c841d0bbe16ac7c182da8ef315343bc480d9aea119a405cda1003116f600385bc8f9714dc85544219cc227fc2108e0e8f6b1bb46a490408e9324c43a44289851231f21a7cd9f0031066e0cd834e8f5700e47f8478da06638bc111478584a601fc1f18d151e9231ec6d9478386f2017a0ebc25300fe0f8c113822b1b6602940eb803d18ed017e02f8253250e))) (q (q (ReplayFast.packedGroup 6 0x1c0b68095007e02448d481b1238206dc6f6893d16c616f40b7826d0622220c67181e8862341f4710426d800e1fba00fc03f0122001c04a81b71bda173c2e5868f04da15e44d885e31c7a05bc00f426d8b960f8c31689f882db05b40038095110a00fc04886db00ae47448d481b1238216f42e785cb07c60c442f591730e0209b464d835b1dae2cba136c26d164105b60038b63127a0254442803f012206dc6f686db07c605b441e8461132e07a236dc5bd092106e61ba902e836719fc2e5910282e306cc0dc8244815b02b40b8461d836224fa15fcd8f0f160afa235c0811a5511a63788dbb012e1a6a20cc4691c2a11aa095c61b0c3242e2069c1cd1e0d02be03f84190e8a034c07f82d507a21da41b783750ea202bc095821311d1177e28189e68427457c34a89ac8257034c07f837500fe1da412e821302562d0a20cc6db06ea0dbc20c807f0c3e465406980ff07a200ac3b480af0f0221dc3488b430bc6483c468441980fe1b6c30f80d307a2177c89384190c3a3e3401588d08ed301fc2d782d501a61d1c07f89a1130241d436d47519e7e45e42564745824a0252375d119026e49b2373c08101a509e619f8278895312a486a84ac8adb020c0b38679102113b60158dd9014e080c1078269005a15b4161806c84f3020c0de8279058e249c32284ec8dcb49bc27346c99886325417f8c828d7701fc0e283d91c751a3648e8e9683c3078445c46898e8a1da415e408d811a024233cc0ad10b519760c9905c8cab096c2128e9721c51916041808918a918de06189ea8c4f063464480ca8c433e1400c45fd92a218ba2d8c1610031166630f80188b03166464d4211840a0844122455b898218da0adc15b0d92156a2bdc75115fe14dc587438b8de20e2c687457785f6280c18544ab935a33646238cab0b02334a1b9c3730389129e02288f888cf3bec02285932416119c2ef84ab0c4e0f8c253456781ee468a285c1db128d12de3628d1c894f2fcc0814467a416129a1fdc2510c410cf6079811b1c6e3a9217bcc8b197233642bd8c4684db13f4593400d84be0032117c2571381065e1c39033014e39042bc85b505ee08bc8d78015032e3374491426584da370c373833c83071a3c2f189f880c716dc0318d0c824f121c02280a900c616dc1328e3f01ca060c09388f51a190dae3638d2e84ab0954755802b01b20dac115438d8cce15d436b43579aea0d5c2e885cd08cd0d5e226844b07f63ea215fc1cd05221b920c6c8af057e2abc0c689df049e13fc2818aab153e0d5c40a87e9071a36921abc357057e06344ef84ff15561a0455786f70c5616ec8cf846315610d5e1ab818d13be140c54f84ff15560afc557860b0c1a2b62231c5f901950d5e53382bf155e26740c689df09fe2aac3408503153e093c37b88af00e6118c554860d106e03d43938685102a0e2431583570b76467a231c18d13be01cc15f8aaf09fe2aac3408503153e093c457917f21ea2a6425884b709362ab4545865d0c4a4514558418d86f206321c6c3890d0214b41ab86670f3231d21c4c5670ad231821abc52d12660e2425b86890d6506360c689df06ae140c0438a9e86af032c1c68a99031a277c07384ff15561a0442f85030d3a197c3378a9f151e0d5c1ae9174871b06344ef824f057e2abc27f850315562a7c781874f1dc245fc93a840509622ab45548ab112661a8c3068f5b227249643f0418d857e2abc03f899d04a21bdc457838d09822aac2318aa901ea18340bd80191532019c0448083031a19e441b86850e4214b43dd870d0fe63914350850b089e354c5564463871a0afc03f88af05b6096c084862502f6006404480831dda118c3758dad0d76223a231c69d08c6164421f863d20850e3690b825b14ce01fc4ce8251057e2abc37b8a9f237e2f945458aa91e720e34340811c857f0afc554857713be1bec54f863709fa2aaa2bbc2bf15521bec2818a9e857f16c407e82d9133a094441b87211b1e299c2bb8a99057e05ec4ef42bf8b620b644ce8251106e1c846c78a670aee2a6407a82d71516184c15f826b210613fc555457785b215dc4ce45b185b226741bc836f13be2a6453380730b620b644ce82510c3618645458aa923ae3a1c41b45b185b22674533837913be01cc1b78a9904a213fc2818aab153e4734554883705b226743908d8f0aef475c4a144c184b606541bc88391f8a497a252c1b900310f6611c83d8812700fc0498125201232f42fe438d8f8e108405980b110460e34252442584b64a1a08ec07f07c606546c28db70386016449e811c833f288450085fb1449042e5908b770bf22dd2047c0950b3e4852030c4d70c8a130202dc05b0215017621482d900ba023c04a8060811f0174542842905b2023c0cf91cf1cc21f0c025419f80ba2a1416c84290b2a0f8c7ca863d0c8218648a94061978630c42188bc680bb10a416c809500ba2f142188c2e80bb2a142e785cb08520b641f1819f084a018402e8f770d021bc42bb8f170b62178c2f48a7f1db6132434d83d11ac916c62e7842505b20f8c34085770b9622ac4fc86450d360b6404a83d105ae29fc7cc91890b6101762e784251a4a0b6404a85cb07c6004402e884f0806195418883d1241235b4411841fa3122d0a030c5cf084a0b642e583e31f82107c00880610d02437c201868d0986178c24945b180ee) (ReplayFast.packedGroup 6 0x41c48e789990342112c8af804a80c3086c0bc921b04ce02a443c806084cf02d4571406182de086c90d820f040601842658043043a05e475580a9234a099c3498f9105730fdc4ed42678b26058401584670dfe327c48580d70ea616a40d9cf0910f225c2030c21b2436083c1018245015205bc0b0821d02f2135c1168061014e349c277844517ae099a030c21b2436083c1018245015205bc0b0821d02f200ac0218ca70da60ae4698844517ae02bc0d98693073e1f3c4138c5100c10e7e26b822d04cf21e477a8b208367083c101816f02c22f5c2228179043a135c116821b1d56010c85990710d2e01841cf8e6510463ef460b8879137502a6107820302de058410d821d1d5600ac02184d5099a06cc122921b0cce197c33586950d221edc22680a9194e1b4c698869507ce1f3c273826687cf1a5401584a92146113434888c507ce16e43768d4f0f6a12348af858687cf00ac46586530a5502a6015801b0152029c6938a65173e231427983e71b56108a0d9c20f040605bc0b084d5043600ac05186d317ae1114021821d1d5621c445d810300b6133490d87b70a5606cc16d45879a922752295c6910d2a19ac01588cb04ce178c29588c5091a1ff22b7c07f07c624322b0cf0d1cdd11861ee85871ff90c162308354852f0c1414b43f5842a058c35b8018871334642b083f481a70ea406942e9876e21020cec56f071101960ce8064806b00d4174413d847e04f2316c67f1165076611f81d88727178c1c945b5824a367a25fc013097d007e2e9801e815702ac2da40fb847203ea0ccc62d03311d86021889a8e8302bc848412b85b204aa37dcf4103b6192c1cd46db97ce21da1c0c36f070104de11c8136860f00ec183439187221e32238cdf9143d07660ec8470828706d40a1418990620622345c1930d151b3e20e8d708d6f04946fb438b824a167a133c26721cd0d2e3a9834b071519ce180830d187d0bfe6268c9305fe36f2322c0af012918f61fc832a812f0f44602809718290e8e03f83e30c8a02246ad83a28c43323c4de458f8c4e18dc06389a88ac7233474d823312221f8a2acc0c11c8a111e71b8d90879b19cc67143c587a232aa03ac9fb134a01d457b4383a366479c569435781020d5a0fbcded011901760fb8a4f00ba29342fc8a0885bf1a0447741f785be0f543b281f685bf0e0c16f885f14910e0e33981f685bf21f416f854f0aea358c1e681f685bf199c43e8575031a01745268e1724a60e942968a09105a263c118c0810a2507de0fb82312262282215fc3b3105908c611881f721020afc16f86cf1a590b7e15f823103ee2884504883f19c628d441383a718e20a4450b82d51f4e3f2c68788fc857f07dc36f823103ee2884504887d1d52223436e82bf146a209c3568015074e343c6388c8305220b7c50b8a2b1b52199215fc1f721020f541188a2114123aa44468fa1146a209c52588ff074e31c42d08ca90522142450b8cad05aa1334073929119d10ad66718ec30db108c60fb8e1b0462133c874423183ee282489886ed03ee2884504823107660e9c0c68a35102e3d02118c1f7210243a465289f30ed61a548b28cf105923cfc2238a3c83ef28241e083cb07a628d40c681f7016e03044c782d5142e0a4463c8205854648fc009801b011a45220fbc3cb031a0f041e881f705aa039c51089f3180a0d6c93a8a2a83ef28d40e683a51442282450b8291056a1d8c3b087411b1e1e2c15f9155249e08c452381f723de0bfc637405d85b2263c02e8205074a0f041e58a35031a282406082d7142e03cc14882bf0ec20ad2102c20514120b5c50b805d05b2263c1c183c5146a0a4463882571ef20a942b18e130fd50e0e0c680e710a10816504805d0c4228841d383b3146a0f140c6405d8c422884527805d14120ed4655405d80ba0b641e88bde80bb01745278a0905b2263c1028a4701ea23340c683bf146a188451085d313e648ec5158f8106b60b7c1e88c80840b017443e86190c7a48442ac405d87a6293c31082d9131e2824102818d01ce030402e8f2d147a1bec5234205877e28d41d28a4f040a14b42a18a4b03aa0e0c71384b10b1e3d421c1c6a50fba1e4c35b8382840b1b6c0bb820505b21d4676985128db713842c7c3d10b1d106e7ea841a8d6f188451082dd05be28ac1b782d71c0d0f167d78a5d078918863108a490d0f0dd442446218ba6297c523837505b2263c07a91c71412063416b80c1119a285c9448a4f051e0a444528a348b9f1a4c00c458f94e240bc2c7452b8ae2178c295458f94e2173c00c8081087a010434e869f24de48ec267867d0cfe3ef42ca84d507c60ab46e882db12a6009479c8ad5157e039449088570b1e44c22e7ca710d3e1654310455b814e447a25fc023014e305a0b1c0d714d2094c1018163097d13b601e8a79202e203c27644619bce1a1c7ea416d8bca17a46d040978602300a00fc0072122001c04a801f07b23a5c49e8b630b7a173c2e583e302f638cc64f816d0ea6025c1698d5d0ab63e34256846103061c4c4fc84910d6e4064296917310ae3662230c3e310b22b344d588a0812f001c04a817b0b9e327c5b1816d0ea6007c2de85cb07c6025c566885f0bd6429c619831190ae09b65b784fd16f505b600383e311f6001c04a817b003e2d8c3378648803f001c04a81b703623dc4442801f1356)) (q (ReplayFast.packedGroup 6 0x34a44838add15d61b843c88219040908c6068854f0a96039c53689a51602030c46e92171152034404a8075178908160698ae481bb039c61c40d1840a468c10280d11622037453680bb077201fc05e8c4306ea48b2102c76d0a0608c457b40dd81a2081406e82a0840b0344150807f04aa0efc16a825d040a02ec06883c71622237442a854d02ce24045868531182109568d180af010202f40688979054103461488a6d0a920f2c950854f01a202bc12a856701ba104c41d429192522b7405d876d0766055414891a3017a310a148c76d12522b740aa807f05aa0f44148816700310a4605d83c115d62b3c14883d112522b743b68c4106ba2b941c08c3c84eb350c2988b0c8023004400d827511590bfe3a2838b242d04ae178812b18950bbe2e28f2485bf17a44b540238032022419c8019010602240bd83e31c66008c701831e804b26a48168b248047173400c817b07c6008c62291170cc1008e2e982df0ba2173400c817b1c660f8c17780230202009489486650c7e096c90b83a3079d0bbe2e982df0b9a00640bd8e33010602241f1802d05fe242433282ef079e485a17fc2ff0ca50ce600c817b01060bcc1f1926f063f305c169802305ff08f45d642f39c661b0216fc16f0f050a7e15b81fb12920b4a109c68b1ed9059e01f808d16ca259a0a1c65b05e504561088966817704545a780bb09fe284205dc25b02ce01fc39e817b06f23a5c0e281c3028602ec04482db222e0a7c28a417d921e410a0b3c31f04b605d4595816f0196059c0a7807f1366094408a8b4f0e7a050c0be821316ae14ec1bc82ff166a44bc90b846d01762cf435c801907460b6a109c16f01960de412d807f13660f5c1e08b3d039a34a45a5892d127105f60ba8b2b02ce1bd40bd837908da2d5c3338266828704545a784fd1689045608a8a11023b096c340837f09820de408e4115822a140c5a24115822a05f456391d316560ce4109843f1e0647040a18c9a842705f4563811523a62cac2e6801906de0f444c6869523a621e4121821282fb1a045f9925f0d2e19bc32f8b2b07a205f42268443010201641b78ae905ea46620bec65f0cde132426a889d2331045634380cb022a2d5c0d18b2b076e05545f982df06762b1c1e88c4302fa256c00b86e313650cee620895b0031045608a8b2b0cd20dd442f4115822a1a0439e8503233e2d1400385750a26160a08ac2df019604541d283a9167a1ac42c142df86c22b1a08ac9b3022a0b7c5a941158a661a047b283d11a3a04542a58b4a85ff13fc17f4115a42e2b1c508807302290ce61ad8361166a0bfe0bd8a1085d7189c2c7862084e3303463c8cd519b20a542d1871884cf41cc64d42359b7a19cc17f41f991621a720d9c52d036607e4101c3cb0cce1b7a0fcc53703f206cc239852d0af642ec0ee894704ae2b7c101816f0ede08bc20d83d110ad08761e8821b84ae077422a805b044d083e1ae923b15cd080e0fc852d036611cc2bd81dd04ae080c0b082570032016c28982268407095c0ee8455044a05dc3a841f9836611cc296857b0a6e080c47081f8840701fc4fe850315f107e60ee808106ae03dc4c141b393ae14b453586af24a5062e6e98d9d0082015c01641358a7e39aa08cc54b071902ee1bc86ce80fb01f42a08119133e01f40658ac9026a2adc1db80bb03131bd44228f2a826b032c5648e9b0fce1c943f18d890fca1dfc37a8119133e01f4461853f157e20a4795853d145208cc11a80f101e603bc0048abb00ce441c1de82eb2432053c55c82dd06e6279c0d3815106760ce433b8270823301f416c8ac70a822b242fb80bb8a7e2afa03ec0cb049614b456281cf00fa02ec4cf848f05b22b1c37b854b157e24ac3f18d89023204d41ba8ab6826b3c6c0aa83a5220e02dc068411984ba0f5c8b783a51e362ada068d1a304ba02bc23580f68177043403e80cb158a073c125852d0a962afc41480e701761b8437b8ac70cce03446bf87d90fba1c943a181171ed207e41d281a9023103460e78451158218640c48ab901a2333c75883a5030a046690b89e681a303cc06840bb8a962b140e7824b117e230c296881f0aaa1f843f387d50e4a046408b8d9101e203cc077800915822ad464887c71826113c60d850d1cee176c650829280fb2b140658ac90aa61bd435188e501962b2422780bb0dea092c29685550fce1c9403e81191e5a03cc56087c7156901f622780b71ce601f438040d185ae2ad205dc07d158603444cf407d849614b403e899f091e21a416c8ac707ee020422688990b762b043068fc680fb1a8c37a807d01e603d455a8ac10f8e113c472407d83663a6c21481cf049622fc46187e10fce1fb43ea872522863974258844f0e9e2ae4924870d13ce04d40c58ee31582114c7968837017601f20d9c6f5049615543f087d5228612c455e91f50bbd0346271807f01a102a633385510151040e03f857c815341c436b4061896e348202dc21b041e087475581790056080c0b7804302c202a403080a31176040c43886d300b606cc225915f250221e40ae804a8367086c0bc80a9036621e4121d21b04cd06ce10d802b0086083c10e8eab00c221c408180a30da605e412180a9040605bc0b0921b2382099c1cf84cb234a06cc1fb90610e910e7e5eb844512e101861078203048a02a40b7816104360874755921b00c2) (ReplayFast.packedGroup 6 0x280493f84ff08762c9c261922685ff44c4239907f05fe26b413984851ce649fa17fc02b008e132c7e984f71666330a155c5eb0ca5066611581770661060e77a90012261021e00d80130119004634a80110556234a008c0110d2a29da008c2ab0d2a166404386950d1e00440cc8183002a00620ccc2ab0d2a2acc00c418387ee173424882b703f61a3c34a85910306178c16483ee810f06642c8835321f20aac79c80150b7a1a5417f80871ba6367434783d30d6e146424b84910e26178c83b82cb0a362b2a0ccc2ff0b9a16441a990f91e72066434a82b703f60f5c11e91170d9d06663478695033211a217fc2ab0d2a1662155c2ab06760bfc1a942ab8d2a1644155833b0b560d540e2868f00fe0f8c465865f099a178c8fa885324410d562d58623003e1d9a155c69500320cec03f86950b2216f464f893d0556007c389851900290aae03f91b1055612b21a9c69500310cee34a85cd0ba61a3c03f82db00460b1423443398056011445b42af855e310a18fc60d1afa398a18dd13104e50c465ed8cc51f36311a17bc4731a6e30ca17ac3690c790bb62c083528547378434d42a182de1e12148c2310c21083637a8537041909de3578fd084c7098c645410380b6040c03742758e062962139c22b0ee509b602c889e84230edc37e42038a9e080a0f2cbf10872347a08acf8d1b62377a072c3150c99038e092803d1e02426206dc12514f1005600a803d000e41843b580e512820b6c0118d9c802b3e1c831801501b6038c046805500ae045434a82e2827f0f541034115802a038c046805300aa001c6e980db0c4616ec34a866f0cbe09d417a8857022a34e2071c0db0b220054311800707c6019c2dd86950cde197c13a80e303ca04fc58089a305222bea0f2c65f0cce19bc34786950b22001c1f18f871b7e064c1aa90cb0b5a015c73682c72192232c31d86b90d66154c899413f827e066e1ad8c9a827f0a844e440e38d1a410a06dc13f03ca05d413681e5027e005431180070b760234216805500a6038c18b82110336023402a8d9d1ba6019c1e983bd1da6036c0f4827300ba45b44e78d8d0541038e00a808d00a601540038095085207942168d9d00ba09b409f82fb0c460f8c7c380670b764704171827722da273c0bc818d05420d7c6808d051a0e33f436382a301c63072151c0390182202421542a197360a445cc426d86ea04fa0f2c13f06ea001c00a81e5027e188c7c3832d06520f4c84d826d084a3c0c17690dd1da509b619683bd0652380c74241e5848208f474b8ed2827f0054311800700ce16ec09f81e504da3ce41e883d5054626b45bf89bd16b6183c15042a383762ba44b38ed5181e331a136cf87000e2de413681bb15d2259c6f5879707a2076c26b883310f109b65bc826787a226b20f2c13f002a3e1c00385bb03ca374c3cb83d104ce256c6f591a503ba076c26b883310f224c423d426789c226b4296847a83cb04fc00a86231f0e001c2dd81bb09c21374296847b215e26b460f83d1103504fe00a8623000e0f8c7c380670b7609d41338fff18da42dc0a783a502ce04fc13680910cf206342b681e504960a8c4e98bb9176e4544715883685471bdc4ba8bb5052227420f2c2690eb6354c26381e484eb0f8c0338b7f137a09d41488b791e721a342568b5b0c160a8607983fa852303d430683fa84eb01740468055238213fc5bd426d802a04fc02f8090827f020c02b8055003a005431189770c3e0dfc17182f504ce09b200ac2910542022413a803f1f0e3a5c1ec82a3027e302c00a8b6f09fa2dec3408cf3032a4504270401585220a84044813f10b2380c01f8977002a47b4324413f85220a840448a63027e001c1f18291054202248468591220243e427d895723a225dc01f801505ea0c42151c291054200fc044827512ee00547c3866718161a6c34183c305ea0bdc56a42a180ba00fc64d81ab188d0a4634a803f007a0f4489889ad06ea2c8a13ac897193509560378c4282571b4468b8cee823304640954205814e0a8c88e8df10c5d04ae77a919924fd04660958f1681a3378c56483ab1575017e0b7805e80eb046415080d1046601d2068c25500eb01d458280d1134a046458880bb046229b412b820515ee140c27e89fb16120de441742058a9a046458880d1134a094446e83f71cea123405b844f1b221c8439287bb0fce12747ad8405161a217479890bb121101d606889a502322c4405d823114da153446e807507ee39d4246813508ba2c34298820480eb153408c8b1101a226941288af700ea046c39287e71eb62c3427e8b0908b627a203ac0d111ba019c432807484ab046406889a5162203b407980f5159e2c14312827501a2269407a8b0501e62b3c31280ed04aa350c586425582322c4437a80d1134a09442aa87e10faa03d458280f3159e1c1472d42318a76158a102c2570d9e016c117839107a2168208cc0d111ba08c408c897f15ba199c1028be915d602ec1d3825506360f2c03a809517a90956333820517d22bac536823112fe2b7412a853311822c3212ac0d1134a235453680bb074e09448528d811b121e443f182190aaa2b9437080d2846308141188b01036603441028647242e025403a8bf4846303444d28b01017603140d983cb01b9081633380d1134a14b42a5854f0a822c045368b0d039e08c41d283c90782)))) (q (q (q (ReplayFast.packedGroup 6 0x311c1f282b702860514606829501361d74397814719a601ac019812d0262322c45184c304e100ce39780330e1101ae8af8bdb07ba33146ca84c3191607c40d488c6806701ac0198156828f1cbc5ed83e102661c240358000828b31e466b8585028a122c2438cd5199a1f6c3bd880505320f443ab4145a2be311c1f283d11956047c2ca84cf023233542648d951a4a07cc6698c8b065e057a08fccab17b6311c0d48cd9023e056c0134143858216ba093c1270896169a06cc3d5072a0b0c1b4808a804b32e40128143008203642de83d112a5050e2898024827b35cc0088cd88067130c0f8402789863352012ccb9004e00cc09e802522bd04f6082834707aa041c09e86ea826f205c0f1410594e235ca019c027020a00cc0088d728067458c79f8cab17b63364363858b065a26b408f881b0065047e62387b119a504160138cb9004a0412019cc470066322a082d15f020e041208cc44b0dfd041e19f83d5029104161bc915f1e7e3bd42258105211e23dc7b54105a2be466479f844b068e02bc1ea813d09f20dd41b790e5070626ec070c5c117ed009e0138cb90b7a0104070810506f2191404082db176218ba082c9530426015c04640e1808216f4070836f06ea0de4046801d068644a434b40e18b7a03844a940f989920caa075c7cf0c5d038602080d99eda015c212808c816b0f4400b40b3863a040a051c09b1dba0a52024d031242e16d2016ce451e1e3862015c2ed06a100a601f809100ae06dc03f893d16c605bc1f1802b078200a42a086af05b61b5c266866316a2305a015c1b703760f5a014cb631c7624f40f44017a42e00a42cc80292346174c16d8017104217442e9802907ae08f481891a30022009490b802b00322b341a78015214e445a00bc011005a005c10c8f88802f004400b802509b900b601480110ba617442e683d70472468c00b80250056387c1d084dd053a436a014c017002200941b7837515c2021412e82d5004a028c008837506de005c90b80b309ba001c22285d30d2600ac01485e3094644f2014c007088a00a42e885cd0ba61a4c01580b5042e01244bc85c7091a141401680eb023e3d1a05ad24108d603fc38381071e8e03640d08cdd224212f2042c0a30d260dd41b780170022009401584dd045a02cc042816d054a0b1489e4085816a009400b80110146174c26e836f242e00ac1ea82db0a4e27fc04280e101f2091416581051742374c0e940f980561374070814722161112070c4b92382290448440858146174c16d80b506de0f5429389ff06ea005c008802510ce485c8328ef5010902d60128011002e0dbc1ba80a30ba6219c014921709c2137411680b30296145c05a89db0a9a07a404380a52312012c81f8bd4816b05b471740b381461a4c01584af0f92387c11f8137058a3682051c36f002e0044012886706ea485c30f80af07062f6a025c28b156d011602d90f0802f004400b8375064e474c90b804b11a60112025c3d7047205048d18dd90432216470183a11d090116008801706ea0c9c0a083d70472009402285790096005410c82f90d723a7c2f2880a809715e424890a70bc63a7c3418142808b004400b83752262468c90b802b008a15ac5664045921201dc04a8bda802f011490b9031002e1cb400c4045802e012c022836f06b2005c0a78025242e16ec08180a3226226a455b8b1d140209340c28073035e1ccc39b87351b1e1df439287550fca099441b828d16262c9413582d713fe1f1c595816d0166179c22d8e1d2072253c70c40a38e5a44c4042c9a9156e28040398bda802f005c8d1404b90f2485c022903107ae259c11d804b1e0a23c447182e280970f5c11c92172062330c10c814120d61d4c32587cf074101160a08025242e0dbc1218d4110963c141168967198643c42bc84d723c21a4c0a082d1016a0b6c4ff881d1ff6154a00bc0250056001c057825d002e1734222810301f2313c56d84c724e100965388375008a009412e810309a203e2012c08514e2012c34a80290876174c02285bd06ea485c2dd810305b63ce48988879004a26a455b8b2d140201cc53d4085808a011c5388375242e090c7f9404b94e20dd402284cb008e1a4c1b79217153a012c2e582d715020f546d7810304ea107a025ca71008a164c1ba84cb242e193c4ab922702060664025404594e202141ba836f242e00ac02282d707aa05146f88205023101165388085015e028c2de859312ae44042ea83d5028a0b6c25f804501c207641134085814629c42de836f0d2a174c21d831b05fe0b546e38085252234442d2408586360bfc12e811f05aa1b7c1ba836f1c7e449c04288fd05710bfe4b98257252244846a840a394e216f41b7869505fe174c21d802901460b5412e8dc7067634ac0cc80f68677097416a837506de485c2458045023e130c9138df30d6a085e47e89da81470bfc21d85d314e20dbc90b833b091601146a890610986085c05182db09ea349a19dca710d2a0bfc21d85d30a5a0dd42dd82db1e7226b4012d131004a02ea17fc59312de051653880af0b7a1a4c1ba836f0d2a164c90b83d5193e051403b8383231215dc0b68e0a828b11bc93f88fd168608b40a284f684e72f545e4830f17c1066600885bd0b26485c8b1913107aa0dd434982ff04e6359c26885d3005210ec0cc89db11b621e2139c9ad04e6) (ReplayFast.packedGroup 6 0x33c05b85850c5231948af825f009a01ec0178fed0f46170c01a8185056e33d440088930e8e04bc384809f18f1002e5ed814f0ee2002c03c8cd322be26b4072c0e52331047e453848b099e1dac4d6811e824f053c06785850c5233540a48651029632e401d83f30f4a1e7438d8759029a326c0ac815b027a1c54093415b8c5216ec2c280cf029632e401d83f30f3a1d640a68c9b0bfa05662dd8158829b16ec0a6814b197211fc84782d902b62f6c2e2876b05de12346a48f5882b716ec314803518ca055e31785bb211e0b6430b861b21d6041c1e8821f18f2322c1ce8659195505360678cd5029632e401d858507e61e7c3f8879d0eb211fc0a48629029a15a40ab861b21d631e47d2818307a216ec2c28629193600644a8815998ca0a143d141578b7618ba0a6c6410b7628b4317414b99aa052426485bb19aa0b642538ccd08f217641f58001019e16143148cd302961fec7d187a3198a37f4632414b8a121c2c7c5845918f202640754149819e161416c862919b2052c65c84a7029233320a5ccd9029e00ec68c83890bb60bec4d690af032e31e20a4c6c50bb211e468c86010002201c3ac8556819f033c21c8bda819f3c642148370807300e47b980bf87d60b6405f4039807232e205fc89309d211fa028c5bb1ee900e61ac85bb1f7a135434c401fa2e62364898401d803e335c7ba82d70c5e182c16c8379012a10a452f877700ce18a46068585019e00744cf8051007202fc0a4401d812a007463540cf8b0a3dd416b862f0c2a182c16c83791b3a03ac04a842914be0f541e8877700ce18a46068b1b00a200046558c4707d607bc06583f30f7a088c3d2912305ee1c7c0674051956a230c4cf89e7158226bc12688cf067a1c846c787bb1b860af425087a3030e178402887fb03a21c320a4c585000232e40538061087a157c6648cc4828f007c05a8018812300fc048808d010249bc36081b70362008c161829e828b0fac000414382de059a0a0c5471fd607740a08257044904de0ee89171dee08ec74741278622326a023c9c51bd202ea020c6c905fa31041818c80804b00140db84a4800b0de40938dbf00fe0f8c00280250ade071474b804108823bb434f859507c607e416d82f302010016002804700820712002c1372322050460c83d9038a3a5c48d8004826f1a7c26a86ba80ab01540484127824e04dc0a0c3eb014d04de1bc812709aa29d434f412786f2049c32181c30cde1972093c1270386071474b869f1c0606548158004824f4a1c093837709b5049e1bc8d4b09a216f40e24119808207da082cc0d0906335207cc66705cd03a629f8e4e80072bf400140a98d7a08041c7832a80c303a40358cb909aa02a403040e989a232e2053c06b1972000405340c9824a13b2053c4d5008e032420184cb09a21c4405340c989aa41c436c84d10996029e65580a701531b2c1b540a795f2140c27e89fd23ea2c2a045c5b7112101c649983f7154501ae65c806989aa0f44539869e804f2df45134001800232e401280b5003b00941ba8027004a011c0dd808d09aa0074322808107a232ac6f5872d07ee335436f821b126221d41a18696804f00941e2802522be009c0a08313067e3eac2b9827b05921d4a013c02522be0e9403484d5004d01a677a913104fa040a013cbdb19ae33641d2887922be16146458ecf0d8e009c034891f18f101a623982c120de0d1c666847d181a00ce0538136804f1b1c6458263074a0a5c63c82c124062f64662804f0b3a11842eb85d900e233347cc834520da0dec66a849916320eec205402594e2135434f4001804a0adc0fd8cb9006601a401382c1058e31e403583d1188e16fc66285bd19ae16740208057011a068c0488429000101ae02b85bf008202340488429034616f466b8cc50b3a311c655806b0003022c66984e5186e1f343e986c30e620004206408b89921a7a035c0570b7e010404680e900fe16f466b8cc50b3a0f7403581bd124e322c45e85850bb604c41be874b1ff218c465b8cd2804f32e4012803300d216f466b85bf198a254c63283d1004e322c4b48cd3011616f41bc89528117022c2df8f390dce16f416b80f91402067c77a91310a0e02a453c408b8b7a068c32282d701f2132483886d90571009e2de8041004e068c04683d500a60dd46a78206804f16fc03485bd198a311c0138cd70b7e3314217836f045a1f446694027995616f466b842f062a3364199815b004e334a034c5bd00d2254c1e8806905f6311c02085bd0b7e26b48cc85950c862134045808d07aa014c103408b8c86213466b8cc5085e319417d81a3037a032443791290116305a064ccab056e04b40a6909b19a60b0c4aa8c791dea1ebc2ed87310ebe1dd414983a902b101a66238041056e07ec02b808d00fe01a46559199061201ac64d4069856e07ec0208057011a024406482fb07a201a2064cfff04f242ba04dc5c520a102161e8919880d7062c13c847480d3195442b4033997204140128cb907a200cc16a808480672f6c1f282b722be0b0463c803300d201ac669814305f6026c6ca8169023211cc245848719aa05ac666409ba15e16542678cd5024e1a9c666406998f209846238c0d22e60a5404d875d0e3a01ac66983e102661c24034804f019233140f88d95099e42ba035c2fb0c9a13248574033a2be0b0463c826117b6)) (q (ReplayFast.packedGroup 6 0x2732064c01d137d030e00e89c4817f00744cd40bd803a269a059c01d130902be00e89c2813f00744c8409d803a0f8a04ac5430435023e81985e5104d020634d80110d3901b60368044800f001c04a407f800e0f8c33e9277208501ee1178f7880f316d400c406b86062f42030c48d0a3e125a028c54d1cae167c432401f80c201440358aa52336007c5a2807906ea2dd41d98cae80f3007c0288079234201ac00f91a3139606fc90a8a43168a01848cd8aa500a22dd41d9815504aa308203ccb4500d62a945d983b9003e01848cd8051195d007e035801f139606fc05d807f16ea007c4e58061175e01ac55283a520521cfc3928d91174e1ce43ea878b00f6466c0288079176622345ce86a91dd2204c0698d6f1cee0a3c5af8b9505ba113c1b687ad081d01e60308baf00d62a941d290290e721f5403d825b00f2014472e844f000a123203fc07b04b6007c4e583a500c22ebc0358aa500a20f245d986f504921944002919c80f7290c03d8687210d01ee03d801f0f6601840358aa51486466c0288b750f1205545e583d1035a310203dc01f13960184035919b00a206fc61c4079803a2e8c030806b23362a9402889cb01860372035c05100f601ac5ce8427045e016c818406b80f601e45d1805100c201ac115807f11fe033433886de80ff01e45e080ba80f701e403f406b80f201ec035807f87962f3203dc17916ea0e9c05d406b82f22dd40308baf00f22e8c297806a80f301e41018bb280f3258403d8b4504ae01e40b78843126901ee003885480f301e48e98b7480f3095c02882fb00f22e741df8427045e07b4755804480f3290c0308baf0a620ed44e5805100d60f4404a807500e60d845f6406b86f60bec12b80511d56486c67c8b9480a301440308baf00d62ecc35186f50a5a272c1288079174601fc9238511174e113c3e38b5f01e601ea03fc251046601ee10680c5017501e62a68aa5139601ac03c8bb280d701ac4e5807f148601ec36a84ff175602bc42f407b80d6272c05791a280d7153c552854b1746043406180e71819018603089051766027403d8081011e2e9c79683d100d62a9204ec9051799023e4828bb300c2043403c8aa500d60204606859f003102060308905176601e455280b7028101ee29f8905176601844af8963080e39445528291173901e611880ba80d7150c10d903080c3272c028c007015e006200ec01d015e014400083eb000e113405a801c80a300740038bdb00fe097416a83d101ee02f407f8d2b1342311c77a81a913cd007e1e8801d8032001e04080af003a020493b80070d390076028812520c6001c34f800700a2384403f8cb90b1a0fb43d2871f024a3034033801d00c20204086866f09a6007c6238a07141a2c8200fc125000e007c4a94061800e1a7c00380511c22020409282d90cce125c5e6405180fe04a40908081230a049400383eb200616fc08c823f1a964704028866b0cbe1b947c282ad09260aac0008a7d0e010146003869e803b00745ed8081015e326c55e805100fe237c49483e8803b00745ed808106d2014455e916f07d1007600e851300c10076030807f01020494057816715a6465455e801d10ae25f48b9406197b6020409282a680a30b6405d80510b5e014416c807500c20494035803322bd01ae05a805080c3014416c87770175014616c807501762874898917311b2254c0039162809f00fc092800b180e02340b781b1036e2622019c2c1068e00ca026c5d31ee9010e1c38a148077221c2178c58807330242198886806b405400c402f816e0b82001c0030ba602d40a3802f0031000e0018cd68017002c541403187c6354c7328fd8805f0b64047401d84ce3ffa005c16f0c3a048c7924003801600745ed8439000600d40358c47000232e40058c0d003a2f6c01882d70b0a18a401781052256010c26187fb19a60f84099874718f248cc027804d007500be001803500d6311c000800b181a00745ed803105ae161431480430ff6200c3ff870b0fe22a8463c88d90e8e3194666825f009a01ec0178fed0b860f7c04e85d908ae003c088810f030a184c0978688806b000c005801d17b630343148481086e00d44308c6511b231e2001c00b181a16ec00e8bdb006216143149131195600e462381ef00a21204303843724c600d40018cd907e21e94632855d0b1235cc03984b516b203946694051801600745ed8439000232e465582d70b0a18a402187ff0fe201443ab86c7099e3362028ccab0016303401c8c4703de44c400e8bdb00621614314855f020a130c26784aa8073002c01c906309a2041201cc00b22620b5c2c286290072000405380610852157c403875900873e8c3d1803b998a3cfc63240399956002c8988c0d003a2f6c2c28629086e1f7c3cf87f11512157c66c84d30ead002e2dd8629019e002c623803b1936010c0648c790bb6014477a803880a3010c067800b188e024c03582fb06460c5c05f8cd91d9e409a021c5bb019e002c62380190077010c84782d900b6040c0598dd901ce3f64689832119560e845748f931d261312005c0cf0b760b64314814f024e014408f8cb90076002c2398489199a17641f8809f17b6055c03c409f8b8a08840758ef480170b642dd814f024e014408f8cb90b0a1dac073906903d6002a03cc5bb17b60b640a7812700a2047c65c803b07b6) (ReplayFast.packedGroup 6 0x70c0e341d3804a13f40cc811d1719070e06f81d880bf17e407c83d1074a2a5c1e08a8d03862a4c15d8a8700be18940f7801880bf06340e183a50bf22a5c1e08a8d15260aec5438a6100be1aa40ea86f701f2071e3e38001089e117c22e83eb0a2214b470e41c38bf22a5c02f86af01f2116c4608545243a148a0cec10903ba3124447418d87a209440c640f987a203e40c6c0c3017e4a842fc811081f303e40ce82630bf606340c881b98cce23020cec3d1254206740dc819d07a24a840e180b704e203d437b81dd07a24a841e985471cae08940e3844f063e16ec2fc925f004d071e29284cb0929070e0ce83d1254236440ff91090e4216ec3dd8e45089e36ec85e419d83ba0f4495083d3047a17fc10f8e8f03b20f44950823d0bfe087c2a381dd1cae09342818e75003d03e612883d1074a067407c92a102fe098412e8217047a1a940ea80f50dea3d6c29887e105c20ac4799417f82fe06e62fc8b8682ff06e40bf85f9172106e637b82510fd21c9c3e085551b2220dc81a8e450a5a24c405b8431089e3b345b9417f81ea183437b82510f2220542fc862b126e24ec5b685f50be207543548e7d1ade1fd415886390b3603cc758856509d60cdc33d40f9833a0f4c1e883cf04c62a445498a8d0dee18340ea86a914c205fc40a87f50c5619d42dd872301f105fe07a82510e4e08dc75e883702fe071c4ee419d877e0f0413181918bf22a5a0bac3af1eb9058e20e81d3031615e40be4133a39a067409941498c06109480a413b845e208a092c3cb1d52386c2a4825711fe0e4c11440d9800201d2067c54d09b103364f285f9048501b606985f9023d015601285f9003d0096012813b004a001c00c8055004a291457c801f019e0dbc5cb849b16c2001c4a5868716ee1a041ea83d1016a0b0c16280d917aa2d1c035887300da2f2202ac025000e0f445e78b46804b033c00f817b024a019c01289150d0a2d8407a8ba900aa10444474055819e0494033801f004a355455380c1168d0096092817b0a5a0de40668aa30f962e9402a814916ee059424b802510ad05260dc85bd03bd015612d812506f200f402a800b038503361bc852d024a094c756891902c600140c78191029203345d2412586f209d40f4852d02f63a440e28aa302ea2ddc0b28125168234e213ac1e90a5a14d43e58ba506f20714012849683d30de40678251003e36943f387250fc6362474881c5154e053c4158b4683c31a0406f80d703d1000e00181e083f3000c0fc401f8006007a012c0030049011e0018046800b000c0024029800600a200ac003002901d600180748177000c05d410b8006042a138c00313b509ae001897684cf000c84641578006055a132c003059d047e001811e84c7000c54a426180062daa12fc003147109760018b8484ab000c52840c38006030a126c003144909260018b8a848f000c52a4245800628ba121c00313c508f60018b928477000c54d42278006295a111c00311110886001888a843f000c5bf421b8006296a10bc003171d084e5bb83f7170108361e88198840f3abc17a409d813a0b4a102ca27022201cc56f4185830a34c41a68280830f037c0ec8048830342d40c3405780ae0b0446c8fbb242a021a08ac2fb079d00be08a85ab0b661a72016c02d089e00bc766414d829a494a079c4472069028e29d8e190fc61fe46c487e10f161fb437a8f5f039a07f4352883501721b3431a818101e61c3407880a28403039c60641fb8cce1b6483880b510b107e675d807483ef064c2b0416381be058a090c003024107ce377827e82d305bc0b441f182de0b920f0ca5b075e28e20e4c533105906ae164834a80bf039c0de8c0c805300a4003404d809a017a0a5d04f03c104b600885bd00060054096814b05f642bc0aec15d16cd04b6096843f112d052e2de8cb9025a0724001801508e631a469e879b0d8633646238ed7198a06ac0a584e31ac231920d5c5bd19720724001801508e631a469e87a10fee2d9c66c8ecf0cad052e2de8cb912da38cc645832f029504b62de8cb9193631a47ff8003002a11cc66c8c47035619b40f8812d1b2e091c31884e310d507c61ac865107d63b5c42f902a81e703cc39541efa3f24142046c03f011904ee5228af900e6033a04ec13b1b59007600e8cd080a3027400e8050826f027409b4047803a011a018c01d006107a604e84ba8097007402540e3813a038a0f1c09d1599076604e83f4804700740114163813a058a056c09d0159074e04e868c83a300742ad41bf813a19e20dec01d05d5002e00e800a835f007441441ad813a35120bec09d02f9068e00e911e83430274406419f803a2d8a0ccc01d17bd065e04e8ca6832b00744a2418b813a1b3a0c3c01d18d5061600e82cc830702745cf4179803a403a0b6c01d131105ae00e892e82d300748a54167803a3f620afc01d1ba5056e00e893c82b302747764157803a1e1a0aac09d1205053604e857480ef007403b414b803a0c1a0a4c09d1191051e00e8fa68283007471d413d803a46c2099c09d112904be00e8cbc8253027477b4127813a1f5a092c01d1bb1048e00e860481cf00740734121803a0b6a08fc01d1325046600e89b8822300744e3410d803a267a082c01d134503fe00e89b481ef00744d440eb803a261a072c01d1315037600e89b681a700744ca40cf803a))) (q (q (ReplayFast.packedGroup 6 0x440ff89f500020fac24688d70bf2294a028c04700ba007c2a6800f016e00ac001803700a207fc4fa85f90002294c1f5854900c242fa028c04700ba153400f800f016e000c02889f50b82000451f83eb091a012c7498d4f1fba057c8ac40518006011c02e803701ea18346c880f30e4210bc3dd849f089e12341f583f7000227c2015c003006e282c4f380f303fe170400084050b7625ec503401f808e017479e854d04ae003c06b81211e7204243e3806313de04ec4ff400f808e01742a682571cea109c785849707d6029c87783d1078e009c7ff831910ad00261e58ef48007011c02e80bb003e089c00482430a9a00dc128800f04361bd42988f5b0fc21f8c3c587f90056347410d83b50006142c013402b8d460e941df83d1078e1b3412f80270ca207540ba811305ba0c04122868300562f9a007c0470176007c11380090406090a004c0370182073c299800904aa03d47968ccf00be086a004c499006e030429981cf04a2088c110805d0462086c2a5805f111a40a46678d811c5a097c39c80ef01e200243c886a91ade39f43ea886d0142143c3dc8139001d007e023805d00a2007c0bc806710f604d422d83ff0802060a033c04700ba014400f8243016e14fc01b82551e5a086c3578277111a1b74013806f11820f443048856803f14fc0ee8f31043a037c094824709fa062c00f4051808e017429f849707d60362023c04700a2086c03385390a5e090c2a4822680cf011c028821b017611cc033854f08ca097c12b8af525420f2c2bf8125004e469435683a70e2e342c0b5805b0671019e0238051043602ec121805f03f6011c05d803700a2086c12880c507820f4412f81cd01fa38b202fc3b3075a009c1e6825e80a3011c2ff80ba808f17ec02385f71425011e101803708e618dc1004037808e02cc01b805d01d6039c0638c0c806f03ac02380b3006e027c0e7811f04961bdc299925b0bf21f843f180d30f1636242a5888d01ca1aa41d68e4305620e1201bc037120a034a025c25703ba150c10e801902c2057c0438154808f00dc10180d2806f1afc03680ea804300840a88862806336ec0088858804338643f18d8904a2028c0a98020804f009c02f8a0101ee00c40288e190fce1c94128806704e2012c01b811b106e19ac32f80ed164a05f493e4037804e017c01b83a5002e01fc500403780ce009c5968271008e032c02f8a0101ee00c40288e190fc636243f0878b04a2239c47580811652026458f8f5f004204c40fe803701450266013805f1402308c04c40818bee17bc2f98e190fc61fe46c487e10faa1eec8a890290d46450c72e803702a202e46dc8ff70c66206438587c50e9a1be47da84b3081240d2033c027008e032c07b803100a238643f18d890fc21f54482866703f62ca467183a522a240a458f814f037a434c2a5894c808f009c02f80f70062014470c87e70e4a07ac0238ab70096019c08b407fa39e0262033c02701ee017c500803100a238643f387251d7a03bc59685f30bee1eac000405f804e0de408e8b2700be032c02684fd1641017e01380f700be2cb490b83a503122c8c12d8005023a0de401880511c321f9c39282510dee0064033811b106e03b41198b250102218c0b1867d00fe053c335914680bf0de419a8e251eca00542e74051815e017c0f58027008e485c1bc804d165a253c83e80510a6e2c8a057c05f03d6009c5008047165a253c29b8b23026e026627f8b2680bf009c0658cdf0a7214cc594802703722c8a023c1fb0796032a018c0bb004f048401380470062097406180f504a207ec90b823d049a08c40fc82630e4a40c43f38f5b012a085a018c027008e485c126850309fe007c8e18248804f011c0fd85f9008e009c90b810b0a06289a013c5f90222442401880470a9a017c0eb8133004d017e88485f9022200c42a68047170e026405b805f04561dbc0ee81770252009a04cc5f902224424018854d008e364439087bb03ae3914013844f03c23b3202fc5f90222442401880b70566109c0bf402d81ea1bdc01640318322011c0608e8100622e442998d55242e0812018c0311d02116c02f80e916d9017e0188e811d16394c5ae40319d0224ec49b80c10dee11cc0238b870c1a156407a8d9103fe03cc75b844f05c217d42f8810b0e421ca42dd84050a5a14cc3dd82131722052c76684491c9e00f48288b6d006202641d686a106ca320c31c86e8808f0e9402f81eb008e17e40578111079e20b429685290a662e447288e4f170e113c2ac40af920a02fc1e080470dee017c0f583d1074a02bc4168e2517f902be1d28119015e0734354925b11ca1f84227878b1d2a1f1c06e40bf808e017c1e883a5120a02fc30680f9015e14cc0648fce81f303040ff80c98b760cd205fc0c903922e0a023c05f0186011c11889050479011e1e8801900ce017c0f580470186092c1d28217039e14cc716405f87a203e402f8263254208f42ff821f0242394c02f83d104c64a8411e821700ea0efc13086a50bfe087c37a818d01f20f440ea81c30241017e1e885f900be02fc950811080bf17e41e8805f25422b7c2fc805f07a24a8437b80f90242074c0e38e5303ba2e04062819d144e355c296841d031615c40d0419d81f204841df83d30339071e1e8818d0bf2017c95083bf16da048437b80f91722075435482710387) (ReplayFast.packedGroup 6 0x5c26991ce80170084004824f0046006c5378257005a00ac56480330242002c57681db001e00e4114816909fe4624585829b00c201940cb400b9592048402080bd00ea38643f387250fc20dec0218d910015010e1bd8ac9024202f402188370017002c5834043817a043c0d2870c8083072c119825700ea02f437b8ac905c202dc06282290a9a2c0a016c01b004229bc00483c7004e0f4400c8143025a083c64d402b803606cc581852d004229bc01183f715ae078424b40218036008405e801315910086015804103d6008c00d800900ea004c03e8dff117e230c01080751c321f8c6c48abb0086009c1748ac5005a3bac5604043877a0dd400b902e808301040828231157d01062fb8074805701d4014c5f90219008e00088e88037006c10181af040100760008abc8037152c0fd866707a20a8a004c037001227644f38013800200f494d80010026144c0f580568027004c000803303d600f491d801b0242020c044825b242e0de4011803124de18b41618d5b02b2287c1e78091020206b200dc0c103d616d460640138cce000406081eb19c6004c00e90e90db200a40279189056a02ac16f801b0f520232014c02b00c6018404d9188803b338c1e483d1003a019c34f8833227d00761e4802707a20f4c027803f012e010c78280291fe5004e289866719c607ac41f86df003201740348013003a4622009c3d50db21aac35690e9107e338c15a80ab05be0104009836702e2014a034cce3107e06a4898804f011e0aba02ec46f011e2f3a02bcef501b607442264029804e00cc0c981f7060a199c0bc802880a725fc023402187620082024c375004d00f605a803b8032004401d843f002a00f4024815d00cd0126013803f0092020c0db81b1037e1244049912104d234ca024c8ed030e39d201ec0111c0600c400a85d1007601242488187007a048c2f681e28093004400a803b0092019c3438b668093012404180ac80931744008842d011a014c0f182ab02410106031857719c635a40548026807702d453840358852000403b4021839a1bcc29d873b004100a64fb8965061a45d2005c0332391000601d800b009e00041e880290082302401a804910be2cfc21a902b1f2d0126014800b009e00ec0208035181200041e8869904de221c93b8340808300ec00083d10052010400880310d3a0064708868104d9010600083d100821a6433e867f0076165c6ed80290b9247a48d68e10808300ec005804f00020f4c0208015007e429c74181408077002c03480008017010400083d300160014003400b8082002c008800100520484003815b0716047402480b1084200ea024d2771c2101062898000801700041e9800b07a200cc024804123a2420c30f891b17ae00a2020c00107a20a0c020404980020f440338041077a0f4c0058033047e0904171826b07f1010600083d100b9002e00083d307a200a423b91e90d322f9c33e806711023d847084001a2620004005874100560044898800100161d04020926f242e003c91d91951d09000689881fb0052005c85181e500320fac0078375004e00040684039801e2f8a014c05503f60f441e4866719c600643338007033e00a40bd82f100cd00d60088038806700cc9018048806700cc8988035009300cc8b940358582105427880fb07a609940c289ec806700d40248033009e0f440a48018809300cc2ee8512806700cc007901300d6013c02086430092004401a8cbf001e22d477882af210211cc5e790a3034e1f7c3d2870f00ae0bec5ac81eb02f20be4197828906c5015e007804f10663f6c067817880830c940208026806b01ec01a807900f601bc0e280571de901ee03c803380663bd203cc3d100f2039c10a800500de40545dd804680f300641fb85dc80df1354035c12102ae013c00782c9058e018c1e883d300ce07cc378909b03563a141a48eb30412448403581a309be0962035c51d025d019e1948235004d018e01583d50aee081c013405d9ffe009a023c04700b9013e027810300c61d8403782570b61018e0b7825b140a05b2027c375009e006200fc2d30241003e00f81db014a414400c83d1003e076c0529051003208e411f816d03ce003c1cc918706ea009c3e78d2d11f9003e00f81db047208fc0b680a520a20064007839706ea0214013400f803e079c05281210482076c0b3905100320274312904101ce068c24681210592006405a800e80c30b0c090401f80c20dbc1ba8103003e095c1df8067118a1bec03180d50ef2051a033c1210206009c40b82c308e2466200fc06106ea040c013837906de02dc0bc809b00c604841ea83d1102e02d40ab82c303f611c436d921919621944033801f12ba01ac537806d8bf201d2035ccb122ca2c540358bc8803f007c001406781962d540338a0f1dfe284a033c0bb04222b2407f8b151aa9018e1ba802706de0f4405a839b20361b6a030c1ed0032059c03c80db200e017e011812080a344a4629401f819a278400f402b86160cb4013401f857e00da007d15f1dea01f2004c04700ba15340018037003e003c05b802b04a200245058a191d1217e451b846514a50026015804700ba153400780b7000600dc07a860d1b2203cc0ff8721085e1eec24f844f091a0fac1fb80a7140e015403d80088057011c02e801f0a9a003c05b802b01ae000c01b80510b76)) (q (ReplayFast.packedGroup 5 0x2c001800906c2326a006d23b0475001e2fc800480030004002c005001a002c01e8007066a48ec64d8ac906b62cda002c00d000a003e05a8006800b002c0cc825b02f604740029217003200bc1c5819f0022009c34f800f0469004600886671c220092006c00d0016005c90b8007002900361e883d30d7e002c006801d02f6013401881150032017c0108061003500761e8800d007a002c00ad23b23aa326a006c3d1001608340bd8031003200a400e819b165d002e024800b005a005400c8011007a00c410c8e03001a099c0ad88250552007a016c0190076187a015c03d000100a608e825b04da001476b402785f60142011cd5b024100861d1812080370bec479401582423114013400d932e009a003c00d000e1d02006c00d000e00041bc8009006a038405d400d87a207ec003805506f201dc5ed4007801a012417d83d1002a006c0af8009004201140a2800680430f4400d800902be02541ea80211566058402c820b028a406434080e280430f4400d800902be2f8c17d8145225a466200dc1b503ae15340f84015801a012417d8015037623b200ac00d01360f446559131019635ec606400d802a003402d801b07a20f5422683f702d60ce200dc015001a016c1e8804905f623f4010802b001200341e8801500b60f541b68028801b00541e8800d0a02244c115400d802a0f4404a82a107aa0124011801b089a0fdc1fe84cb09a20cc44238d3b0f7e105c20c8c6519ae33646698cd5001a3332011c01507a2025415083d500920bec010800911fa1e9c0bb802308923814692808b21e5008e47e91a505420fdc65584d1143606540398046803700ac0044015802a05cc011401587a2008c00d8049002a0024489802ba2ca288c1398a33050e0c3c61d401587aa0f4400d804905f639c41b68db30052438c00a8cab0256373429040298382063c6d98e7100920bec47e857714760b14090402387a2006c214804906f20dbc0a6800900524594027802280532f7417d8015045a059403884d880472f7443981f50f8500568b28cb10f2a0c0c00a4021820e0b1c164813e80370dbc764401597920a1c61d400f8376067c0ad803f036e049c0ad80150022099c28d8e030279001e003815f12b6060473a8014801740bc013400980ea002c01084630012006c007804b1b95003e036800a8013002c03a80290016008401180751c321f8c3fc806d019600241d283bf15761a942fb8db9157e19442a683f712b21382004c00b00da0084065921b0016002403680210196003c55d80751c321f843c58ab920620084065800b23a6025401381131589003e12b81db001e00e411484ff1586) (ReplayFast.packedGroup 2 0x1e326c00080050006002c01b83610011000e0008003000b001400c808904b6002c0159217009a017c19a80230229000e005800919360d6c1b08003000a00ac91d83351461000e003800500260004005800300ea326c1ad804d000a00ac0064003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27745 : (runProg 6 (evenMask 217) (s27745,get4 s27745 0) p27745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u44 := (R (R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104) u108 108)
  have u54 := (R (R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104) u118 118)
  have good : Claims4 f s27745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z697,(R Z4938 u86 86),Z697,Z697⟩,⟨(R u106 Z1756 106),(R (R Z6902 u18 18) u82 82),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u54 Z2774 54)⟩,⟨⟨Z174,Z4092,Z174,Z174⟩,⟨Z969,(R Z5083 u86 86),Z969,Z969⟩,⟨(R u54 Z1943 54),(R (R Z7215 u18 18) u82 82),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨(R u79 Z340 79),(R Z4290 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R Z5282 u84 84),Z1292,Z1292⟩,⟨(R u44 Z2251 44),(R (R Z7645 u40 40) u104 104),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3321⟩,⟨⟨(R u15 Z513 15),Z4726,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1468 u31 31),Z5558,(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u113 Z2538 113),Z3577⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z717,Z4970,Z717,Z717⟩,⟨Z1813,Z6988,Z1813,Z1813⟩,(R u127 Z2849 127)⟩,⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1069,Z5149,Z1069,Z1069⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7235 u18 18) u82 82),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3124⟩,⟨⟨(R u88 Z385 88),Z4358,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1330,(R Z5330 u86 86),Z1330,Z1330⟩,⟨Z2341,(R (R Z7717 u40 40) u104 104),Z2341,Z2341⟩,Z3392⟩,⟨⟨Z562,(R Z4774 u84 84),Z562,Z562⟩,⟨(R Z1497 u95 95),Z5755,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2607 49),Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z748 79),Z5016,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,(R (R Z7041 u18 18) u82 82),Z1860,Z1860⟩,(R u113 Z2946 113)⟩,⟨⟨Z261,(R (R Z4190 u84 84) u86 86),Z261,Z261⟩,⟨(R u88 Z1156 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R (R Z7256 u18 18) u82 82),Z2135,Z2135⟩,(R u54 Z3182 54)⟩,⟨⟨(R u65 Z440 65),Z4436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5374 u86 86),Z1370,Z1370⟩,(R u106 Z2380 106),Z3456⟩,⟨⟨(R Z613 u108 108),Z4820,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1530 96),Z6720,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2666,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,(R (R Z7178 u18 18) u82 82),Z1905,Z1905⟩,(R u124 Z2995 124)⟩,⟨⟨(R Z294 u86 86),(R Z4250 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1238,(R Z5237 u84 84),Z1238,Z1238⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7291 u18 18) u82 82),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z485 u42 42),Z4578,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1408,Z5472,Z1408,Z1408⟩,(R u49 Z2518 49),Z3527⟩,⟨⟨(R u79 Z657 79),Z4916,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6763 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2719 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z705,(R Z4943 u86 86),Z705,Z705⟩,⟨Z1785,(R (R Z6907 u18 18) u82 82),Z1785,Z1785⟩,(R u54 Z2779 54)⟩,⟨⟨Z182,Z4109,Z182,Z182⟩,⟨Z990,Z5092,Z990,Z990⟩,⟨Z1959,(R (R Z7219 u18 18) u82 82),Z1959,Z1959⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z346 79),(R Z4302 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,(R Z5300 u84 84),Z1300,Z1300⟩,⟨Z2300,Z7688,Z2300,Z2300⟩,Z3325⟩,⟨⟨(R u15 Z524 15),Z4737,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1479,Z5572,Z1479,Z1479⟩,(R u49 Z2544 49),Z3587⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z721,Z4981,Z721,Z721⟩,⟨Z1818,Z6995,Z1818,Z1818⟩,Z2859⟩,⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),Z5157,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7240 u18 18) u82 82),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u88 Z396 88),Z4384,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1338 u82 82),(R Z5335 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2345 u111 111),Z7744,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3399⟩,⟨⟨(R u44 Z580 44),(R Z4785 u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1506,Z5767,Z1506,Z1506⟩,(R u113 Z2622 113),Z3644⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3994,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z760 15),Z5023,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1868 u108 108),(R (R Z7047 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2955 113)⟩,⟨⟨Z268,(R Z4198 u84 84),Z268,Z268⟩,⟨(R u88 Z1162 88),(R (R Z5207 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),(R (R Z7262 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3196⟩,⟨⟨(R u65 Z449 65),Z4460,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z5384 u86 86),Z1381,Z1381⟩,Z2384,Z3464⟩,⟨⟨(R Z617 u108 108),Z4829,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u96 Z1539 96),(R (R Z6731 u18 18) u82 82),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R Z2673 u60 60),Z3703⟩⟩,⟨⟨⟨Z147,(R Z4058 u86 86),Z147,Z147⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5065 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R (R Z7184 u18 18) u82 82),Z1918,Z1918⟩,(R u124 Z3004 124)⟩,⟨⟨(R Z298 u86 86),(R Z4258 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1260,(R Z5248 u84 84),Z1260,Z1260⟩,⟨(R u44 Z2193 44),Z7322,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u106 Z492 106),Z4600,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u96 Z1421 96),Z5520,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u113 Z2526 113),Z3540⟩,⟨⟨Z669,(R Z4922 u84 84),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6782,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2744 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z709,(R Z4949 u86 86),Z709,Z709⟩,⟨Z1797,(R (R Z6913 u18 18) u82 82),Z1797,Z1797⟩,(R u63 Z2824 63)⟩,⟨⟨(R Z190 u84 84),Z4120,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1025,Z5107,Z1025,Z1025⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7224 u18 18) u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u124 Z3101 124)⟩,⟨⟨Z364,Z4314,Z364,Z364⟩,⟨(R Z1314 u18 18),(R Z5311 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2319 u47 47),Z7694,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3331⟩,⟨⟨(R u79 Z543 79),Z4746,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1483,Z5580,Z1483,Z1483⟩,(R u113 Z2569 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z728 15),Z4990,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1827 44),Z7006,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2912⟩,⟨⟨(R u65 Z238 65),Z4156,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u54 Z1086 54),Z5164,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2083,(R (R Z7245 u18 18) u82 82),Z2083,Z2083⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z414 1),Z4404,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5343 u86 86),Z1343,Z1343⟩,(R u48 Z2351 48),Z3420⟩,⟨⟨Z593,(R Z4793 u86 86),Z593,Z593⟩,⟨Z1510,Z5782,Z1510,Z1510⟩,(R u113 Z2633 113),Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5033,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1873,Z7095,Z1873,Z1873⟩,Z2965⟩,⟨⟨Z273,(R Z4216 u84 84),Z273,Z273⟩,⟨Z1171,(R Z5223 u84 84),Z1171,Z1171⟩,⟨(R u106 Z2180 106),(R (R Z7268 u18 18) u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3210⟩,⟨⟨Z460,Z4492,Z460,Z460⟩,⟨(R Z1389 u95 95),(R Z5407 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2394,Z3500⟩,⟨⟨(R u15 Z630 15),Z4871,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z6751 u18 18) u82 82),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u124 Z2687 124),Z3729⟩⟩,⟨⟨⟨Z154,Z4066,Z154,Z154⟩,⟨Z940,(R Z5073 u86 86),Z940,Z940⟩,⟨Z1923,(R (R Z7191 u18 18) u82 82),Z1923,Z1923⟩,(R u106 Z3008 106)⟩,⟨⟨(R u15 Z305 15),(R Z4264 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,(R Z5269 u84 84),Z1282,Z1282⟩,⟨Z2235,(R (R Z7363 u40 40) u104 104),Z2235,Z2235⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,⟨⟨Z499,Z4628,Z499,Z499⟩,⟨(R u124 Z1430 124),Z5545,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u113 Z2530 113),Z3555⟩,⟨⟨Z689,(R Z4927 u84 84),Z689,Z689⟩,⟨Z1735,(R (R Z6832 u40 40) u104 104),Z1735,Z1735⟩,(R u54 Z2757 54),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z713,Z4958,Z713,Z713⟩,⟨Z1808,Z6931,Z1808,Z1808⟩,(R u127 Z2840 127)⟩,⟨⟨Z194,(R Z4126 u86 86),Z194,Z194⟩,⟨Z1049,Z5118,Z1049,Z1049⟩,⟨Z1977,(R (R Z7229 u18 18) u82 82),Z1977,Z1977⟩,(R (R u124 Z3119 124) u128 128)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4336,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1321,(R Z5319 u86 86),Z1321,Z1321⟩,⟨Z2329,Z7708,Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u79 Z551 79),(R Z4752 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,Z5617,Z1493,Z1493⟩,(R u49 Z2595 49),Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z742 79),Z4999,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 Z1838 44),(R (R Z7018 u40 40) u104 104),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u49 Z2927 49)⟩,⟨⟨Z249,Z4180,Z249,Z249⟩,⟨Z1141,(R (R Z5195 u84 84) u86 86),Z1141,Z1141⟩,⟨(R u106 Z2112 106),(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z426 1),Z4418,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1362 u31 31),(R Z5353 u86 86),(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R u48 Z2363 48),Z3451⟩,⟨⟨Z603,Z4814,Z603,Z603⟩,⟨Z1520,Z5808,Z1520,Z1520⟩,Z2645,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z5050,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1896,(R (R Z7173 u18 18) u82 82),Z1896,Z1896⟩,(R Z2990 u42 42)⟩,⟨⟨Z284,(R Z4232 u84 84),Z284,Z284⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5229 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R (R Z3225 u118 118) u128 128)⟩,⟨⟨(R Z481 u42 42),Z4512,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,(R u49 Z2510 49),Z3519⟩,⟨⟨(R u79 Z646 79),(R Z4904 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,(R (R Z6755 u18 18) u82 82),Z1659,Z1659⟩,(R u54 (R u49 Z2706 49) 54),Z3738⟩⟩,⟨⟨⟨Z161,Z4076,Z161,Z161⟩,⟨(R Z964 u84 84),(R Z5078 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u54 Z1932 54),(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z328 79),(R Z4278 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R Z5276 u84 84),Z1287,Z1287⟩,⟨(R (R Z2240 u108 108) u111 111),Z7584,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3317⟩,⟨⟨(R u106 Z504 106),Z4684,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5551,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,(R u113 Z2534 113),Z3561⟩,⟨⟨Z693,(R Z4932 u84 84),Z693,Z693⟩,⟨Z1751,(R (R Z6868 u40 40) u104 104),Z1751,Z1751⟩,(R u54 Z2768 54),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z702,(R Z4939 u86 86),Z702,Z702⟩,⟨Z1761,(R (R Z6904 u18 18) u82 82),Z1761,Z1761⟩,(R u54 Z2776 54)⟩,⟨⟨Z176,Z4098,Z176,Z176⟩,⟨Z978,(R Z5085 u86 86),Z978,Z978⟩,⟨(R u54 Z1944 54),(R (R Z7216 u18 18) u82 82),(R u54 Z1944 54),(R u54 Z1944 54)⟩,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨(R u79 Z341 79),(R Z4292 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1294,(R Z5284 u84 84),Z1294,Z1294⟩,⟨(R u48 (R u44 Z2260 44) 48),Z7646,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,Z3322⟩,⟨⟨(R u15 Z517 15),Z4728,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u31 31),Z5561,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2540 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z718,Z4973,Z718,Z718⟩,⟨Z1814,Z6992,Z1814,Z1814⟩,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),Z5152,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,(R (R Z7237 u18 18) u82 82),Z2015,Z2015⟩,(R u63 Z3127 63)⟩,⟨⟨Z390,Z4366,Z390,Z390⟩,⟨Z1333,(R Z5331 u86 86),Z1333,Z1333⟩,⟨(R Z2342 u111 111),Z7733,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3393⟩,⟨⟨Z565,(R Z4775 u84 84),Z565,Z565⟩,⟨(R Z1499 u95 95),Z5758,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2609 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3986 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z751 79),Z5018,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7042 u18 18) u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u113 Z2947 113)⟩,⟨⟨Z262,(R (R Z4191 u84 84) u86 86),Z262,Z262⟩,⟨(R u88 Z1158 88),(R (R Z5202 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2167 106),(R (R Z7257 u18 18) u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u54 Z3188 54)⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5376 u86 86),Z1371,Z1371⟩,(R u106 Z2381 106),Z3458⟩,⟨⟨(R Z614 u108 108),Z4821,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1533,Z6722,Z1533,Z1533⟩,Z2670,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R (R Z7179 u18 18) u82 82),Z1906,Z1906⟩,(R u106 Z2997 106)⟩,⟨⟨Z295,(R Z4252 u84 84),Z295,Z295⟩,⟨Z1239,(R Z5241 u84 84),Z1239,Z1239⟩,⟨Z2189,Z7296,Z2189,Z2189⟩,(R u63 Z3237 63)⟩,⟨⟨Z486,Z4579,Z486,Z486⟩,⟨(R Z1415 u32 32),Z5511,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u49 Z2520 49),Z3533⟩,⟨⟨(R u79 Z658 79),Z4918,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6764,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2738 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z706,(R Z4944 u86 86),Z706,Z706⟩,⟨Z1788,(R (R Z6908 u18 18) u82 82),Z1788,Z1788⟩,Z2806⟩,⟨⟨Z185,Z4111,Z185,Z185⟩,⟨(R (R Z992 u18 18) u24 24),Z5093,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1968,(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),Z1968,Z1968⟩,(R u127 Z3062 127)⟩,⟨⟨Z349,(R Z4304 u86 86),Z349,Z349⟩,⟨Z1301,(R Z5302 u84 84),Z1301,Z1301⟩,⟨Z2305,Z7689,Z2305,Z2305⟩,Z3326⟩,⟨⟨(R u15 Z529 15),Z4739,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1480,Z5574,Z1480,Z1480⟩,(R u54 (R u49 Z2546 49) 54),Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z722,Z4982,Z722,Z722⟩,⟨(R u44 Z1820 44),Z6997,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1075,Z5159,Z1075,Z1075⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R (R Z7241 u18 18) u40 40) u82 82) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z401 u104 104),Z4390,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1339 u82 82),(R Z5337 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2347 u111 111),(R (R Z7753 u40 40) u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3403⟩,⟨⟨(R u44 Z581 44),(R Z4787 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1507,Z5776,Z1507,Z1507⟩,(R u113 Z2623 113),Z3647⟩⟩,⟨⟨⟨Z88,Z3996,Z88,Z88⟩,⟨(R u48 (R u15 Z762 15) 48),Z5024,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7050 u18 18) u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u113 Z2956 113)⟩,⟨⟨Z269,(R Z4202 u84 84),Z269,Z269⟩,⟨(R u88 Z1165 88),(R Z5208 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2171 106),(R (R Z7264 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u54 Z3197 54)⟩,⟨⟨(R u65 Z450 65),Z4466,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5387 u86 86),Z1382,Z1382⟩,(R u106 Z2391 106),Z3465⟩,⟨⟨Z618,Z4865,Z618,Z618⟩,⟨(R u96 Z1542 96),Z6744,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u124 Z2678 124),Z3704⟩⟩,⟨⟨⟨Z149,(R Z4060 u86 86),Z149,Z149⟩,⟨Z917,(R Z5068 u84 84),Z917,Z917⟩,⟨Z1919,(R (R Z7185 u18 18) u82 82),Z1919,Z1919⟩,(R u124 (R u106 Z3005 106) 124)⟩,⟨⟨(R Z299 u86 86),(R Z4259 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1262,(R Z5255 u84 84),Z1262,Z1262⟩,⟨(R u44 Z2197 44),Z7324,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u106 Z495 106),Z4604,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1423,Z5529,Z1423,Z1423⟩,(R u113 Z2527 113),Z3542⟩,⟨⟨Z671,(R Z4923 u84 84),Z671,Z671⟩,⟨Z1712,(R (R Z6811 u40 40) u104 104),Z1712,Z1712⟩,(R u113 Z2745 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z710,(R Z4951 u86 86),Z710,Z710⟩,⟨Z1798,(R (R Z6914 u18 18) u82 82),Z1798,Z1798⟩,(R u63 Z2826 63)⟩,⟨⟨(R Z191 u84 84),(R Z4122 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1045,Z5110,Z1045,Z1045⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7226 u18 18) u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u124 Z3106 124)⟩,⟨⟨(R Z374 u24 24),Z4316,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1317,(R Z5313 u86 86),Z1317,Z1317⟩,⟨Z2326,Z7697,Z2326,Z2326⟩,Z3333⟩,⟨⟨(R u79 Z544 79),Z4748,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,Z5585,Z1490,Z1490⟩,(R u113 Z2570 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z732 15),Z4992,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1832 44),(R (R Z7009 u40 40) u104 104),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u49 Z2920 49)⟩,⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u54 Z1096 54),Z5186,(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R Z2107 u42 42),(R (R Z7247 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z415 1),Z4410,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R Z5346 u86 86),Z1355,Z1355⟩,(R u48 Z2352 48),Z3432⟩,⟨⟨Z594,(R Z4796 u86 86),Z594,Z594⟩,⟨Z1517,Z5787,Z1517,Z1517⟩,(R u113 Z2634 113),Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z5035,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1886,Z7119,Z1886,Z1886⟩,(R (R Z2986 u42 42) u60 60)⟩,⟨⟨Z275,(R Z4218 u84 84),Z275,Z275⟩,⟨(R Z1181 u95 95),(R Z5225 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2181 106),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3213⟩,⟨⟨Z470,Z4502,Z470,Z470⟩,⟨(R Z1390 u95 95),(R Z5409 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2398 u112 112),Z3505⟩,⟨⟨(R u15 Z631 15),Z4873,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z6752 u18 18) u82 82),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u124 Z2690 124),Z3732⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,⟨Z941,(R Z5074 u86 86),Z941,Z941⟩,⟨Z1924,(R (R Z7192 u18 18) u82 82),Z1924,Z1924⟩,(R u106 Z3010 106)⟩,⟨⟨(R u15 Z308 15),(R Z4266 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R Z5271 u84 84),Z1283,Z1283⟩,⟨(R (R Z2236 u108 108) u111 111),Z7412,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u106 Z500 106),Z4640,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u96 Z1432 96),Z5546,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u113 Z2531 113),Z3557⟩,⟨⟨Z690,(R Z4928 u84 84),Z690,Z690⟩,⟨(R Z1736 u42 42),Z6836,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u54 Z2764 54),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,Z4963,Z714,Z714⟩,⟨Z1809,(R (R Z6939 u40 40) u104 104),Z1809,Z1809⟩,(R u127 Z2841 127)⟩,⟨⟨(R u1 Z200 1),(R Z4127 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,Z5124,Z1063,Z1063⟩,⟨Z1990,(R (R (R (R Z7231 u18 18) u40 40) u82 82) u104 104),Z1990,Z1990⟩,(R (R u124 (R Z3120 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4346,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1324,(R Z5321 u86 86),Z1324,Z1324⟩,⟨Z2330,(R (R Z7712 u40 40) u104 104),Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u79 Z555 79),Z4754,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1494 u95 95),Z5622,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2596 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3910 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z743 79),Z5001,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1847,(R (R Z7037 u18 18) u82 82),Z1847,Z1847⟩,(R u49 Z2932 49)⟩,⟨⟨Z258,Z4186,Z258,Z258⟩,⟨Z1142,(R (R Z5196 u84 84) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2113 106),(R (R Z7251 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3166 127)⟩,⟨⟨Z429,Z4419,Z429,Z429⟩,⟨(R Z1364 u31 31),(R Z5354 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u48 Z2364 48),Z3452⟩,⟨⟨Z605,Z4816,Z605,Z605⟩,⟨Z1525,Z5810,Z1525,Z1525⟩,Z2647,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5055,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1899,(R (R Z7175 u18 18) u82 82),Z1899,Z1899⟩,(R (R Z2991 u42 42) u60 60)⟩,⟨⟨Z286,(R Z4234 u84 84),Z286,Z286⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5230 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z7282 u18 18) u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R Z3226 u128 128)⟩,⟨⟨(R Z482 u42 42),Z4556,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1396,Z5422,Z1396,Z1396⟩,(R u49 Z2511 49),Z3521⟩,⟨⟨(R u79 Z647 79),(R Z4905 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u54 (R u49 Z2707 49) 54),Z3739⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,⟨(R Z965 u84 84),(R Z5079 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1933,(R (R Z7198 u18 18) u82 82),Z1933,Z1933⟩,(R Z3042 u60 60)⟩,⟨⟨(R u79 Z331 79),(R Z4280 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1288,(R Z5277 u84 84),Z1288,Z1288⟩,⟨(R Z2241 u111 111),(R (R Z7614 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3318⟩,⟨⟨(R u106 Z505 106),Z4692,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,(R u113 Z2535 113),Z3566⟩,⟨⟨Z694,(R Z4934 u84 84),Z694,Z694⟩,⟨(R u106 Z1752 106),(R (R Z6884 u18 18) u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u54 Z2769 54),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z703,(R Z4940 u86 86),Z703,Z703⟩,⟨Z1765,(R (R Z6905 u18 18) u82 82),Z1765,Z1765⟩,(R u54 Z2777 54)⟩,⟨⟨Z178,Z4100,Z178,Z178⟩,⟨Z979,(R Z5087 u86 86),Z979,Z979⟩,⟨Z1955,(R (R Z7217 u18 18) u82 82),Z1955,Z1955⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z343 79),(R Z4294 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1295,(R Z5289 u84 84),Z1295,Z1295⟩,⟨(R (R u44 (R Z2266 u42 42) 44) u60 60),(R (R Z7653 u40 40) u104 104),(R (R u44 (R Z2266 u42 42) 44) u60 60),(R (R u44 (R Z2266 u42 42) 44) u60 60)⟩,Z3323⟩,⟨⟨(R u15 Z518 15),Z4733,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u31 31),Z5563,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u54 (R u49 Z2542 49) 54),Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z719,Z4976,Z719,Z719⟩,⟨Z1815,Z6993,Z1815,Z1815⟩,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z225 65),Z4136,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),Z5154,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R (R Z7238 u18 18) u82 82),Z2016,Z2016⟩,(R u63 Z3128 63)⟩,⟨⟨(R u88 Z391 88),Z4370,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1335 u82 82),(R Z5332 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2343 u111 111),(R (R Z7741 u40 40) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3395⟩,⟨⟨(R u44 Z574 44),(R Z4781 u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1500,Z5760,Z1500,Z1500⟩,(R u49 Z2610 49),Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5020,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7044 u18 18) u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u113 Z2952 113)⟩,⟨⟨Z263,(R (R Z4192 u84 84) u86 86),Z263,Z263⟩,⟨(R u88 Z1159 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2168 106),(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u54 Z3194 54)⟩,⟨⟨(R u65 Z446 65),Z4450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z5379 u86 86),Z1375,Z1375⟩,Z2382,Z3460⟩,⟨⟨(R Z615 u108 108),Z4823,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1536,(R (R Z6724 u40 40) u104 104),Z1536,Z1536⟩,(R Z2671 u60 60),Z3697⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),Z1907,Z1907⟩,(R u124 Z3002 124)⟩,⟨⟨(R Z296 u86 86),(R Z4254 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1242,(R Z5244 u84 84),Z1242,Z1242⟩,⟨(R u44 Z2191 44),Z7320,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3238 63)⟩,⟨⟨Z488,Z4588,Z488,Z488⟩,⟨(R Z1418 u60 60),Z5515,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u49 Z2524 49),Z3536⟩,⟨⟨(R u79 Z659 79),Z4920,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6766,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2739 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z707,(R Z4946 u86 86),Z707,Z707⟩,⟨Z1789,(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),Z1789,Z1789⟩,(R u63 Z2814 63)⟩,⟨⟨(R Z188 u84 84),Z4112,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z995 u24 24),Z5103,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7221 u18 18) u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u127 Z3063 127)⟩,⟨⟨Z353,(R Z4310 u86 86),Z353,Z353⟩,⟨Z1304,(R Z5304 u84 84),Z1304,Z1304⟩,⟨(R Z2317 u47 47),Z7691,(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3327⟩,⟨⟨(R u15 Z531 15),Z4741,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5576,Z1481,Z1481⟩,(R u54 (R u49 Z2547 49) 54),Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z723,Z4985,Z723,Z723⟩,⟨Z1821,Z7001,Z1821,Z1821⟩,(R u88 Z2892 88)⟩,⟨⟨(R u65 Z233 65),Z4152,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,Z5160,Z1084,Z1084⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7242 u18 18) u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3152 127)⟩,⟨⟨Z406,Z4392,Z406,Z406⟩,⟨(R Z1340 u82 82),(R Z5339 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2348,(R (R Z7776 u40 40) u104 104),Z2348,Z2348⟩,Z3412⟩,⟨⟨(R u44 Z585 44),(R Z4789 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1508,Z5778,Z1508,Z1508⟩,(R u113 Z2624 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z5026,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7052 u18 18) u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u113 Z2958 113)⟩,⟨⟨Z271,(R Z4206 u84 84),Z271,Z271⟩,⟨Z1167,(R Z5212 u84 84),Z1167,Z1167⟩,⟨(R u106 Z2172 106),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3200⟩,⟨⟨(R u65 Z452 65),Z4468,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R Z5389 u86 86),Z1387,Z1387⟩,(R u106 Z2392 106),Z3467⟩,⟨⟨(R u15 Z621 15),Z4867,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1545,(R (R Z6748 u18 18) u82 82),Z1545,Z1545⟩,(R u124 Z2681 124),Z3725⟩⟩,⟨⟨⟨Z152,Z4062,Z152,Z152⟩,⟨Z922,(R Z5070 u84 84),Z922,Z922⟩,⟨Z1920,(R (R Z7187 u18 18) u82 82),Z1920,Z1920⟩,(R u124 Z3006 124)⟩,⟨⟨Z300,(R Z4260 u86 86),Z300,Z300⟩,⟨Z1265,(R Z5257 u84 84),Z1265,Z1265⟩,⟨(R u44 Z2198 44),Z7333,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z497,Z4612,Z497,Z497⟩,⟨(R u96 Z1426 96),Z5531,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u113 Z2528 113),Z3543⟩,⟨⟨Z679,(R Z4924 u84 84),Z679,Z679⟩,⟨(R Z1733 u42 42),Z6825,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R Z2750 u118 118),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z711,Z4956,Z711,Z711⟩,⟨Z1799,(R (R Z6916 u18 18) u82 82),Z1799,Z1799⟩,(R u127 Z2834 127)⟩,⟨⟨(R Z192 u84 84),(R Z4124 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1046,Z5112,Z1046,Z1046⟩,⟨(R Z1975 u118 118),(R (R Z7227 u18 18) u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u124 Z3112 124)⟩,⟨⟨(R Z375 u40 40),Z4318,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1318,(R Z5317 u86 86),Z1318,Z1318⟩,⟨Z2327,Z7704,Z2327,Z2327⟩,Z3341⟩,⟨⟨(R u79 Z545 79),Z4750,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1491,Z5614,Z1491,Z1491⟩,(R u113 Z2575 113),Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z735 15),Z4993,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1833 44),Z7010,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u49 Z2921 49)⟩,⟨⟨Z244,Z4168,Z244,Z244⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5193 u84 84) u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2108 u42 42),(R (R Z7248 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z421 1),Z4412,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,(R Z5349 u86 86),Z1356,Z1356⟩,Z2358,Z3434⟩,⟨⟨Z599,(R Z4798 u86 86),Z599,Z599⟩,⟨Z1518,Z5791,Z1518,Z1518⟩,(R u113 Z2635 113),Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z5044,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,(R (R Z7121 u40 40) u104 104),Z1893,Z1893⟩,(R (R Z2988 u42 42) u60 60)⟩,⟨⟨Z277,(R Z4224 u84 84),Z277,Z277⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5226 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2182 106),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3222⟩,⟨⟨Z471,Z4504,Z471,Z471⟩,⟨(R Z1392 u95 95),(R Z5411 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3512⟩,⟨⟨(R u15 Z634 15),Z4875,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z6753 u18 18) u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R Z2696 u84 84),Z3733⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,⟨Z960,(R Z5075 u86 86),Z960,Z960⟩,⟨(R u54 Z1930 54),(R (R Z7193 u18 18) u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3018⟩,⟨⟨(R u15 Z309 15),(R Z4268 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R Z5272 u84 84),Z1285,Z1285⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7470 u40 40) u104 104),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u106 Z501 106),Z4648,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5548,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,(R u113 Z2532 113),Z3559⟩,⟨⟨Z691,(R Z4929 u84 84),Z691,Z691⟩,⟨(R Z1737 u42 42),(R (R Z6865 u40 40) u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u54 Z2766 54),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z715,Z4965,Z715,Z715⟩,⟨Z1810,(R (R Z6975 u40 40) u104 104),Z1810,Z1810⟩,(R u127 Z2846 127)⟩,⟨⟨(R u1 Z201 1),(R Z4128 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,Z5128,Z1064,Z1064⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z7232 u18 18) u82 82),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R (R u124 (R Z3122 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4348,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1326,(R Z5327 u86 86),Z1326,Z1326⟩,⟨Z2331,(R (R Z7714 u40 40) u104 104),Z2331,Z2331⟩,Z3378⟩,⟨⟨(R u79 Z556 79),Z4759,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1495 u95 95),Z5669,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2597 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z744 79),Z5012,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R (R Z7038 u18 18) u82 82),Z1848,Z1848⟩,(R u113 Z2940 113)⟩,⟨⟨Z259,Z4188,Z259,Z259⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5198 u84 84) u86 86),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u106 Z2115 106),(R (R Z7253 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3175⟩,⟨⟨(R u65 Z434 65),Z4420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1366 u31 31),(R Z5360 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2368,Z3454⟩,⟨⟨Z608,Z4817,Z608,Z608⟩,⟨(R u96 Z1527 96),(R (R Z6714 u18 18) u82 82),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2654,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5057 u84 84) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1900,(R (R Z7176 u18 18) u82 82),Z1900,Z1900⟩,(R u124 Z2992 124)⟩,⟨⟨Z288,(R Z4242 u84 84),Z288,Z288⟩,⟨Z1235,(R Z5232 u84 84),Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7287 u18 18) u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R (R Z3227 u118 118) u128 128)⟩,⟨⟨(R Z483 u42 42),Z4568,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1397,Z5430,Z1397,Z1397⟩,(R u49 Z2514 49),Z3524⟩,⟨⟨(R u79 Z648 79),Z4907,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6760 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2712 49),Z3741⟩⟩,⟨⟨⟨Z165,Z4086,Z165,Z165⟩,⟨(R Z966 u84 84),(R Z5080 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u54 Z1934 54),(R (R Z7199 u18 18) u82 82),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R u79 Z334 79),(R Z4282 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1289,(R Z5279 u84 84),Z1289,Z1289⟩,⟨(R u48 (R u44 Z2247 44) 48),(R (R Z7636 u40 40) u104 104),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,Z3319⟩,⟨⟨Z506,Z4700,Z506,Z506⟩,⟨Z1452,Z5554,Z1452,Z1452⟩,(R u113 Z2536 113),Z3572⟩,⟨⟨Z695,(R Z4936 u84 84),Z695,Z695⟩,⟨(R u106 Z1753 106),(R (R Z6894 u40 40) u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u54 Z2772 54),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z704,(R Z4942 u86 86),Z704,Z704⟩,⟨Z1783,(R (R Z6906 u18 18) u82 82),Z1783,Z1783⟩,(R u54 Z2778 54)⟩,⟨⟨Z180,Z4104,Z180,Z180⟩,⟨Z980,Z5088,Z980,Z980⟩,⟨Z1957,(R (R Z7218 u18 18) u82 82),Z1957,Z1957⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z344 79),(R Z4296 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R Z5291 u84 84),Z1298,Z1298⟩,⟨Z2295,(R (R Z7672 u40 40) u104 104),Z2295,Z2295⟩,Z3324⟩,⟨⟨(R u15 Z519 15),(R Z4735 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,Z5565,Z1478,Z1478⟩,(R u49 Z2543 49),Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z720,Z4978,Z720,Z720⟩,⟨Z1817,(R (R Z6994 u40 40) u104 104),Z1817,Z1817⟩,Z2855⟩,⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),Z5156,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7239 u18 18) u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u88 Z393 88),Z4374,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1336 u82 82),(R Z5334 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2344 u111 111),Z7742,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3397⟩,⟨⟨Z579,(R Z4783 u84 84),Z579,Z579⟩,⟨Z1505,Z5765,Z1505,Z1505⟩,(R u113 Z2621 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z759 15),Z5021,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2953 113)⟩,⟨⟨Z267,(R Z4194 u84 84),Z267,Z267⟩,⟨(R u88 Z1161 88),(R (R Z5205 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2169 106),(R (R Z7259 u18 18) u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u54 Z3195 54)⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R Z5381 u86 86),Z1376,Z1376⟩,Z2383,Z3462⟩,⟨⟨(R Z616 u108 108),Z4825,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1538 96),Z6728,(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R Z2672 u60 60),Z3701⟩⟩,⟨⟨⟨Z141,(R Z4054 u84 84),Z141,Z141⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5064 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R (R Z7182 u18 18) u82 82),Z1911,Z1911⟩,(R u124 (R u106 Z3003 106) 124)⟩,⟨⟨(R Z297 u86 86),(R Z4257 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1259,(R Z5246 u84 84),Z1259,Z1259⟩,⟨(R u44 Z2192 44),Z7321,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u106 Z489 106),Z4592,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5518,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u113 Z2525 113),Z3538⟩,⟨⟨(R u79 Z660 79),(R (R Z4921 u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6767,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2743 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z708,(R Z4947 u86 86),Z708,Z708⟩,⟨Z1796,(R (R Z6911 u18 18) u82 82),Z1796,Z1796⟩,(R u63 Z2815 63)⟩,⟨⟨Z189,Z4118,Z189,Z189⟩,⟨Z1023,Z5106,Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R (R Z7223 u18 18) u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 Z3099 124)⟩,⟨⟨Z354,(R Z4312 u86 86),Z354,Z354⟩,⟨Z1307,(R Z5306 u84 84),Z1307,Z1307⟩,⟨(R Z2318 u47 47),Z7693,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3328⟩,⟨⟨(R u79 Z539 79),Z4742,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,Z5578,Z1482,Z1482⟩,(R u49 Z2549 49),Z3593⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u15 Z726 15),Z4988,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1826 44),(R (R Z7002 u40 40) u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u54 Z1085 54),Z5162,(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R Z2029 u111 111),(R (R Z7244 u18 18) u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z411 1),Z4400,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,(R Z5342 u86 86),Z1341,Z1341⟩,⟨(R u48 Z2350 48),(R (R Z7829 u40 40) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3418⟩,⟨⟨Z586,(R Z4791 u86 86),Z586,Z586⟩,⟨Z1509,Z5780,Z1509,Z1509⟩,(R u113 Z2632 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5028,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1871,Z7057,Z1871,Z1871⟩,Z2961⟩,⟨⟨Z272,(R Z4214 u84 84),Z272,Z272⟩,⟨Z1168,(R Z5219 u84 84),Z1168,Z1168⟩,⟨(R u106 Z2179 106),(R (R Z7266 u18 18) u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3209⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨(R Z1388 u95 95),(R Z5405 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u106 Z2393 106),Z3498⟩,⟨⟨(R u15 Z622 15),Z4870,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u86 86),(R (R Z6749 u18 18) u82 82),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u124 Z2684 124),Z3726⟩⟩,⟨⟨⟨Z153,Z4064,Z153,Z153⟩,⟨Z938,(R Z5072 u84 84),Z938,Z938⟩,⟨Z1922,(R (R Z7190 u18 18) u82 82),Z1922,Z1922⟩,(R u124 (R u106 Z3007 106) 124)⟩,⟨⟨(R u15 Z302 15),(R Z4262 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,(R Z5268 u84 84),Z1280,Z1280⟩,⟨Z2230,Z7342,Z2230,Z2230⟩,(R u127 Z3257 127)⟩,⟨⟨(R u106 Z498 106),Z4620,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5542,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,(R u113 Z2529 113),Z3553⟩,⟨⟨Z688,(R Z4925 u84 84),Z688,Z688⟩,⟨(R Z1734 u42 42),Z6829,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u54 Z2755 54),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z712,Z4957,Z712,Z712⟩,⟨Z1800,Z6919,Z1800,Z1800⟩,(R u127 Z2837 127)⟩,⟨⟨(R Z193 u84 84),(R Z4125 u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1048,Z5114,Z1048,Z1048⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7228 u18 18) u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R u124 (R Z3118 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4322,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1320,(R Z5318 u86 86),Z1320,Z1320⟩,⟨Z2328,Z7706,Z2328,Z2328⟩,Z3352⟩,⟨⟨(R u79 Z550 79),(R Z4751 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,Z5616,Z1492,Z1492⟩,(R (R Z2593 u82 82) u118 118),Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4994,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1834,Z7012,Z1834,Z1834⟩,(R u49 Z2926 49)⟩,⟨⟨Z247,Z4178,Z247,Z247⟩,⟨Z1129,(R (R Z5194 u84 84) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2110 106),(R (R Z7249 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z424 1),Z4417,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1357,(R Z5351 u86 86),Z1357,Z1357⟩,(R u48 Z2362 48),Z3436⟩,⟨⟨Z602,Z4799,Z602,Z602⟩,⟨Z1519,Z5793,Z1519,Z1519⟩,(R u113 Z2636 113),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5048,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1894,(R (R Z7154 u40 40) u104 104),Z1894,Z1894⟩,(R (R Z2989 u42 42) u60 60)⟩,⟨⟨Z282,(R Z4230 u84 84),Z282,Z282⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5227 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R (R Z3224 u118 118) u128 128)⟩,⟨⟨Z480,Z4510,Z480,Z480⟩,⟨(R Z1393 u95 95),(R Z5416 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u49 Z2509 49),Z3517⟩,⟨⟨(R u79 Z645 79),Z4897,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z6754 u18 18) u82 82),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2700,Z3735⟩⟩,⟨⟨⟨Z160,Z4074,Z160,Z160⟩,⟨Z961,(R Z5076 u86 86),Z961,Z961⟩,⟨Z1931,(R (R Z7194 u18 18) u82 82),Z1931,Z1931⟩,(R u63 Z3036 63)⟩,⟨⟨(R u15 Z320 15),(R Z4274 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1286,(R Z5274 u84 84),Z1286,Z1286⟩,⟨(R (R Z2238 u108 108) u111 111),Z7568,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u106 Z503 106),Z4676,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u124 Z1436 124),Z5550,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u113 Z2533 113),Z3560⟩,⟨⟨Z692,(R Z4931 u84 84),Z692,Z692⟩,⟨(R u106 Z1749 106),(R (R Z6866 u40 40) u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u54 Z2767 54),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z716,Z4969,Z716,Z716⟩,⟨Z1812,(R (R Z6985 u40 40) u104 104),Z1812,Z1812⟩,(R u127 Z2847 127)⟩,⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1065,Z5148,Z1065,Z1065⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7234 u18 18) u82 82),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨(R u88 Z382 88),Z4350,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1327,(R Z5328 u86 86),Z1327,Z1327⟩,⟨Z2340,(R (R Z7715 u40 40) u104 104),Z2340,Z2340⟩,Z3380⟩,⟨⟨(R u79 Z557 79),(R (R Z4768 u84 84) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1496 u95 95),Z5671,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2598 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z747 79),Z5013,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,(R (R Z7040 u18 18) u82 82),Z1854,Z1854⟩,(R u113 Z2943 113)⟩,⟨⟨Z260,(R (R Z4189 u84 84) u86 86),Z260,Z260⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5199 u84 84) u86 86),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2116 106),(R (R Z7254 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3177⟩,⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z5373 u86 86),Z1369,Z1369⟩,(R u106 Z2379 106),Z3455⟩,⟨⟨Z612,Z4818,Z612,Z612⟩,⟨(R u96 Z1529 96),Z6719,(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2660,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5058 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,(R (R Z7177 u18 18) u82 82),Z1901,Z1901⟩,(R u124 (R u106 Z2994 106) 124)⟩,⟨⟨Z291,(R Z4244 u84 84),Z291,Z291⟩,⟨Z1236,(R Z5234 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2187 106),(R (R Z7289 u18 18) u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3229 u118 118) u128 128)⟩,⟨⟨(R Z484 u42 42),Z4577,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1402,Z5470,Z1402,Z1402⟩,(R u49 Z2515 49),Z3525⟩,⟨⟨(R u79 Z656 79),Z4912,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6761 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2717 49),Z3756⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,⟨(R Z967 u84 84),(R Z5082 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u54 Z1941 54),(R (R Z7201 u18 18) u82 82),(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨(R u79 Z335 79),(R Z4284 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R Z5280 u84 84),Z1291,Z1291⟩,⟨(R u48 (R u44 Z2249 44) 48),Z7643,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3320⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨Z1465,Z5556,Z1465,Z1465⟩,(R u113 Z2537 113),Z3575⟩,⟨⟨Z696,(R Z4937 u86 86),Z696,Z696⟩,⟨(R u106 Z1755 106),(R (R Z6901 u18 18) u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u54 Z2773 54),Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27745 ok27745)
