import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s25290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819750800632234030) (lf 990900775847395398) (lf 57349)) (node (lf 127005875364007) (lf 100059182432284) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 909832137485139980) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105583) (lf 1044912086343680012) (lf 2105583) (lf 2105583))) (node (node (lf 110511187370119) (lf 918844286085726280) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538930286643) (lf 8264979110216524578862) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072629275) (lf 1004423674323501094) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408159) (lf 8560181044298291658772) (lf 3408159) (lf 3408159))) (node (node (lf 10805715081) (lf 783705508053106704) (lf 10805715081) (lf 10805715081)) (node (lf 516155) (lf 1080983764853276724) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1004418178778546244) (lf 7315693605) (lf 7315693605)) (node (lf 3195219) (lf 1044950569250865188) (lf 3195219) (lf 3195219))) (node (node (lf 51129505521685) (lf 864774695634239512) (lf 51129505521685) (lf 51129505521685)) (node (lf 48933166948361) (lf 8265069198701746569292) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040714415) (lf 765686707202113544) (lf 16040714415) (lf 16040714415)) (node (lf 107212047810576) (lf 129754318340146) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 1597579) (lf 107214866432052) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 100063611633692) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512451469747699730) (lf 1004406080929234964) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8658034785) (lf 8707754992490189996044) (lf 8658034785) (lf 8658034785))) (node (node (lf 11476787339) (lf 981897981551394894) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 8265105211006091182126) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839366271999406604316) (lf 1004423674591936554) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3457325) (lf 945847186716147748) (lf 3457325) (lf 3457325))) (node (node (lf 15944596496403) (lf 819734305072136208) (lf 15944596496403) (lf 15944596496403)) (node (lf 1597507) (lf 918834387595395126) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 13556768842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178845) (lf 882796790993584166) (lf 3178845) (lf 3178845))) (node (node (lf 1319067) (lf 7527109335172172431384) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 1080987063925211232) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 108860778528776) (lf 7986896947) (lf 7986896947)) (node (lf 1080971122617221136) (lf 111056580591672) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 13221568645) (lf 918841538581725238) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265865875468) (lf 109959216431132) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 120960373522580) (lf 105015977410596) (lf 120960373522580) (lf 120960373522580)) (node (lf 3318163) (lf 81367618846740) (lf 3318163) (lf 3318163))) (node (node (lf 918813498284261508) (lf 123156242038880) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524816023577) (lf 927843783054671924) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 105015977410616) (lf 1827035) (lf 1827035)) (node (lf 3375425) (lf 97862440861732) (lf 3375425) (lf 3375425))) (node (node (lf 12282159251) (lf 918813496874467344) (lf 12282159251) (lf 12282159251)) (node (lf 13490495621) (lf 7527172407557188288576) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 15838576735) (lf 16040960235) (lf 16040960235)) (node (lf 3211625) (lf 882798990016839722) (lf 3211625) (lf 3211625))) (node (node (lf 2214830105) (lf 7896107267041817853976) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 882810539452432392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872528070710259286072) (lf 747674506507878412) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 918823944382414872) (lf 111063291478076) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 11208417415) (lf 1080966176089964602) (lf 11208417415) (lf 11208417415)) (node (lf 16174669969) (lf 131949449314332) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769431) (lf 120959097602084) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522833) (lf 8560090972305744085012) (lf 3522833) (lf 3522833))) (node (node (lf 13892706443) (lf 684626316250775568) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150619963546) (lf 981894675969933364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3293511) (lf 1062952873400696868) (lf 3293511) (lf 3293511))) (node (node (lf 720660063086346376) (lf 1008889885857382424) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023109831) (lf 8043699260418551283784) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 7231790284410349322248) (lf 15906726093) (lf 15906726093)) (node (lf 3187075) (lf 8707908131370195288106) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453030032) (lf 963853891194765336) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 121509793849541) (lf 1062954524547579912) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105565) (lf 765688906225369100) (lf 2105565) (lf 2105565)) (node (lf 102265520603164) (lf 13154058308) (lf 102265520603164) (lf 102265520603164))))) (node (node (node (node (lf 155655) (lf 878307492130979886) (lf 129755928952906) (lf 155655)) (node (lf 15637733513) (lf 112155286732828) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339913230) (lf 14966423564) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2056431) (lf 7748479264659274694668) (lf 2056431) (lf 2056431))) (node (node (lf 10268844169) (lf 963880284506996808) (lf 10268844169) (lf 10268844169)) (node (lf 33538661834773) (lf 8265006131814288850990) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 105014769418282) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522847) (lf 129752305074196) (lf 3522847) (lf 3522847))) (node (node (lf 5570207763) (lf 900799095143563280) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 131949449314356) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1044942878508122180) (lf 7047274567) (lf 7047274567)) (node (lf 3342675) (lf 6567806593440074252326) (lf 3342675) (lf 3342675))) (node (node (lf 51131384569869) (lf 963853888912785432) (lf 51131384569869) (lf 51131384569869)) (node (lf 128106595147973) (lf 8265123241897275113548) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323242088) (lf 8707628889501600137224) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 878304191582781456) (lf 891816085010481208) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 1089541) (lf 109964249595956) (lf 1089541) (lf 1089541)) (node (lf 2885984269) (lf 1008908577555300380) (lf 2885984269) (lf 2885984269)) (node (lf 14698569875) (lf 9932890132) (lf 14698569875) (lf 14698569875)) (node (lf 8657838145) (lf 9395961868) (lf 8657838145) (lf 8657838145))) (node (node (lf 13624500363) (lf 113262784872526) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161174) (lf 981880384332185646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810651) (lf 122607492333618) (lf 1810651) (lf 1810651)) (node (lf 3162419) (lf 1062940778772611108) (lf 3162419) (lf 3162419))) (node (node (lf 10182836929063844724740) (lf 7379562399781945344016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 680003) (lf 1008906380142968886) (lf 680003) (lf 680003)) (node (lf 62129454227529) (lf 1062972121162809418) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375457) (lf 7305757421183091310630) (lf 3375457) (lf 3375457))) (node (node (lf 1826977) (lf 8855274908481676066840) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 14965997631) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13651140118578511626290) (lf 127552476479496) (lf 13651140118578511626290) (lf 13651140118578511626290)) (node (lf 89620398440472) (lf 15570108472) (lf 89620398440472) (lf 89620398440472)))) (node (node (node (lf 1105927) (lf 1008913531129298998) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1008918473160097820) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 108864469516324) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 945837291111481364) (lf 3211529) (lf 3211529))) (node (node (lf 112159850864772) (lf 6420151563962208682000) (lf 112159850864772) (lf 112159850864772)) (node (lf 33539064487979) (lf 102262634922036) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800609) (lf 122608834625592) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506497) (lf 107756703383588) (lf 3506497) (lf 3506497))) (node (node (lf 14429905047) (lf 981863891657768976) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 8265042170506912530496) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 1062972121699680338) (lf 16040943819) (lf 16040943819)) (node (lf 3441009) (lf 1062942977796014122) (lf 3441009) (lf 3441009))) (node (node (lf 2214797329) (lf 900803496411463704) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 1004411577682149384) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255135803) (lf 882782497342259212) (lf 8255135803) (lf 8255135803)) (node (lf 963877532842246168) (lf 120958896275516) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 13745036271623) (lf 900827140743299136) (lf 13745036271623) (lf 13745036271623)) (node (lf 16174817425) (lf 918829986595897390) (lf 16174817425) (lf 16174817425)) (node (lf 66526426882073) (lf 129757338239012) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326229) (lf 9932570644) (lf 3326229) (lf 3326229))) (node (node (lf 7600842263877932630150) (lf 864770297587531792) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222026781) (lf 981896874993221684) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 12819333180) (lf 942187) (lf 942187)) (node (lf 3195211) (lf 945863679390810148) (lf 3195211) (lf 3195211))) (node (node (lf 87971199107208) (lf 6715398552731947221016) (lf 87971199107208) (lf 87971199107208)) (node (lf 7896134315035445444742) (lf 8265069196502723313736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 8707529810309797806088) (lf 7584211051) (lf 7584211051)) (node (lf 3383707) (lf 11945836594) (lf 3383707) (lf 3383707))) (node (node (lf 417827) (lf 1008889887468552216) (lf 417827) (lf 417827)) (node (lf 130305886871693) (lf 122604942032908) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941693) (lf 93467883945996) (lf 1941693) (lf 1941693)) (node (lf 109964249595932) (lf 945863679793578052) (lf 109964249595932) (lf 109964249595932))))) (node (node (node (node (lf 1204357) (lf 963877534318641198) (lf 14764703832) (lf 1204357)) (node (lf 3959808043) (lf 123151745187868) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998018190) (lf 1044940126306500620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023647) (lf 8707709956493916209164) (lf 2023647) (lf 2023647))) (node (node (lf 7379382255801213173892) (lf 109964249989192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638464533) (lf 7896107279136445759534) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 891817740988891178) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309861) (lf 8707908119275567382548) (lf 3309861) (lf 3309861))) (node (node (lf 12013707411) (lf 981863889644191760) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568160) (lf 8265006136212335362102) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 14966898758) (lf 16577798375) (lf 16577798375)) (node (lf 3178841) (lf 801731996895559718) (lf 3178841) (lf 3178841))) (node (node (lf 85837127663781805736280076) (lf 7084369463003828371480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556839325892) (lf 1008918474770874444) (lf 127556839325892) (lf 127556839325892)) (node (lf 1657395039200706664) (lf 8707664918298619166728) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 918823943845543952) (lf 103359999082552) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1409392645) (lf 119859854393396) (lf 1409392645) (lf 1409392645)) (node (lf 7315218445) (lf 1008911876090232860) (lf 7315218445) (lf 7315218445)) (node (lf 14832787605) (lf 1062972117538930708) (lf 14832787605) (lf 14832787605)) (node (lf 17248952545) (lf 8707809035685718540300) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946296333) (lf 1080981571400237142) (lf 1946296333) (lf 1946296333)) (node (lf 31339772813337) (lf 837769590141796404) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 1004411580500721714) (lf 15101305037) (lf 15101305037)) (node (lf 3506487) (lf 891806189405683748) (lf 3506487) (lf 3506487))) (node (node (lf 83572884127876) (lf 7527172381168909221904) (lf 83572884127876) (lf 83572884127876)) (node (lf 1728707) (lf 8855337977568157040698) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 778328) (lf 16175145191) (lf 16175145191)) (node (lf 3490145) (lf 11140792358) (lf 3490145) (lf 3490145))) (node (node (lf 1826971) (lf 7600923333064909127704) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 1004384089891045384) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577781975) (lf 1062924286098604040) (lf 16577781975) (lf 16577781975)) (node (lf 107212584681496) (lf 7305793462074738245692) (lf 107212584681496) (lf 107212584681496)))) (node (node (node (lf 4764803079) (lf 900827140340645946) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 1008919572671741980) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164807) (lf 516132) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326217) (lf 6567788569145960087572) (lf 3326217) (lf 3326217))) (node (node (lf 3154255887) (lf 7084234350616960499728) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648939) (lf 963875879145439284) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1826872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195205) (lf 120952453529636) (lf 3195205) (lf 3195205))) (node (node (lf 48929945329673) (lf 783709901133414424) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 8043699256020504772672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 129757338239064) (lf 15772246187) (lf 15772246187)) (node (lf 3539313) (lf 107763548586026) (lf 3539313) (lf 3539313))) (node (node (lf 6509830161) (lf 8265060162915189489688) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 14966390792) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250203) (lf 945832893064970252) (lf 16846250203) (lf 16846250203)) (node (lf 1080947480969109528) (lf 1062952873400926268) (lf 1080947480969109528) (lf 1080947480969109528)))) (node (node (node (lf 79791760533807327459983364) (lf 927848738507571264) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 63225878454323) (lf 1008901980485484590) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426767385) (lf 1004410480183771174) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 7305757411287486660628) (lf 3490073) (lf 3490073))) (node (node (lf 1224996691971784716) (lf 1008885487810871312) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362575925) (lf 981897974504865844) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1004423675799896124) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 13288128548) (lf 3391821) (lf 3391821))) (node (node (lf 6107144219) (lf 7527055291976643887128) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 8855401035659521736776) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 74770549080072) (lf 7449731119) (lf 7449731119)) (node (lf 3539327) (lf 103366038880306) (lf 3539327) (lf 3539327))) (node (node (lf 3557072901) (lf 837765192095219740) (lf 3557072901) (lf 3557072901)) (node (lf 130306960629901) (lf 860285394758287372) (lf 130306960629901) (lf 130306960629901)) (node (lf 1056891) (lf 801717703244398604) (lf 1056891) (lf 1056891)) (node (lf 117660831105052) (lf 8707854102468317904964) (lf 117660831105052) (lf 117660831105052))))) (node (node (node (node (lf 1204359) (lf 1008913530592428078) (lf 129757942218856) (lf 1204359)) (node (lf 129204361715851) (lf 900819985864507420) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 122605478903828) (lf 50033618214931) (lf 50033618214931)) (node (lf 1827007) (lf 7748515293456293724172) (lf 1827007) (lf 1827007))) (node (node (lf 9597722763) (lf 1008918479804039244) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 900815591039369262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 12819185706) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326247) (lf 882796790993436708) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 7084369458605781860368) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705568800) (lf 8855337975369133785142) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 1044943978019749958) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 97867675353126) (lf 3391835) (lf 3391835))) (node (node (lf 221207) (lf 8264961083723387158552) (lf 221207) (lf 221207)) (node (lf 127556839325832) (lf 981902374564741206) (lf 127556839325832) (lf 127556839325832)) (node (lf 17248952557) (lf 103363220307976) (lf 17248952557) (lf 17248952557)) (node (lf 981891930814890000) (lf 107758045659192) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 4630683653) (lf 8053612596) (lf 4630683653) (lf 4630683653)) (node (lf 7315365901) (lf 963880277192015900) (lf 7315365901) (lf 7315365901)) (node (lf 1810629) (lf 105015306240036) (lf 1810629) (lf 1810629)) (node (lf 3219847) (lf 8707854071681992327180) (lf 3219847) (lf 3219847))) (node (node (lf 81000833945388945089052676) (lf 1080983768276009050) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136281) (lf 1080963973643681844) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 945860937054306354) (lf 778331) (lf 778331)) (node (lf 3391803) (lf 97860293378084) (lf 3391803) (lf 3391803))) (node (node (lf 10268893331) (lf 8855337954478412857360) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 918836586618650682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 15570821224) (lf 1925227) (lf 1925227)) (node (lf 3228003) (lf 6936777505910978658346) (lf 3228003) (lf 3228003))) (node (node (lf 1564815) (lf 8855301930079440338968) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 860280996443275272) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528440295513) (lf 81373255860236) (lf 66528440295513) (lf 66528440295513)) (node (lf 864780748853870616) (lf 8707746011679214305340) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 11208302727) (lf 963872585778118714) (lf 11208302727) (lf 11208302727)) (node (lf 1581231) (lf 1008926169741606940) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951382) (lf 115461539381284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3375377) (lf 8707628896098669903892) (lf 3375377) (lf 3375377))) (node (node (lf 5301723143) (lf 7895891089861657165840) (lf 5301723143) (lf 5301723143)) (node (lf 102816351084699) (lf 105561169854516) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 122610311200824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162439) (lf 12616957988) (lf 3162439) (lf 3162439))) (node (node (lf 84628054252200188107210772) (lf 864774695634042904) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127007486189767) (lf 8265105220901695832128) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 6272523563778688778248) (lf 7315742797) (lf 7315742797)) (node (lf 3424633) (lf 120957688315946) (lf 3424633) (lf 3424633))) (node (node (lf 15100813465) (lf 927825094175735832) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468941) (lf 74773166751752) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056413) (lf 6272640659568023879692) (lf 2056413) (lf 2056413)) (node (lf 95668450738204) (lf 8707755023276515573828) (lf 95668450738204) (lf 95668450738204)))) (node (node (node (lf 9740205143287027277828) (lf 1008913531800387648) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102266796662946) (lf 8043600166933097791534) (lf 102266796662946) (lf 102266796662946)) (node (lf 51133398278219) (lf 11140849702) (lf 51133398278219) (lf 51133398278219)) (node (lf 3473693) (lf 107762072190996) (lf 3473693) (lf 3473693))) (node (node (lf 9731956873) (lf 7379481334988652527632) (lf 9731956873) (lf 9731956873)) (node (lf 12953559227) (lf 981902372551442484) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 720932) (lf 3457359) (lf 3457359))) (node (node (lf 12550627467) (lf 8855220865286147522584) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745223) (lf 8855446071655795523656) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943823) (lf 945830694041714696) (lf 16040943823) (lf 16040943823)) (node (lf 107212047613968) (lf 8707746006181656166450) (lf 107212047613968) (lf 107212047613968))) (node (node (lf 10847144912192639614982) (lf 963865983540641820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097464460) (lf 1004406080392364044) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974959) (lf 846753699786588172) (lf 974959) (lf 974959)) (node (lf 131952334995484) (lf 13288276038) (lf 131952334995484) (lf 131952334995484)))))) (node (node (node (node (node (lf 90117) (lf 837765199141748782) (lf 13556711498) (lf 90117)) (node (lf 8486322024707295297670) (lf 102258474123292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339946054) (lf 1004413776973873164) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105567) (lf 1062926485121597452) (lf 2105567) (lf 2105567))) (node (node (lf 13490004103) (lf 918844288233209928) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579237) (lf 8855274920576303972398) (lf 31339638579237) (lf 31339638579237)) (node (lf 104575551798932480008470554) (lf 1062972118746890278) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3440927) (lf 9932832788) (lf 3440927) (lf 3440927))) (node (node (lf 720655664502898824) (lf 819734300642934800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516151) (lf 119854821228596) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 107758515585092) (lf 6778560549) (lf 6778560549)) (node (lf 3227987) (lf 127550328864804) (lf 3227987) (lf 3227987))) (node (node (lf 33537050976269) (lf 900803493190074392) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 8043744298613848326220) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855513644349823500462) (lf 7231889363602151653384) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 819744752043212816) (lf 1062947375842787378) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1335443) (lf 105557411659811) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 864793387331960860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668770955282) (lf 1004410478975811604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658034753) (lf 111060070252556) (lf 8658034753) (lf 8658034753))) (node (node (lf 13624270987) (lf 1008919577168183374) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 8855401021365870575662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567303803656044572) (lf 1044940128319766570) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3359023) (lf 91265370996772) (lf 3359023) (lf 3359023))) (node (node (lf 15944596496389) (lf 7379535378184181071888) (lf 15944596496389) (lf 15944596496389)) (node (lf 565315) (lf 927841586850152502) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 14966931530) (lf 1908841) (lf 1908841)) (node (lf 3244381) (lf 11140530214) (lf 3244381) (lf 3244381))) (node (node (lf 1319063) (lf 7896044216647034552344) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 122604942254092) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332435) (lf 111059801817096) (lf 8255332435) (lf 8255332435)) (node (lf 79172890550288) (lf 14093533240) (lf 79172890550288) (lf 79172890550288)))) (node (node (node (lf 10000375941) (lf 927848737836482614) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 927853678659469340) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 122608163455012) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 882786895388770324) (lf 3326211) (lf 3326211))) (node (node (lf 918813498284261508) (lf 123158389522528) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511308765289750364184) (lf 981886979388424244) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827031) (lf 122608163455032) (lf 1827031) (lf 1827031)) (node (lf 3408193) (lf 1044932977064558628) (lf 3408193) (lf 3408193))) (node (node (lf 14429642899) (lf 927820696129224720) (lf 14429642899) (lf 14429642899)) (node (lf 13758931077) (lf 7600959383852160712768) (lf 13758931077) (lf 13758931077)) (node (lf 16846266603) (lf 15839518828) (lf 16846266603) (lf 16846266603)) (node (lf 3309929) (lf 11408965674) (lf 3309929) (lf 3309929))) (node (node (lf 2214830097) (lf 8043681219631762702360) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 882780300131205128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13872496543862660726840) (lf 765688905285795852) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 918841536568459288) (lf 7748542341442337062972) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 13355901063) (lf 102265521111098) (lf 13355901063) (lf 13355901063)) (node (lf 1581201) (lf 819750793317351470) (lf 1581201) (lf 1581201)) (node (lf 53332287348761) (lf 122610311200804) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 8707664924895688933396) (lf 3178773) (lf 3178773))) (node (node (lf 11745222791) (lf 783705503086903312) (lf 11745222791) (lf 11745222791)) (node (lf 9224227823600260169882) (lf 1008916274136809524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 891817742196850748) (lf 942181) (lf 942181)) (node (lf 3342663) (lf 891820483057057828) (lf 3342663) (lf 3342663))) (node (node (lf 720660063086346376) (lf 1080947480969052184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127007486173319) (lf 8265060189303468556360) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175177933) (lf 81372987424776) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 846774590507515954) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 8855419023669752184856) (lf 303139) (lf 303139)) (node (lf 130305886871749) (lf 860268902083624972) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105533) (lf 6936741460621285212172) (lf 2105533) (lf 2105533)) (node (lf 107214866432028) (lf 120959433146436) (lf 107214866432028) (lf 107214866432028))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827139535339566) (lf 8707809069770579001418) (lf 77978150488493595035746308)) (node (lf 1908873) (lf 113254932578332) (lf 1908873) (lf 1908873)) (node (lf 1071978770998051014) (lf 1004418175020449804) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056415) (lf 846753701665669132) (lf 2056415) (lf 2056415))) (node (node (lf 110511187435657) (lf 981894683016511560) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140480991253) (lf 864786794020339758) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 122606955462698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178789) (lf 990873288056700948) (lf 3178789) (lf 3178789))) (node (node (lf 5570453523) (lf 918813493921480720) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 7379562420672666271798) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1062972120760156228) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 765703199876530214) (lf 3359063) (lf 3359063))) (node (node (lf 85835946946058649289785356) (lf 1008889885857579032) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 110514274869385) (lf 8855419052257054507084) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662171752) (lf 801715504221143048) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 864780748316999696) (lf 909830483788398648) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 1409359877) (lf 112163272884276) (lf 1409359877) (lf 1409359877)) (node (lf 7315218469) (lf 102262634922012) (lf 7315218469) (lf 7315218469)) (node (lf 981902380672499858) (lf 14966489108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105585) (lf 120955675049996) (lf 2105585) (lf 2105585))) (node (node (lf 7453250302387237781643) (lf 981902379597906006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220062870) (lf 8855446057362144362542) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853197) (lf 860290894866645042) (lf 14832853197) (lf 14832853197)) (node (lf 3309875) (lf 93462246801444) (lf 3309875) (lf 3309875))) (node (node (lf 10182836931262867980292) (lf 7527136352371890192400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1614019) (lf 1080963974181027894) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 14093639762) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408225) (lf 8707709970787567370278) (lf 3408225) (lf 3408225))) (node (node (lf 1269911) (lf 837753101628162072) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 860264503768612872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543)) (node (lf 107212584484888) (lf 15838576696) (lf 107212584484888) (lf 107212584484888)))) (node (node (node (lf 1006706695) (lf 107214598504502) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 1080976068271767580) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 122608834625572) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 81369766330388) (lf 3227913) (lf 3227913))) (node (node (lf 1171471) (lf 684626311687372816) (lf 1171471) (lf 1171471)) (node (lf 94902964506261946789871642) (lf 900825483422728244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695256) (lf 122609103093816) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522881) (lf 111055640920100) (lf 3522881) (lf 3522881))) (node (node (lf 1253401) (lf 8855446040869469945872) (lf 1253401) (lf 1253401)) (node (lf 47834057990151) (lf 8855337980866691924032) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 122610311200856) (lf 16040943787) (lf 16040943787)) (node (lf 3457393) (lf 103365502009386) (lf 3457393) (lf 3457393))) (node (node (lf 4362346521) (lf 7600977376260437671960) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 909832137216704520) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056427) (lf 891789696731217932) (lf 2056427) (lf 2056427)) (node (lf 981891931351760920) (lf 127555966140476) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 13745036271621) (lf 918839888039215168) (lf 13745036271621) (lf 13745036271621)) (node (lf 131954281660560) (lf 927837185984856110) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769417) (lf 1004400584578973734) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375385) (lf 81369766494228) (lf 3375385) (lf 3375385))) (node (node (lf 1187857) (lf 900799095143366672) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 1008918473160097844) (lf 4094124085) (lf 4094124085)) (node (lf 106994141370981130044981282) (lf 12617244732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244363) (lf 107758045659172) (lf 3244363) (lf 3244363))) (node (node (lf 87971199090824) (lf 6862972505321892069400) (lf 87971199090824) (lf 87971199090824)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 747672307484622856) (lf 7584211047) (lf 7584211047)) (node (lf 3408255) (lf 1044932977064607794) (lf 3408255) (lf 3408255))) (node (node (lf 1368227) (lf 1080947481506611224) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 1004393985764278284) (lf 130306960629957) (lf 130306960629957)) (node (lf 1810621) (lf 7748398199865981878284) (lf 1810621) (lf 1810621)) (node (lf 112163272884252) (lf 8707809066472044118084) (lf 112163272884252) (lf 112163272884252))))) (node (node (node (node (lf 1335429) (lf 981880387217866798) (lf 15570108504) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 131948911951900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092016033906830) (lf 1044957718492545036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023615) (lf 7305793435686459179020) (lf 2023615) (lf 2023615))) (node (node (lf 1138699) (lf 927853684363739212) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 8043681231726390607918) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 1004411579963850794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326245) (lf 765703198936973348) (lf 3326245) (lf 3326245))) (node (node (lf 12013723795) (lf 1008885487811067920) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601592) (lf 8855301946572114755638) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 1004418178912763974) (lf 15638257863) (lf 15638257863)) (node (lf 3211609) (lf 6936777503711955402790) (lf 3211609) (lf 3211609))) (node (node (lf 270359) (lf 7379517368183718068248) (lf 270359) (lf 270359)) (node (lf 110514207752328) (lf 1080976068808933452) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194349) (lf 9127264264) (lf 16175194349) (lf 16175194349)) (node (lf 927831143100301328) (lf 990895278289027128) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 2483134469) (lf 123158389325876) (lf 2483134469) (lf 2483134469)) (node (lf 4093943821) (lf 105561169854492) (lf 4093943821) (lf 4093943821)) (node (lf 1728709) (lf 122606686879780) (lf 1728709) (lf 1728709)) (node (lf 17248821441) (lf 990868890010189836) (lf 17248821441) (lf 17248821441))) (node (node (lf 42333143965709) (lf 117658683899990) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136309) (lf 864791188308672564) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810637) (lf 1004413779524010034) (lf 1810637) (lf 1810637)) (node (lf 3211577) (lf 11408850980) (lf 3211577) (lf 3211577))) (node (node (lf 1237015) (lf 7896107262643771342864) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 900822188109135930) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1826904) (lf 15638257865) (lf 15638257865)) (node (lf 3514795) (lf 120957419880486) (lf 3514795) (lf 3514795))) (node (node (lf 1237135) (lf 7896071238244798824472) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 105012487553032) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781943) (lf 666609713080860684) (lf 16577781943) (lf 16577781943)) (node (lf 819744752580083736) (lf 107764756545596) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 4765048839) (lf 918836589504331834) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 981902372551442460) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 1564708) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 6567806583544469602324) (lf 3178765) (lf 3178765))) (node (node (lf 5301739535) (lf 7379382255796850196496) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648923) (lf 981890277923356724) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450662432) (lf 122609640030264) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3260741) (lf 127550328602660) (lf 3260741) (lf 3260741))) (node (node (lf 48932092846101) (lf 83566373601304) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 8265060184905422045248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1062972122370768988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424627) (lf 8707746001783609655338) (lf 3424627) (lf 3424627))) (node (node (lf 6510092321) (lf 8855355973274968883224) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468997) (lf 945860934235734024) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250171) (lf 76971719819276) (lf 16846250171) (lf 16846250171)) (node (lf 1080947480969371672) (lf 8707908141265799938108) (lf 1080947480969371672) (lf 1080947480969371672)))) (node (node (node (lf 9740205138888510980100) (lf 963877535526600768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225878437907) (lf 1080959575597154350) (lf 63225878437907) (lf 63225878437907)) (node (lf 12691900407449987498056) (lf 1004411579695415334) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3522841) (lf 103364025614356) (lf 3522841) (lf 3522841))) (node (node (lf 1224996691971784712) (lf 79172890492944) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738221977629) (lf 1008919572671742004) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 1062954528037240892) (lf 1925315) (lf 1925315)) (node (lf 3490125) (lf 1062958370958917668) (lf 3490125) (lf 3490125))) (node (node (lf 6107389979) (lf 7895990173451506008088) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 963880279473832008) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194347) (lf 882780298319003656) (lf 16175194347) (lf 16175194347)) (node (lf 107215269134371) (lf 8707709977384637136946) (lf 107215269134371) (lf 107215269134371))) (node (node (lf 10773348927598900822020) (lf 900815587817930780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970472097464516) (lf 1004400582834143244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1056887) (lf 6936777489418304241676) (lf 1056887) (lf 1056887)) (node (lf 119859854393372) (lf 8707908145663846449220) (lf 119859854393372) (lf 119859854393372))))) (node (node (node (node (lf 1597575) (lf 95668451344430) (lf 8707908153360427843666) (lf 1597575)) (node (lf 129205167022219) (lf 918834384642424860) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026183699) (lf 105013293023252) (lf 63228026183699) (lf 63228026183699)) (node (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403029131) (lf 112163273244748) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 8265060175009817395246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 11409285162) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326251) (lf 891803990382395428) (lf 3326251) (lf 3326251))) (node (node (lf 14161436819) (lf 7379517363785671557136) (lf 14161436819) (lf 14161436819)) (node (lf 12953559201) (lf 900819989085880374) (lf 12953559201) (lf 12953559201)) (node (lf 16577781959) (lf 1062958376529264710) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 7748434242956652068902) (lf 3473755) (lf 3473755))) (node (node (lf 221199) (lf 8855256894083166552088) (lf 221199) (lf 221199)) (node (lf 127556839309448) (lf 8855446079352376918102) (lf 127556839309448) (lf 127556839309448)) (node (lf 17248952553) (lf 7305793433487435923464) (lf 17248952553) (lf 17248952553)) (node (lf 1008895936393117712) (lf 1062957271447273528) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 4630814725) (lf 837769597188259894) (lf 4630814725) (lf 4630814725)) (node (lf 1351112876378849292) (lf 981894675969933340) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 14832672917) (lf 122607492284452) (lf 14832672917) (lf 14832672917)) (node (lf 3260675) (lf 8707908114877520871436) (lf 3260675) (lf 3260675))) (node (node (lf 112709673787531) (lf 119859854639194) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737953542169) (lf 100063611633716) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 3506491) (lf 846774590507466788) (lf 3506491) (lf 3506491))) (node (node (lf 10268893319) (lf 900799098364952592) (lf 10268893319) (lf 10268893319)) (node (lf 11953940559313576148996) (lf 981886981401952314) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 15570108511) (lf 7315742795) (lf 7315742795)) (node (lf 3309923) (lf 7231925411090868355114) (lf 3309923) (lf 3309923))) (node (node (lf 1826959) (lf 864774699392434200) (lf 1826959) (lf 1826959)) (node (lf 8634058124478226456770) (lf 1004400582565707784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66527500640313) (lf 666609716570521612) (lf 66527500640313) (lf 66527500640313)) (node (lf 878307490654584856) (lf 7453376421863937851452) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 13355786375) (lf 981886984287633466) (lf 13355786375) (lf 13355786375)) (node (lf 1433745) (lf 119854821228572) (lf 1433745) (lf 1433745)) (node (lf 1108007568553853078) (lf 122609640030244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408145) (lf 7231925398996240449556) (lf 3408145) (lf 3408145))) (node (node (lf 5301985295) (lf 8043465042451602014224) (lf 5301985295) (lf 5301985295)) (node (lf 7010609527555859234970) (lf 918844280247222324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 127556167467064) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211591) (lf 945859281344233508) (lf 3211591) (lf 3211591))) (node (node (lf 84628054252200188107210760) (lf 900803493189877784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113812943986823) (lf 963875881427320896) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584194661) (lf 76974940848136) (lf 7584194661) (lf 7584194661)) (node (lf 3449251) (lf 127554758180906) (lf 3449251) (lf 3449251))) (node (node (lf 12953329809) (lf 8043744270026546003992) (lf 12953329809) (lf 12953329809)) (node (lf 12249124496039062568972) (lf 122604674023432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056381) (lf 6936723446222775697420) (lf 2056381) (lf 2056381)) (node (lf 107214061027356) (lf 111063828348996) (lf 107214061027356) (lf 107214061027356)))) (node (node (node (lf 84122371432583) (lf 1080969474624847936) (lf 84122371432583) (lf 84122371432583)) (node (lf 100067571941522) (lf 8264961095818015064110) (lf 100067571941522) (lf 100067571941522)) (node (lf 67626206978131) (lf 14966636582) (lf 67626206978131) (lf 67626206978131)) (node (lf 3490077) (lf 882786896731209748) (lf 3490077) (lf 3490077))) (node (node (lf 88520417976457) (lf 7895990169053459496976) (lf 88520417976457) (lf 88520417976457)) (node (lf 12886450362) (lf 1008923970718318644) (lf 12886450362) (lf 12886450362)) (node (lf 7047258181) (lf 13154902084) (lf 7047258181) (lf 7047258181)) (node (lf 3490127) (lf 14764703780) (lf 3490127) (lf 3490127))) (node (node (lf 14698111115) (lf 783709906099617816) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964745) (lf 1008916275747618888) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 74772696563720) (lf 16040943791) (lf 16040943791)) (node (lf 79168327147536) (lf 111062620389426) (lf 79168327147536) (lf 79168327147536))) (node (node (lf 12282355879) (lf 1008901980485435420) (lf 12282355879) (lf 12282355879)) (node (lf 8707854107422429315212) (lf 1004410478438940684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 115457138689183988937637950) (lf 882782497342423052) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 13087211548) (lf 120959567364166) (lf 13087211548) (lf 13087211548)))))) (node (node (node (node (node (lf 155653) (lf 878304193596047406) (lf 120959835799626) (lf 155653)) (node (lf 1368201) (lf 105557411659804) (lf 1368201) (lf 1368201)) (node (lf 12322848423038629232654) (lf 12818939916) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2105535) (lf 7305757406889440149516) (lf 2105535) (lf 2105535))) (node (node (lf 10268778629) (lf 927851485340483656) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579221) (lf 837765196256067630) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 860285396771553322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473695) (lf 120956211920916) (lf 3473695) (lf 3473695))) (node (node (lf 1204243) (lf 837748699420852240) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1080987063388209204) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 122608700555332) (lf 1892455) (lf 1892455)) (node (lf 3277139) (lf 129749620555812) (lf 3277139) (lf 3277139))) (node (node (lf 51129237020685) (lf 918817891967991832) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745161) (lf 8265105227498765598796) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385)) (node (lf 878301992559493136) (lf 8707908135768241799218) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1597587) (lf 105557613084724) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 900822184887795740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 1004411578487455764) (lf 14698602707) (lf 14698602707)) (node (lf 8657969249) (lf 7748542315054057996300) (lf 8657969249) (lf 8657969249))) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 963865985822670894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 1062972119015325738) (lf 15101305051) (lf 15101305051)) (node (lf 3408175) (lf 990883183660941348) (lf 3408175) (lf 3408175))) (node (node (lf 29139004497941) (lf 8264979093723850162192) (lf 29139004497941) (lf 29139004497941)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 122609103208522) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277149) (lf 1062940778772758566) (lf 3277149) (lf 3277149))) (node (node (lf 1319055) (lf 8043618169236979400728) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 12818571300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332403) (lf 909801897425715208) (lf 8255332403) (lf 8255332403)) (node (lf 79172890812432) (lf 720952) (lf 79172890812432) (lf 79172890812432)))) (node (node (node (lf 13221601413) (lf 963877534855512118) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 963882476215304220) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587207) (lf 107764957872164) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 891794094777729044) (lf 3350935) (lf 3350935))) (node (node (lf 112159850864778) (lf 131954482544752) (lf 112159850864778) (lf 112159850864778)) (node (lf 11511308769138242387992) (lf 1008908577555300404) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1827023) (lf 107764957872184) (lf 1827023) (lf 1827023)) (node (lf 3440961) (lf 1062947375842476068) (lf 3440961) (lf 3440961))) (node (node (lf 12282159239) (lf 8265105194513416765456) (lf 12282159239) (lf 12282159239)) (node (lf 918844288368394372) (lf 7896107289032050409536) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726091) (lf 122609640079442) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 93464394399786) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 8265042148516679974936) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 1004410478170505224) (lf 1679437) (lf 1679437)) (node (lf 113643749955258445145505848) (lf 76969572335628) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 927848735823216664) (lf 115461338054716) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 13356032135) (lf 107214866939962) (lf 13356032135) (lf 13356032135)) (node (lf 1974465) (lf 864786790262145070) (lf 1974465) (lf 1974465)) (node (lf 66526426882121) (lf 127556167467044) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 846758097833099284) (lf 3277077) (lf 3277077))) (node (node (lf 13892706439) (lf 79168327090192) (lf 13892706439) (lf 13892706439)) (node (lf 1548349) (lf 1080973869248479284) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1004411581171810364) (lf 876647) (lf 876647)) (node (lf 3375433) (lf 909834881834975268) (lf 3375433) (lf 3375433))) (node (node (lf 87971199107220) (lf 83570937004056) (lf 87971199107220) (lf 87971199107220)) (node (lf 127008023044231) (lf 8855355999663247949896) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957302051020) (lf 666607517547266056) (lf 131957302051020) (lf 131957302051020)) (node (lf 3416479) (lf 882803388063350834) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 981868289704280088) (lf 319523) (lf 319523)) (node (lf 112713566560397) (lf 1004384090159480844) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919741) (lf 7231889365801174908940) (lf 17248919741) (lf 17248919741)) (node (lf 105564055535644) (lf 127556503011396) (lf 105564055535644) (lf 105564055535644))))) (node (node (node (node (lf 1106053) (lf 918841538044854318) (lf 14093582418) (lf 1106053)) (node (lf 15570616456) (lf 117653515960348) (lf 15570616456) (lf 15570616456)) (node (lf 999912930287337614) (lf 122604942458892) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056383) (lf 8117414146134136815628) (lf 2056383) (lf 2056383))) (node (node (lf 13490069641) (lf 1008916280780783688) (lf 13490069641) (lf 13490069641)) (node (lf 33538930286629) (lf 7527172397661583638574) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 846770194809847850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195173) (lf 1044916484390453268) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 927820693310439440) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 7527136373262611120182) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 909835989198389318) (lf 6912794663) (lf 6912794663)) (node (lf 3424599) (lf 7231889380094826070054) (lf 3424599) (lf 3424599))) (node (node (lf 85837127537679366701088780) (lf 1080947480969248792) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 128106595147913) (lf 981896877006602316) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395039200723052) (lf 97865662087176) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 878307490117713936) (lf 12616958008) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 2483101701) (lf 113262784528436) (lf 2483101701) (lf 2483101701)) (node (lf 4093992973) (lf 900825483422728220) (lf 4093992973) (lf 4093992973)) (node (lf 14832787653) (lf 122605479329812) (lf 14832787653) (lf 14832787653)) (node (lf 2105569) (lf 127552744914956) (lf 2105569) (lf 2105569))) (node (node (lf 1155085) (lf 1008923975214694486) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 1008901982096457774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1004406082942500914) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 846770192460890148) (lf 3359031) (lf 3359031))) (node (node (lf 10268876947) (lf 8265006115321614434320) (lf 10268876947) (lf 10268876947)) (node (lf 1630403) (lf 7379562422871689527354) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 14966997074) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440993) (lf 107763280150566) (lf 3440993) (lf 3440993))) (node (node (lf 1269903) (lf 7379562404179991855128) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 1004379691844468744) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 945830694444744712) (lf 8121147479) (lf 8121147479)) (node (lf 783715955561054232) (lf 129749620555832) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 1543577607) (lf 864793393975787578) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 112158239719452) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 111063492804644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 1044916484390027284) (lf 3260681) (lf 3260681))) (node (node (lf 1140973579) (lf 6715299469142098378768) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550665754) (lf 918839882200645684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517664) (lf 1564728) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 458788) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 1008885489422041104) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768226848834) (lf 900825486644019264) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 127556167467096) (lf 16846250187) (lf 16846250187)) (node (lf 3482023) (lf 846770194340085802) (lf 3482023) (lf 3482023))) (node (node (lf 6509830169) (lf 7896125281440327368728) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 12818907144) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056411) (lf 909804095509135372) (lf 2056411) (lf 2056411)) (node (lf 1008895936929988632) (lf 129754989428796) (lf 1008895936929988632) (lf 1008895936929988632)))) (node (node (node (lf 40133852274697) (lf 918841539252813888) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 963865983540690990) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 122606687027238) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408153) (lf 1044916484390191124) (lf 3408153) (lf 3408153))) (node (node (lf 10035172900632860393480) (lf 918813493921284112) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064504349) (lf 112158239719476) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1004418178241675324) (lf 1925351) (lf 1925351)) (node (lf 3293515) (lf 1044942872669356068) (lf 3293515) (lf 3293515))) (node (node (lf 1269787) (lf 7084333434206809341976) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 8043744296414825070664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 765686706262540296) (lf 7584211023) (lf 7584211023)) (node (lf 3441023) (lf 1062947375842525234) (lf 3441023) (lf 3441023))) (node (node (lf 1400995) (lf 95661001654300) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 860280996711710732) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906611389) (lf 765688908372852748) (lf 15906611389) (lf 15906611389)) (node (lf 113260637044764) (lf 990899676335767620) (lf 113260637044764) (lf 113260637044764))))) (node (node (node (node (lf 1597573) (lf 981891932828155950) (lf 15838576728) (lf 1597573)) (node (lf 102816082649227) (lf 8053489692) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1062954524816015372) (lf 1728595) (lf 1728595)) (node (lf 1958111) (lf 7453367388276404027404) (lf 1958111) (lf 1958111))) (node (node (lf 5033271307) (lf 963882483530252364) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 8265042160611307880494) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 909832139498405930) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 801731996492808228) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 1080943082922737680) (lf 14161207443) (lf 14161207443)) (node (lf 96718788228421268288241696) (lf 864791192066850870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 122608834773062) (lf 15638257831) (lf 15638257831)) (node (lf 3277145) (lf 7231925408891845099558) (lf 3277145) (lf 3277145))) (node (node (lf 270351) (lf 7527091320773662916632) (lf 270351) (lf 270351)) (node (lf 1044945627757707400) (lf 8265123242996786741326) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194345) (lf 74772696727560) (lf 16175194345) (lf 16175194345)) (node (lf 963877532305375248) (lf 1062952873400696888) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 4630618117) (lf 131954482479156) (lf 4630618117) (lf 4630618117)) (node (lf 7315365925) (lf 918844280247222300) (lf 7315365925) (lf 7315365925)) (node (lf 14161584277) (lf 105014769303588) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 1044912086343942156) (lf 3162371) (lf 3162371))) (node (node (lf 5167521805) (lf 117660831383638) (lf 5167521805) (lf 5167521805)) (node (lf 35737953558553) (lf 900819985864507444) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 12819251250) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 93464394285092) (lf 3277113) (lf 3277113))) (node (node (lf 3691192343) (lf 8043681215233716191248) (lf 3691192343) (lf 3691192343)) (node (lf 11953940561512800755778) (lf 8043699252721969889338) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16175145161) (lf 14764728412) (lf 16175145161) (lf 16175145161)) (node (lf 3539297) (lf 129753513033766) (lf 3539297) (lf 3539297))) (node (node (lf 1564823) (lf 8043645190834743672856) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 122604673597448) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577650871) (lf 6272559594774731063308) (lf 16577650871) (lf 16577650871)) (node (lf 878301993096364056) (lf 7748515319844572790844) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 9597689991) (lf 927843788759089210) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1008923970718318620) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951430) (lf 778276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 765693304271880212) (lf 3195149) (lf 3195149))) (node (node (lf 5301723147) (lf 7526956208386795044880) (lf 5301723147) (lf 5301723147)) (node (lf 103916399583387) (lf 1008911876090232884) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668572) (lf 12818513976) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293509) (lf 129749620293668) (lf 3293509) (lf 3293509))) (node (node (lf 48932092846089) (lf 819738698689249304) (lf 48932092846089) (lf 48932092846089)) (node (lf 98531217821735768159698950) (lf 918839885153534016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 1062977068226936936) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 8707755008982864412714) (lf 3252619) (lf 3252619))) (node (node (lf 10805780625) (lf 918817894920978456) (lf 10805780625) (lf 10805780625)) (node (lf 51132458639373) (lf 1004418174752014344) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846119099) (lf 1044912086343516172) (lf 16846119099) (lf 16846119099)) (node (lf 89620399194136) (lf 7453376426261984362564) (lf 89620399194136) (lf 89620399194136)))) (node (node (node (lf 9740205143286557491204) (lf 981891934036115520) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 92487031301390908245950482) (lf 95665565106222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691792317210438467608) (lf 11140587558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3375389) (lf 846758099712180244) (lf 3375389) (lf 3375389))) (node (node (lf 1224996691971768328) (lf 783705503489703952) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4362575901) (lf 1080977167783411764) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 891820491177246788) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 13556596772) (lf 3359055) (lf 3359055))) (node (node (lf 12550627475) (lf 8043564126041450856472) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 8265123239698251857992) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 891787497707962376) (lf 16175194343) (lf 16175194343)) (node (lf 878285499884830736) (lf 107764085456946) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 1368103) (lf 918829986595848220) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 122604942196748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1056879) (lf 97865930522636) (lf 1056879) (lf 1056879)) (node (lf 123156241842204) (lf 909835982286176326) (lf 123156241842204) (lf 123156241842204))))) (node (node (node (node (lf 1204363) (lf 107214061633582) (lf 1062970465587003480) (lf 1204363)) (node (lf 837765199679471754) (lf 1008906378532012060) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512453668972421186) (lf 122605479067668) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105473) (lf 7453376395475658784780) (lf 2105473) (lf 2105473))) (node (node (lf 11476770955) (lf 963883583041880142) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 918829989548884014) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555702301) (lf 14966669354) (lf 53332555702301) (lf 53332555702301)) (node (lf 3375405) (lf 909818389160312868) (lf 3375405) (lf 3375405))) (node (node (lf 7748434236364146507923) (lf 8264961079325340647440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559293) (lf 7896125297933001785398) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 1062972120894373958) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 8117369124431514189862) (lf 3490139) (lf 3490139))) (node (node (lf 188431) (lf 819738703118647320) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 1008923972329013334) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837160) (lf 107761266884616) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 1008913528579162128) (lf 13288128568) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 9463472261) (lf 878307492667850806) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264657915916) (lf 1008916274136809500) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1810581) (lf 12818251812) (lf 1810581) (lf 1810581)) (node (lf 3285391) (lf 765693303332306964) (lf 3285391) (lf 3285391))) (node (node (lf 112709673787525) (lf 1080987066810892384) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524816023605) (lf 864793387331960884) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 122607492595762) (lf 778319) (lf 778319)) (node (lf 3522875) (lf 882803388063301668) (lf 3522875) (lf 3522875))) (node (node (lf 12282175639) (lf 8043699229632225706000) (lf 12282175639) (lf 12282175639)) (node (lf 11953940561512599404548) (lf 1008908579166224442) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 15571083368) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 8117369126630537445418) (lf 3342691) (lf 3342691))) (node (node (lf 8191210140627507527822) (lf 7527172385566955733016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 105012487716872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872528070710259417176) (lf 8559955859918876213260) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 900803493189935128) (lf 108864268189756) (lf 900803493189935128) (lf 900803493189935128)))) (node (node (node (lf 11208351879) (lf 1008908582051905594) (lf 11208351879) (lf 11208351879)) (node (lf 1974447) (lf 1080987063388209180) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 12818513956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457297) (lf 97866467393556) (lf 3457297) (lf 3457297))) (node (node (lf 13892722831) (lf 8264825971336519286800) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 927851479636181044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668512) (lf 127550328922168) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227975) (lf 103359999082532) (lf 3227975) (lf 3227975))) (node (node (lf 84122774184073) (lf 918817891967795224) (lf 84122774184073) (lf 84122774184073)) (node (lf 127008023060679) (lf 1008911877701107776) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 8707493781512778776584) (lf 7584194637) (lf 7584194637)) (node (lf 3506553) (lf 129753781469226) (lf 3506553) (lf 3506553))) (node (node (lf 15100813457) (lf 8265105198911463276568) (lf 15100813457) (lf 15100813457)) (node (lf 12249124504285601153036) (lf 990896930509520904) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846266557) (lf 91268860657676) (lf 16846266557) (lf 16846266557)) (node (lf 10939170844) (lf 7748542345840383574084) (lf 10939170844) (lf 10939170844)))) (node (node (node (lf 9731907719) (lf 1080971125838446656) (lf 9731907719) (lf 9731907719)) (node (lf 102266595197074) (lf 819750797746552878) (lf 102266595197074) (lf 102266595197074)) (node (lf 67626206978123) (lf 1004418176765280294) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522845) (lf 8560172037099036901396) (lf 3522845) (lf 3522845))) (node (node (lf 9731940489) (lf 8264925050528321617936) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 1080981565829988404) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 13154115652) (lf 7047258149) (lf 7047258149)) (node (lf 3539279) (lf 15570108452) (lf 3539279) (lf 3539279))) (node (node (lf 14698373275) (lf 819738698689445912) (lf 14698373275) (lf 14698373275)) (node (lf 57729259986953) (lf 1080973869785677896) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 1062924286098178056) (lf 16040911055) (lf 16040911055)) (node (lf 89619861766160) (lf 11946098738) (lf 89619861766160) (lf 89619861766160))) (node (node (lf 15503581351) (lf 1080959575597105180) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097415308) (lf 891817738975625228) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2105595) (lf 9395699724) (lf 2105595) (lf 2105595)) (node (lf 95668450787374) (lf 127556637229126) (lf 95668450787374) (lf 95668450787374)))))) (node (node (node (node (node (lf 90119) (lf 864786796906020910) (lf 127556905664586) (lf 90119)) (node (lf 1908903) (lf 109955995041820) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339945998) (lf 9396019212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056439) (lf 103363488743436) (lf 2056439) (lf 2056439))) (node (node (lf 13490004101) (lf 927851487487967304) (lf 13490004101) (lf 13490004101)) (node (lf 33538661834789) (lf 7379562416274619760686) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 1004400584847409194) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490079) (lf 127553281785876) (lf 3490079) (lf 3490079))) (node (node (lf 3422724115) (lf 864770297587728400) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 123153356161076) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 1004423676336767044) (lf 7449944167) (lf 7449944167)) (node (lf 3293523) (lf 1062977062656868388) (lf 3293523) (lf 3293523))) (node (node (lf 51131384569877) (lf 927825091356950552) (lf 51131384569877) (lf 51131384569877)) (node (lf 12101532535098123534344) (lf 963882478497087564) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129856946281) (lf 93467615510536) (lf 62129856946281) (lf 62129856946281)) (node (lf 837759150552727568) (lf 882808885621522488) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 7158066364012550996100) (lf 107215269134388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093992997) (lf 918836583665713180) (lf 4093992997) (lf 4093992997)) (node (lf 14430134419) (lf 12819005460) (lf 14430134419) (lf 14430134419)) (node (lf 8657969217) (lf 115458116829196) (lf 8657969217) (lf 8657969217))) (node (node (lf 13624369291) (lf 1080977171206242382) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161190) (lf 8855419035764380090414) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 105015306289202) (lf 14832853197) (lf 14832853197)) (node (lf 3506479) (lf 1044926379994693668) (lf 3506479) (lf 3506479))) (node (node (lf 10182728842672787832836) (lf 837748703581650960) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 614467) (lf 963870383869182006) (lf 614467) (lf 614467)) (node (lf 62129454243913) (lf 1044946177043005514) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 7231970444888118886438) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 8264979098121896673304) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 122609640030271) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 9127526408) (lf 7718199347) (lf 7718199347)) (node (lf 107212048367632) (lf 14764703800) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 13221666949) (lf 981891933365026870) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 981896874993221660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587159) (lf 122608700391460) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 9932406804) (lf 3178761) (lf 3178761))) (node (node (lf 112159649513604) (lf 684626310076760080) (lf 112159649513604) (lf 112159649513604)) (node (lf 1531963) (lf 1080966172666970164) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 122608700391480) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 103358120001572) (lf 3473729) (lf 3473729))) (node (node (lf 14429642887) (lf 963849493148254224) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 8043681241621995257920) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1044950575089516626) (lf 15906726059) (lf 15906726059)) (node (lf 3375473) (lf 990885382684344362) (lf 3375473) (lf 3375473))) (node (node (lf 6509830173) (lf 8855337958876459368472) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 891817738707189768) (lf 51132458688581) (lf 51132458688581)) (node (lf 13872528070709319761976) (lf 846753699786424332) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 963859940656201752) (lf 12617187388) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 1122313) (lf 900825489529700416) (lf 1122313) (lf 1122313)) (node (lf 1974417) (lf 900815587817979950) (lf 1974417) (lf 1974417)) (node (lf 48934106505241) (lf 129755190755364) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293461) (lf 909808493555810324) (lf 3293461) (lf 3293461))) (node (node (lf 13892968591) (lf 819734300642738192) (lf 13892968591) (lf 13892968591)) (node (lf 4362575931) (lf 963882476215304244) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 1004413780195098684) (lf 942183) (lf 942183)) (node (lf 3162443) (lf 13153894436) (lf 3162443) (lf 3162443))) (node (node (lf 84122707067016) (lf 783709901536215064) (lf 84122707067016) (lf 84122707067016)) (node (lf 8486466157489772093634) (lf 918844283200045128) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 8117233999950018412552) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 909824986230226994) (lf 3359103) (lf 3359103))) (node (node (lf 352291) (lf 8855446045267516456984) (lf 352291) (lf 352291)) (node (lf 121509793849485) (lf 105012755988492) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941725) (lf 7305676342096147333132) (lf 1941725) (lf 1941725)) (node (lf 107215269134364) (lf 129755526299716) (lf 107215269134364) (lf 107215269134364))))) (node (node (node (node (lf 1138821) (lf 963865988708352046) (lf 127557442535506) (lf 1138821)) (node (lf 1400875) (lf 119852807651356) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 1004423672578670604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023663) (lf 8560136003903971360780) (lf 2023663) (lf 2023663))) (node (node (lf 13490135177) (lf 1080973874818842696) (lf 13490135177) (lf 13490135177)) (node (lf 33538930286613) (lf 7600959373956556062766) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 1004410480452206634) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260709) (lf 1062930883168370708) (lf 3260709) (lf 3260709))) (node (node (lf 10403094675) (lf 963849490866274320) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 7600923349557583544374) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 13288333382) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 8707628905994274553894) (lf 3490135) (lf 3490135))) (node (node (lf 85837127663781805736280084) (lf 83570937200664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128106595131529) (lf 8855446073854818779212) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723048) (lf 801715506368626696) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 900827137522073616) (lf 945859281344233528) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 4630585349) (lf 117660831105076) (lf 4630585349) (lf 4630585349)) (node (lf 7315365931) (lf 918839882200645660) (lf 7315365931) (lf 7315365931)) (node (lf 1810643) (lf 1044940126843371540) (lf 1810643) (lf 1810643)) (node (lf 2105537) (lf 129751768203276) (lf 2105537) (lf 2105537))) (node (node (lf 15944059559947) (lf 1008923977362178134) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737953558581) (lf 1080959576134516782) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 1004410480989077554) (lf 1843421) (lf 1843421)) (node (lf 3424567) (lf 882798990016725028) (lf 3424567) (lf 3424567))) (node (node (lf 10268876933) (lf 864770301345923088) (lf 10268876933) (lf 10268876933)) (node (lf 1663171) (lf 7527172404258653405242) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 1564760) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473761) (lf 8707745999584586399782) (lf 3473761) (lf 3473761))) (node (node (lf 1564827) (lf 7527136356769936703512) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 860268901815189512) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147447) (lf 990866690986934280) (lf 8121147447) (lf 8121147447)) (node (lf 878297595049787416) (lf 1062970465587003448) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 2617319431) (lf 878307492936286266) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 981897974504865820) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 122609103093796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293449) (lf 1062930883167944724) (lf 3293449) (lf 3293449))) (node (node (lf 1140973575) (lf 6862873421732043227152) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550600218) (lf 927847081589604404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537184) (lf 778296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178821) (lf 5906038820) (lf 3178821) (lf 3178821))) (node (node (lf 31337759285257) (lf 1080943083460100112) (lf 31337759285257) (lf 31337759285257)) (node (lf 98530627489893313900199942) (lf 7896125303430559924288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 127550328922200) (lf 16846250155) (lf 16846250155)) (node (lf 3506545) (lf 8707709972986590625834) (lf 3506545) (lf 3506545))) (node (node (lf 4362346513) (lf 8043699234030272217112) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 9127583752) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056379) (lf 9395535884) (lf 2056379) (lf 2056379)) (node (lf 1008913529116033048) (lf 990895278289256508) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 9739988966106397196292) (lf 927847087293972544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32439284441139) (lf 981880382318608430) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 1004406082137194534) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424537) (lf 1062930883168108564) (lf 3424537) (lf 3424537))) (node (node (lf 1224988445433233416) (lf 963849490866077712) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094124061) (lf 963883575726948404) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 122608163684412) (lf 1892547) (lf 1892547)) (node (lf 3342667) (lf 1062957271447273508) (lf 3342667) (lf 3342667))) (node (node (lf 3959660571) (lf 7379481339386699038744) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 8265105225299742343240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 801715503818375176) (lf 7584210991) (lf 7584210991)) (node (lf 3506559) (lf 7231970451485188653106) (lf 3506559) (lf 3506559))) (node (node (lf 1466531) (lf 819750793317302300) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 1004396184787566604) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058959399813308) (lf 8560054939110678544396) (lf 1153058959399813308) (lf 1153058959399813308)) (node (lf 113262784528412) (lf 1062957271447437380) (lf 113262784528412) (lf 113262784528412))))) (node (node (node (node (lf 1138823) (lf 1008901984982138926) (lf 129757136912476) (lf 1138823)) (node (lf 129205167055019) (lf 864791188308672540) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 1062972117002059788) (lf 63228026216531) (lf 63228026216531)) (node (lf 1958079) (lf 107761535320076) (lf 1958079) (lf 1958079))) (node (node (lf 5033517067) (lf 1008918477656555596) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 8855337970971087274030) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817037) (lf 1004413778987139114) (lf 53332555817037) (lf 53332555817037)) (node (lf 3309863) (lf 846767993437601828) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 79172890689552) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705601568) (lf 8265042165009354391606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 7453286337776762372134) (lf 3359067) (lf 3359067))) (node (node (lf 516129) (lf 7600878297068635340824) (lf 516129) (lf 516129)) (node (lf 1044945627757707400) (lf 8265123247394833252438) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177961) (lf 1062924286098341896) (lf 16175177961) (lf 16175177961)) (node (lf 981874338628845584) (lf 13153894456) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 2483200005) (lf 8053489699) (lf 2483200005) (lf 2483200005)) (node (lf 7315169293) (lf 927851479636181020) (lf 7315169293) (lf 7315169293)) (node (lf 1728661) (lf 122606955348004) (lf 1728661) (lf 1728661)) (node (lf 3187075) (lf 1062926485121859596) (lf 3187075) (lf 3187075))) (node (node (lf 5167620109) (lf 1008926176385433690) (lf 5167620109) (lf 5167620109)) (node (lf 66524816023607) (lf 1008906378532012084) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 11946156082) (lf 794719) (lf 794719)) (node (lf 3359035) (lf 1044928579017981988) (lf 3359035) (lf 3359035))) (node (node (lf 5838675991) (lf 8265042144118633463824) (lf 5838675991) (lf 5838675991)) (node (lf 11953832472922519257092) (lf 8265060181606887161914) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957033582792) (lf 14967079004) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162467) (lf 801734195918815274) (lf 3162467) (lf 3162467))) (node (node (lf 1826967) (lf 8265006119719660945432) (lf 1826967) (lf 1826967)) (node (lf 129206509461643) (lf 1004393985495842824) (lf 129206509461643) (lf 129206509461643)) (node (lf 135805122822326) (lf 6567707499954620760076) (lf 135805122822326) (lf 135805122822326)) (node (lf 837759151089598488) (lf 8560172059089269456956) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 10134560903) (lf 927848738104918074) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 117655797940252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 1826852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 93468420816916) (lf 3244301) (lf 3244301))) (node (node (lf 3154239495) (lf 7600743184681767469072) (lf 3154239495) (lf 3154239495)) (node (lf 138001394393259) (lf 1080969471201902644) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709958095008) (lf 14965997624) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342661) (lf 882808885621522468) (lf 3342661) (lf 3342661))) (node (node (lf 84628054144109948558278664) (lf 837753097467166744) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118211393167559) (lf 927847084408291392) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194667) (lf 630578717038575624) (lf 7584194667) (lf 7584194667)) (node (lf 3375481) (lf 11409227818) (lf 3375481) (lf 3375481))) (node (node (lf 12953329817) (lf 8855364980474223640600) (lf 12953329817) (lf 12953329817)) (node (lf 59928551661581) (lf 105012487979016) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056429) (lf 1062926485121433612) (lf 2056429) (lf 2056429)) (node (lf 107212585238552) (lf 108864805060676) (lf 107212585238552) (lf 107212585238552)))) (node (node (node (lf 9740205143287027277830) (lf 1008911880586788928) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816619585683) (lf 7084369475098456277038) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 12819152934) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))) (node (node (lf 9731956877) (lf 6715398548333900709904) (lf 9731956877) (lf 9731956877)) (node (lf 4094074909) (lf 113257751363636) (lf 4094074909) (lf 4094074909)) (node (lf 128658297077922) (lf 1004411581708681284) (lf 128658297077922) (lf 128658297077922)) (node (lf 3408207) (lf 1062960569982205988) (lf 3408207) (lf 3408207))) (node (node (lf 14698111123) (lf 8264925054926368129048) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 8855419050058031251528) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 9127100424) (lf 16175194319) (lf 16175194319)) (node (lf 89619861569552) (lf 882803389405626418) (lf 89619861569552) (lf 89619861569552))) (node (node (lf 10847144907794593103878) (lf 927837185984806940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 860290892316508172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007727) (lf 8560090967907697573900) (lf 1007727) (lf 1007727)) (node (lf 123158389325852) (lf 8707773038774536716358) (lf 123158389325852) (lf 123158389325852))))) (node (node (node (node (lf 1335435) (lf 102265520603188) (lf 1062977062656868440) (lf 1335435)) (node (lf 1053944579064422562) (lf 1080963973643681820) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470404365078690807826) (lf 860290892853379092) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8658034801) (lf 108861046964236) (lf 8658034801) (lf 8658034801))) (node (node (lf 13624254603) (lf 981897979403911246) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 927837188803641390) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406604316) (lf 1004418177033715754) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3391789) (lf 11140382756) (lf 3391789) (lf 3391789))) (node (node (lf 1220629) (lf 8855256889685120040976) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151776) (lf 8265060179407863906358) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 13557555274) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 846767993437749286) (lf 3539291) (lf 3539291))) (node (node (lf 86441664369572614215221262) (lf 7084387477402337886232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 1080981566367072342) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896979) (lf 882780299661443080) (lf 7986896979) (lf 7986896979)) (node (lf 1080953530431176720) (lf 13556596792) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 10000343173) (lf 900827140072210486) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265865924620) (lf 1080973869248479260) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1613973) (lf 14965735460) (lf 1613973) (lf 1613973)) (node (lf 3293443) (lf 801722100888141844) (lf 3293443) (lf 3293443))) (node (node (lf 79174300680324) (lf 1080987068958376032) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524279119897) (lf 900822184887795764) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 1062954527366152242) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 11945787428) (lf 3350935) (lf 3350935))) (node (node (lf 14429659287) (lf 8265060158517142978576) (lf 14429659287) (lf 14429659287)) (node (lf 13758963909) (lf 1080966173204283450) (lf 13758963909) (lf 13758963909)) (node (lf 7181262891) (lf 15839256684) (lf 7181262891) (lf 7181262891)) (node (lf 3178857) (lf 846770192461004842) (lf 3178857) (lf 3178857))) (node (node (lf 1318945) (lf 7600959361861928157208) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 122604673761288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872528070710259417144) (lf 8707529812508821061644) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 900827138058944536) (lf 8560181066288524214332) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 13355835527) (lf 1008913531397734458) (lf 13355835527) (lf 13355835527)) (node (lf 12953444497) (lf 123153356161052) (lf 12953444497) (lf 12953444497)) (node (lf 53332287348809) (lf 14965997604) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490065) (lf 801722103438393364) (lf 3490065) (lf 3490065))) (node (node (lf 11745222795) (lf 8855121781696298680336) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029082) (lf 963880277192015924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 129757338239032) (lf 843877) (lf 843877)) (node (lf 3260743) (lf 1044938474622779428) (lf 3260743) (lf 3260743))) (node (node (lf 88520954912905) (lf 963853888912588824) (lf 88520954912905) (lf 88520954912905)) (node (lf 118210990497927) (lf 1080969471739166784) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175177963) (lf 666607514057605128) (lf 16175177963) (lf 16175177963)) (node (lf 3539321) (lf 1062942977796276266) (lf 3539321) (lf 3539321))) (node (node (lf 15101075617) (lf 8855401009271242670104) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601103884) (lf 1044940126038065160) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105581) (lf 8707610877302113878028) (lf 2105581) (lf 2105581)) (node (lf 13086654492) (lf 909834882774548548) (lf 13086654492) (lf 13086654492)))) (node (node (node (lf 10268778631) (lf 107215269593152) (lf 10268778631) (lf 10268778631)) (node (lf 837769598262853778) (lf 8043618181331607306286) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694859) (lf 122606687289382) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359007) (lf 891794095985967124) (lf 3359007) (lf 3359007))) (node (node (lf 10805715085) (lf 8855220860888101011472) (lf 10805715085) (lf 10805715085)) (node (lf 532543) (lf 1008926169741606964) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 14966882372) (lf 7315693637) (lf 7315693637)) (node (lf 3162451) (lf 15838576676) (lf 3162451) (lf 3162451))) (node (node (lf 51129237069845) (lf 837753097467363352) (lf 51129237069845) (lf 51129237069845)) (node (lf 57730333745221) (lf 8043708269816829296716) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 6567806576947399835656) (lf 16040911023) (lf 16040911023)) (node (lf 79169333919760) (lf 127555295051826) (lf 79169333919760) (lf 79169333919760))) (node (node (lf 15503646887) (lf 95665565057052) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1004411577950584844) (lf 1695823) (lf 1695823)) (node (lf 2105591) (lf 76971719983116) (lf 2105591) (lf 2105591)) (node (lf 107214061076526) (lf 945864779305205830) (lf 107214061076526) (lf 107214061076526)))))))
set_option maxRecDepth 524288 in
private def p25290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8437f45fb8ee217ea3a9c76b0bf51cf63b785fa8e771db42fd47398ece17ea2d4c7530b5113ae39c84ea8e6f1cdc27546898e7a13aa343c73b09d5067e343819e8d0b1a140cf46838d12067a33fc683033d190e33f819e8017190c005463f8c7e002a31dc63b001518d631a800a85970c0416542cd86020b32167c301059d121625c8484889b12ec226444f8976113a202c4bd0809100e25e8402881312f420443a5864e0e921d4c32707510e8e19383a288470ca421144cf896e133a265c4b70995133625b84cca1eb07b487a50ed83a643b2874c30921d1411e260904689bb12fc26e50d3860e434a86cc4bf21b142fe26190bea1bb07b486e50d586124352881c1d1215941de3149076a13b0cbc84e5083865e420a838c30120e141961929064a0d70cac83550498656412212bc30d04ad104e2628412843b07b410e422183da088210fc1ed043d0d1619583448917130424543c3865e0f0a1dec32f07790eee19783ba881b1314206440b898a102a208c4c508210a9e18582a685570c2c15542ad86160ab2171c30905c50b7618482dc85b70c2416d420383d6080a111c1ed0445094e050825284f707bc13d442b866210aa1b6c32d06d91176261845c88b7130c22d445989861162152c30b05490aa618582a884ff07bc13f427983de09e213ec1ef04f908960f6822486df0cb41b7436b865a0daa1b3c32d06cd0da61968368877f0cbc1df43c1865e0f0222ac4c308a9115e2618456863f0c1c18f44938982124a247c4c1091d1236260848c8923130424844d7897e135a26ac4bf09a9136e25f84daa1e30cb487850cd83da4332827c4c3209d41a60f79068a0ab0c2c82a51018e5a19be3ad866ea1ff066c0c550fd82e22c0a87dc039067543e608490e2a1ef011c098470f8e661c3a357c75b0d5d43d612680a1044143ce2af84f6a1e3019428f836ea1df038c06f802686770c8c19d50ed896e18a426750e1827e4382875c1c70e6a063c33ec6cd0cf906360c78239031943a62e782dc89a712dc26945738aea15cc27b50e7861604f415250e58e5a1d663ad8758a1c70c8c01c8129216e0cea870c4c30b620d7422d50dfa0f20c5a86ec32f0aa213da86dc0432089136625f81d90c5a136216fc30905bd43660ec84d88d371afc34d50d784fe009c10a817905c1147628e85190c3509d60f48274a1ab173c16f506d8c5641b2869c62f063d193e393864ea06f07540b446a3a06e1a8a868c0d104910b8618482e0a19f0c242e782e0a19b15440548222a19713ec29750c98afe15ec27b44dd8c621372863c931016228d2862c94d0162297a861c47116dd119e234846308ce2dea860c38309f60cea55dcd811caa05447a2497d933a25f48608ab305822aea860c2b505722b624bec99d131e25f415b8980a17f04fc22c4ff1879e0f2c7f850bd806a0cf627f833c8dab1c9c36a50bb834206ac0b446678e4e199a85cc59b0b2a186a85bc6d70cd31afc33450b5860e18cc0ef831ea16718cc26d50b18c5e17ba857c56f060a034412350ad896e189426850ab865a1314261836e82d718cc0b546a98ec21aa20b5c4bf03be13720b3c167034605aa854c11b08550a661818298a14f1924368507785fe41da852c02f0671428e196805f01ce0dba850cfe107a6404284fcfe107ae38a284ec09f0779426e36090998ed21a8a84bc1a70372040a84ac4b709a20634849c72b0cef1d9433b509183ae423e09f8168a11b189425b856d0812163c81b86f48193172c27b40c5818a003c0645087a0123f9c8438fdaa01340241e583c91c5d402680483d71c45422e0cd80f0a11305c4243508787a20f2470b50858ade163a207c4c501ce103a841c09f078142068408fe707aa38ba840c3d307b2385a83fce2b202e0f5c7f1507d8a8a159283dc4b703a641dc26890798d921cc63998730a0ef074c18c5075808604340135073827a075c0b450718b9205cc166506f8612174c836c5730c3541ae0238344a0d3046c13d506789fa07ca832c50d00a60d4a831c07320c31a34324c7630c91417e2e7861aa0bb18dc367433586460cd282dc03d01fa030a82cc3230679415e0eb816481f703ec05f50558b6a052415446e78dce1d8436750538dce1d84345505182be05740de504f8b6a052422c504d838e067c267867f0ed21ca2825c68f0ccb1d143324681833e1c643b28680a09301141a250478b9a123a822c09d017d410e25f84dca0830cbc2a880a9077d40fe04e824b0441043e098801d021a03fc05f410d821e04340de440f8b02103a81ec4c50b02104a816c1ef205940ee09e81608d33131420746458c8a1a62370c7270dc140e62fd858f0ece40de3b487468db31d8437346378c6e1b6281ad035005a00ac21f8e46a06b00bc0168ee68e0b1b6c374463d8c7a1c123a0c50906a118e631c87408db718e436d46ed8dd61d5438146418c821bb234ac7610d2940ce07a90318e5e19763a6865c828f050c0a38026a05f05140a08026962b04ec09c8026862f0bfc18b499d933a2c5415f82b313212c564ce8b15056226ea4cec2bd055e0aec4ce425383d6094c10e502d822209ea815c9d51722118c5c3502983d6006c2778202a04b40948148281051a3afa814cf7105063b62813c2bb057a1f5a812cf691d9a0a1c7c6502380ba01840de433786460cda810c1d30629) (q (ReplayFast.packedGroup 6 0xcf648b865b142a070c058833d161218ac41b8ad905ea381c0628563107244a45834839a33644c241bc33d04ca2c2219ec917142a02c40e1865b107220dc2c28a7515b209ac17a8627227a381c8b586c9018a066c06780cd01a6197c33d83c522ce47240c58af701ea2c1c24a802b081e18b426d83e907ca07647e68fb3131e0cf4090911e94eb09643178917142a02c40e1865b14ea03448c080f11592196484c90af041e433c0d0831ea39f0d4c8e6d0312339472e38c872aa3930c5c0c891c78cf61b228b3c917038645ac89880d30932459c57b51c581a603c28e1c4b307f945a632d8e07226212540c283fd087e39ca8b3d1451605451e8b39169228d47068c3833aa37f15b4069907aa37b1c2c39484d2a377127417a9130a3731a8c2c651b78c4a12741a9872f0e8a097c53a856f0aba16328dac40906f2163a342c65d0d091b9e373833aa35715bc06887290e5e426432e8745215e46ac07851b38bfe181c2f751b1873e46be2b88406a35b15c412351ab846216328d4c52f0c721a328d3c6c9234b1cc426945d38ba60b828d1c425091e181c22c51a18c5a410a8cfc0d10ade41ea8cec0d101e1466e32d8495093217bc2e68b02a333411c83490d4a32f151c10f5195839e02d48b5519384220b3a8bbc33f0735446e03680f2a203074c89850fda236163285ec4d32202056a32dd1931612099c48b825d14ea034450a826515b2071405890bd160e18b417280f10cb619dc26a84a521fa45da8c9d0bd160e28541729193122e096c131918914ea2b64576855d0ade462a8c9ca15038642f4583862d05ca464c56c913d0d92197c33d919515da02cc8a9849509a9465685e8b0722c718b4894c4b109a942f650a82e5038e42f4584826504ce097456c891714ea02c4314916ea17b189450a81c705ca44a457690bd122e096c13182fb14ea2b642e7856f227a44c4364849509321bec581916302fa2bdc24880db231f0e7420350bd942a18948948aed038e0b948c7849509322c0c2e6919315b202c485e5193942a096417c8a75159246460589180a31f28548c6c2e522e5462e3139166a31318b4258911ca17b0bec8b591632179461e34986d6a30b01b423680f5230740c4269518181a2084407890af22ff426432c517d8b920e7c243517ba05e0aaa8bcc0db081145de24a84b1032202cc57651758baa124a8b9c1c70162440c89a872f03361974078512f8ada44ba8b8c0d308120df42c7516f81a245aa8b6c043018145ae18b913901e145a62b79167a27a4596890858ca2c70eb48b0c17d0921457e11b8de8a2bb05cc2e482ce9bdb37b411b8f5ea20f064488380f0a2b70cfc1c9515982e6121a8abc13d055545561ac84f6a2a7422c0c85151a2720c5a8a7c13702b545362b68406a297147c1b651478ada451c53a5149875a124289ac1c72269451e57b9145875a103a8a1c1d101a615b42c6874f0cbe1bec079840900ce0d1c1c944ad895a136a8a0c3ad0b2305f42ea84908b1716442fa858aa27f071c1a9513d838a44ea894c2e5038e12741a991310e562b6433b9128a277189c18b51398cbe1b2289bc629062d44d68819133a1260642898c629062e41e41a9512f81a6101a896c0d321a144ae3a2858ea2530be456480b7224f05bc0c85125813e031a891c19121260d4a890c6cb0ea1447e31a86cea23b077426d4241816e1574120466d8cee19b288dd11509a5446633886c8a22f0d4c88ac7310e9d444e83680f2a2231bd432c510f8ae20922886d06d0b1d442e0c8910981ea441e32e8678a20b18f436950d7836605a2868d03101e543060ec9042a17b034c57b50b3804e04b40b250a58e721ca284ac6430e51422605080a90d3140ce0e880b520660d4a840c05500ae06f283fc63f0d0d41ee078858d20db19843a850678aee1042826c35708b540fe06980f2a0430b3c7f8c6bd0e691dc608d827c8edf07bc86b410f8086043a3b6c043017d1dae25b904c8ed3071c84a476785fe41ea3b2d08120fd1d8e1e88ff08ec30f5c85e475b805e43022e5c5cb20d91d5618290d08e9b12fc859433d86460cf23a5c32321491d0625c90888e670c943a0472783c6419a07dc03d01f513460f6903e86330bfc18c4247860a091a109c1e704250eae19383aa86a712dc268434d864a0d3214dc32506a507e6181829a83cb07940fc41f783ca07da124c30504910e9e19383a6848b0c1412241f383c607ca38ec2ff20410c5617f831486270bfc189431185fe0c4219cc32306711b3601c833688430ca4210434f864a0d3a1a8c32506a10d561928354883b0ca420e441f8652107a241c4b90905121e25c8486880f12f420346838d9a1a0a365c6cd0d951af636686bc8ce71b3433946618d9a19820cfc733033d19ee399867a8de71ccc37946fb8e661bea35fc7330e39197e399865e8ce31ccc338400b8d7e002a349c6bf0d25194635f86508c7f1c9c31f47078e4e1c1a3a2c74d0e951be63a686f88d431d3435045a98eb616a2386c75b0e191c663b287188de31d9437846b98eca1ae234fc7650d3d1ce63b487388c871da432147178ed21c5a385c7690e151bd63b486f48d6f1da435b46ad8ed21ab2392c7450e491c563a287148d6b1d1435a47238eaa1c8a375c7550dd5195e3aa86568e271d8c38946b38ec61aca39bc7610e6d18d63b086348dff) (ReplayFast.packedGroup 6 0x1d0c343852d0a5e169c2d285a10c3e161c62c873d0e1e318419c86cf0dae18dc328829b089a01d2630c3d3085e3182679c02f06fa1b5419d4c2799f61cce5e9837d0e661d2a5e9c02d0a120df4028830d060e1b5c36886510c7201cc29680eb0b0a09aa399c02d0a120df402883250eb61b3c36b86d10c6e194431c873300ea01cc296852f0392034c05a861f0aba15b483d4bbd86120c1c393828705f633ca5d7c309061a08962a880a904492eae31c87330536169c2d285a100ea14b4297856d089a187c387873c963b08ac5dc402998ee492c0da8613163a2f4c22d802920d641241a28041178e2ebc5de8baa805332e463b8029011e309a014cc770c26492c0da8bd308b600a430281a7208604666088b850232273265cc20718ed2f4e58e8bd318ed2f5e29f83a697a708145eb4b1d805231dc5e98b1c992b27545a7cb4f16412f4e03381b50c0a069c8218bd320d6058c6088d2e97a7019c5e94c11888640ac230846913a12e1e8d286b0969f0ad415c8b54963b019c0148c77249606d40d3830b0c260c1c22d8b4f163a05a44e682b519aa30445c34c27a49606d40d38163073241aa608c61318ee492c0da845b0c0a069c2379043170900a663b8029068a08145e94c018c7a1b7a5fec4fd23521c9a5eec9e5092e27a25e9c20724960e624a2c46908de25124a3c94711c2118c4a64bbd97a6054c5de4bd397a6061421c8bdc97a72f5c0d381b502c62ff42198bd297fb11144af4bf1897a036c0cf4be7919a0adc4684be3843a321231fc21f1909011e083828b209500a6925830906160c34006800f002200a40238041008a080c27685050a2a089413f863f17c632441148c4897c7309c184830d044a2f8c5d9822917712f8e184830d044a493c1e08c01079e02545f18be706f60df46a64be783c601441928309061609fc64a86370c6a0a6c0848107088610ac65c4be38872318231fc309061a08946088be317fa2fc45d58be70c7e0df41458051077e1c9c1ff868b0c6e1cca64ac647016a01ca600cc950452313231fcc1117c62ff45f88c0117562f9c5f6832503d20a2c0838051012e1c9c31f8690a49f18340d784330872123a926c2050731492e185830d2493147c0328202a48f00dc148814f2095491627680170405420e2a29082a487055403a52418a120d3291fc05b06d948f604b853f075129de53b82b912d948ee1c7923980820d1291bc3ef068948d65af82b9162548ce184830d245948c6184830d232d48be1c0833aa45b027410e504b8252412c393522b86fa1424028829aa45300dc094904b03e5489e1ba85092195489601d9132a447144c1b644218b4e042c210522182a604a290fcab513060ad4565444d88d2113290ec62722d7073c8b551a18a4646841cb51af81b646ba8f1c1d101a6478c269521b86fe432a90cc07520c207ca90bc04f005e01d48538336a42b05f42ea848ea4270764256c62d09591d3689c831883bf077c3a65211892e0e7c802520f83a24712903c1d109a5113609b85ad089945a635c8752a267140c19d5075813a07b483a50c39b2e054473750bd838e05c424c9133099d2e760e3916893bb0ae485e41f9857204d42d781f888cf119c4f489c508ca2772233c46721862e72901d203240d4836236846b12c936ee0c381891b75482e2d692010eba1cc438784d303261132901c46d240548260a4845ca40f48145b9846f1381481623084631391480e235845f13c148062d685c0a17b04d485e411988de40aa08ac119022a06f28ffc46112bd47f62128454a17b18840e6846f2179263e0728577131d47ee0fd825695db08842bc8aeca3f316040738410a3ef02748ac4b0996120ce28acc547044144de0e991368d4317248ac423f84220b9c11f869d0d42426436382470bea0c5a8fac2af1241459e2e49166a2d305bc2e48499059e45a40c85155867e12cc1d68ac907e606b42b091550819454e0e1865f0cf6454a8f9d03101e146fe31281d1237d47c6096812f004d1a1634280f0a3df00f405f51ed884a1162884d1090315425625b8463026e425426951eb809e07928f4c06d02b5479e09281c1031d479601f8090a3c7101c8f0c6f90e5d477e1379070859b09bc16651dd822209fa8edc14908b5476609f845aa3af034c0688a9e9733118c5cc5167842242bc8b382cea3ab084485751d3876a47460bd8490a16742cc0b48167025e2c52859c07f010a2c5485951b58ada196432f86f50e9e46d28ddc019026119b6336818aa36f1a0c37e51a180ce03ca8cdd11101e545a633d86baa2cf1ae43525161827e41328a4c26d0551451e0479090961314bc583c6390da12c0e01f9081004d2bde17a91c895db154434c4ad98a360db2564c5cd229128560ef86330959196e09e8164867b285419e8ac915da196c07f8ad923422c1a56cc33d038e46ec56c826915ee2c2232dcac915da285405b833d0cb6381c17a8ad903b618bc1348b0915ee410c5834af7867a071c8db41dd83ba4682564c33d142a2b2417a826315b12b2650a833d23122c1c0e3865b15922b64898849509322c0c2e68af722d23f3405d8ed904563d2c12d911f844208742a8916095ef285419e9189160e071c5648ad92262126458186290aaa158c8a38b089593098c19e4a758e1a1cb24c7c35b0821245e11a8efa9073173c41bc20f05c1))) (q (q (ReplayFast.packedGroup 6 0x46dc2034ca189861314285850918e331c48788cf6991f0c9c3b1810b0c75320626184c518fe43c468a4c31898613142858509190243c468b453fa22a1632272c4e50a7e30c42f48c21046630623b1c479182914fe11b8c1889cb34f421f843709ca1d8c29f822918c514fe69e843f086e13943b18d230a7e08a4623453f8a7e0f3c27d803520b21b3c36c867f0452316a643c11104f91d8e30581b1191e325c64f8ca109f600d423c8d550d9e1b6437f8c151a16321c652811104fa17a417044e5886e10fc05684bf0986130427283fb1a12354c6828d0119f2341c23c876319c1354e6a9823718c5354e19187610d9e1b646858237189d342e29d867f046e316a684c0ad07f612fc26184c11a52354c6a88d491a160f2c23c8ce197062e24637c4611719139621b843f1a7a13946238c6318b6313c27d803507aa342423c86cf0da61bfc3928c151876044413e82d11886062425144e59a7a10fc21b803309fa130c26282330bd233846788cef19da339c23c8d090d9e1a5436c86ff0cfe305427284e9195a108c20e902d0012111414a8ce521e20794637473b8eb21cea85bc3e7213918ee31e863aa10743942e2506b839a417e0ac866f0e5a134a825c05b215540ae29d83cd08f20e8a6c4caeb141212645744d558796416260fcc1f0dad353626084c51a8f02a42a883c29a4f005c05f4d1b81aa036431a4d198986130466d4d0d85a20bea684c3d520b133d60db81a9011605a2679c0db235933a60e38cb9981a0d4a609d0b7024d1c4e23a87130da1303e3a18318981b44542c74beb8b9245a48ef4bad8c4e0c4a3a1d12b0d8d1b566098c0d19d233cc6098bad09f62fac3a186d5066a0f146628cb9087a303a679cc1317ca00e45d684fb06761b4431c8cf317d52fce1458bf299e73034674c5bb17e9338e2348afa99b70cc48544cc5898213145ffc54507752eb626184c506e20e0c1ba8bad17fe32fe02d836897d713ec26184c5244e2ffc8788beb0a1614bc1b8838306d2016c5d64cb9878e0f546014cb58b5a04dc31182c106321b14337870d0eb2056c227837d0b8932ae2ea817d05c1328e032914a992318ac82f4c85960e14b24a3c37f09f61c3a4a2c945128d07de02981f68cff02541e7867e98ef08a46c44c6789d2108a383c51306d51aae38386aa98cb183c2ce4c618b9a122a62ec5470ac931662a883c0989b142c02781f698930b4413e43a7812a14ec1d346898a1647aa322c6450d1130d6600841e874f0f441d34c1f8cd204a25f6c5b524112f8688290589563314c17e8c3517da2f8455882870516307a558cce917c200a45588297199931166978c4186fe34e261cc47114bd2f865f08caa97ef18a41a94bed97da2fda61ac309060e0bea617c503007607ca613c1c52391305608585a708452fb6113823517da48c460a4be382a201d25f0c227246632125efc6cb0ebd2f4e3af86cb06312ace311831895630c24185830715622acc1748a0089cf139c13a4bcb878a03125e3c011003a031a5e0c2b7058225a25dec04f00e92ee61f490828cff11e41d4402980520bf465a4281861a0c1c135402998a631dc33f8029180a08a464c402998a60a0463b867f00520fbc69f822b19311c3e2dd852e850331dc1028bc119f631dc6298bb909fa00a41e2924b0e1e0ce45e686d70d2631dc33f8bc118a62ee427e924b17a61c9c648828104562ef25e0cc77040a314c0168bcc977332e469c4bb3821204a25d7c1f3230e0ce2014cc77040e00a25d5cb0b05722d325d2d0a706752c76017833b214e01ca3adc6e10d0d1cf631b87338d9e0cea387c37507062f1a33fc30906160c3414dc21f248a0872014c029053618fe31f84fd09f6311231fcd090a0631922d0c6af0cfd0b262c28564853731dc014829b05920a0419e8c65187a16ec62e458780a201d2164c29b0502492c2d082c9006e0a6c140924b064618fc68c858703e61a4436a875a8b0f492c2c3463f8c7e0dd41bb873c8c7f00dc29e45a5806e053c90c42c985360a04925870f0b4a019c16483770e6630bc0da861308b60e5c6a68adf088a10dc6a342c980ce18fc140924b1a320e0c9188c9124960b242f48ce285930c241648397157d1696925873d0b4a161a39ec20517bd16962d2870fa496168667a8d090b420c2c183802d06fa01440f986910c9e01d40a5897d19890a0617e870f187230f414085e918811c3e31f8287050617a4660463f85fa48c464282270bd232aa306c03b0a79169601d83750a7b47040f9429b85360c2418682fd187232fc29e84ed045618fa29ec30906160c34101801704562f8a17ec309061609e214dc29b1a1231946aa820517be492c68c837700760bf469383c90e961b5c34981f30506336a17ecbaf0456328a14dc29b0a7a0bf22d0c205178114f629e820517c114f629e85a1040a2f2a2d0cbaf040a2c7229ec39d0c1a0c2430b830b061a14f427685530406005c10e4587840a2f1a29ec309061a08ac10f820517710bf614d820517650a6e9258309060e0a6c67a8c491a3600ec1c182fd1a1a0f2419c86d70d261c9c14382fb19c50bf69258baf0456324214dc2fd184e31145d28c670a7a0a6c626453d805e14241be8051064a07a41e4853b06721b3c36b86d10c6e1cdc3288baa853700bc5d2850906fa014419281e905fa2ebc61a853d19e6) (ReplayFast.packedGroup 6 0x3bda8e0c05708b946f63109130a36f3be477383811aed46c685380788e0f013c38351ad862a2f7c2e242d385a609f28b7c46d08de2df25e8c02b17a1452e31081cd08de134a693c00d1a4d1b86021914a8d2f1a5c3709064a29f11a48a7509b83a645ba385c00f21351b9638586e4a35300ac6b951a583a644c28c2c12520bd45f61a4844e833305640cc818aa2e312cc06250eda1da41e438e516f8c52469c38e50a58b9242928a5c131003a02fa898c46b2107420c269512583f6455a88cc5af0b891c1e0179118871b0e3402d8706a23301cc87dd0a70e95439687284d284ab09542c150a9a1523b941e88dc8a1530f5c1e48dcca137005c0485095822609ea833c2e102f2031a5e8c04f189a2f44039504b80b60daa642cc850671323e0f48c8e9a3b13ec68e500188c2482a7ffc1cd21293fd60e491848eab073c3aa453d89f614f265ac4651969011e01b80468b4b0a442d24d9b839e45ba267c1c7099d2e9e0e88ba696df12645b74d5381fa47ba226c4610899319e01b8c66889713ec2254c91861232424a3c50b128d2fc61828bf09a97036c8d84d4582e645f268dc1cf2339344e0e8913099cb140c6724d0785ea44f2564c4ab15911d8619187608e3b18a438e4cf181ba419a672c03b0671336627d8d06994301141f29124992716d48ed4c838a1e144430d4c818b5e0a6263ed0011ffe11e47fa4c7b89de14da639c06306d131c62a483c298d7145c1b547558622426c3aa47c998e21f24635837d1fc91f263e48d9c98e331c43e48d9a98e331ac7eb4c6d86ea3bc2635c38306ee3ff23e4cda906ea3682267c499099d1f1e3e387c909ed30c60e281cf0396231a4e1c461138523063918702916722cc23188c0980715b406986c90d8e197c37d874522e203ca5d4c57909ed2e9e06891f322052bde0e3862915ed1d9e31487669707034c2b6840896e702741114b6f82e206460e3819096db0adc15a89e893871884900444d8c4207348de844c88970dd487d40af9a6602bc2258681887234da225cc3106f202bc25f84c30982112c22286810f7a27045c2849b172d270626184c1093a12645c147bd897e130c2608a4514a6125c52a4681888a130c3408445097e130c260833f16da12645b74681867e28e2225c0af086634b2057c523015e30ac21b8c31068e0e446188c031a66130c66885bb16e6111469644498212041c65d43a18986130421540af815e081463d40af815e0d2c5ed814f19ad0d2e0a98151177d02be08f81a9036e058c61883470a460e5c67f8c0309f600e419d86d70ca219a436784bf0986130426289c1138626fc4e287bd18d631b40578109240a3512057c34b064a12d40938d1b0c6a071c0b883a108922ea45ed8d4500e2112c0578684889312d42248445174e1a042414c6d823e06a40db8163097e271426189c1085e48146a54c6b823e130c26084950932110409381050855319e14881f28a731cdc29c91188cff11e4633867e98c7007400880be9897000419d4c33898613146194c318986131463d90f11a21304626184c518e12ee6084922093c3142c2848c110a0a142c2848c31176e412c6258bb91856278461d828d19ca321c2f482d1190608ac6494c4b8a1614244f08bb9052230ea618c50b0a1230c4608cc11187627841418bb89863354c1c280670a12142c28281b7097e130c0d484c1098a148c61d816902aa16ec4e48c4b21e20e5c19f89d508722f746184c4b836e184463982ab2156006413d4c11898613146084bc9806e04a24f0c50b0a1227845dc8c2b1902137c29e843f194114f601d837f0a7927862858509187632042dd81b7098606a426084c5023e054c0b287d713c204240838bc92152304665890f118d527860db81a9023e0594284850b190230ec0a985bb097e27a426189e108be272426089e509be438c650833f1822125c21c8c309793130c2628c7d21e2344a5dbc4c3098a2f248788bb69877130c2628cc921e231b25e8c6950c8d2ee626184c518951b5661584e51a7a130421b86d518b62fa45dc843f087a313c6238c6309f60f1c19a86cf0dfe1d8c5e88c3a97f702741104bd1985640b464384e517d2182c0db81b10c220aac2f482e10a8e134236acc2b17f61b5421e8cd9051a17a467846d597f630ac27284c122961b545dc91a517a2332c14685e919cd469621b8cd3051a17a46764bd188f2452c5fd8c2b097e130c26084c5234a2dd45b691ad21e246a4699846319fe31ec5e883c7242d46b669984451a2146a626184c5197d469626184c5072243c48d485e9234946a60db8611055640b28d2d1a505060a3465651a599860a1c65446e38ca21b8a5fdcc2b17f610fc67f5169805a013c90c4ce39312338c4c5498988c211bc4c44bfb9a7a13f430646d58daa2fea8a5c43f185544ae0229236a23313042629105813e0f0a83fc55507e52c1e583833498070de41ba8d0497df2fbc6a68c029a930aec0ac9119062934a669484791a9113962728c569aab055490b4d538a1614246404b07960e432a68ec37f24362c1c19c4c838986131428585091905345e00e8130882f105c83f4ca5846e08a465244e589ca353464ec2291939342e08881309a132c1c19d4d0787061d2a641cd1d21e2320a272cc2b087a139267cc5470445312e2858509186730cc8788c4a883718d420d873699c3)) (q (ReplayFast.packedGroup 6 0x19b2956d2c925cd445e9568b5c97af189488b858c8a332f5c97342558a3209528afd2f30456457a979cdcf04623aca978ced51c0608a47a44d6d846208e47564d579ada355a6f6cded1d6a08c46e952ef846208dc7594d6d846208dc6b652cd9ebe38dc1148f04a59344842c450e397ae44ea65ac1cb19692f5e89092d0812f025c5eb4e9b809e014474d4ff389fe13ec7834f2589fa14042818ff29e173c941158f0a9ec300248714191838e064265cc625197135667cb8d9307063ea25b3d2cd16cd355e6ac822b1aad265e15b89969abb08a47b04c779aba31dc6be4ded845637b2831c04f0a0200b483181f2a58f2c540b451b18e9600bc8d852c5844e3f426b0c0371ac13d0628081f29b0336041158d709d933d041158ec8a55f4abc51682ef16593b7e9648edea27b189460647438c4e1d0c89e52af85ea0b9c5124b0f85722c3a953d2af258d4a7e31292c49dbf4a9c94f4e0f9c1e08dc76f4ee19c223d3c1148ee0a5db38bc7e6822d1eb9170e31185c306314abe16092aea5d7004c00f80c6a5d3157471752c58aba43f2955c21119e54a1692c852b18192db6295858e93332db496282c11331351694292aa91731fe424c88b890bf212445287f71132217c45b85af09363512973c62706314ab65ac8469136d265615b82c113294a1695682c125094b963369115a22a162a971d1a720ed4b861088244a5bf073496ec62521f94b6e237847116914b660e992d78c52134c83c91368b13189c2c452d5811a45da5fec50b17f949f6874927d21a9040e0d181b302054b4e17a9136a5a3189c2c652cf811a0e6a966c46f1379256e51e846f12b54b2e196832b07254b2695381cb038a2582922c60902ea491417152c794420ad44b252c596da2ca2955d2ab0fad4396310846121ca270a891c1d10166127489145c397be170a961c39f1c453ffe0b88ffe80a7014c0f252c18166126c70648e9839607044744315857a0c52732ce651ec60a2c76352bf83a6134a076c0ed06a5420e31085ad08c2420a959d2b3135947d68fa92bf125e0afc46852bf85760af447051f5867a241c16088caa3bf47d48ef892ea3eb47d415e82b7120547d68fa833ca437486c821435580a60d525f3c03d0121246695f8be705820ae448c52bf925e238415a8920a34b188c8d252bd8342136a0ccc1c1024a066295dc1c505e646b295cc46315492a862378469154125160a58944a56f1dc46438440a56b004c00f80c0a5670afc56552b183460aaa950cda725423e92957c959056e2552956d285056e1ed2955c87f056a212a922c6170c2a044c922520984de2c7a4efd2092556277c4f352ab88de11a45cd49df88c2277a954c51706dd48d606e840ca35b188c8d6499b93360adc4dc4e8d9d1a48d2953c1d3038e07344ac52a59b4e3f841bb8ff8a547369c7f0838320254a860a78e82a4db324c23351c9a3922b5a901c51706cd409e93689d088cf480c2334827904e409c19e82c10f61209e413887f057e1eea94fc9b7038228c294ec2c1057a260a94cd299252f4a5c94e846111114a6694c88c2a53b11ac94b529b857a2c6a548c46b08c22a4294cc8b508be224294bc8af08ca223294ac46b08c22d12949c17102de2cea8e3c1c505e60c548e3818a8137026c04c81bca523011405f44098b5a0d24204844ea51f152c110528d814a06f25cfd28d173e117c5be528d88d611845b8528b801a005c0635289894e122a852c4b7214a133a3b5c49902e21daa531c2b914c549a62a5821e9fe3071c0b792591fe20b2a2f9c1cd24d21cb43ac846f0c4204d45c385f313b94a1e24e8768a50b1eec15c883ca5071bec36452818692134c8f09178a30b022409e9036862b07141798314a1db0af48764d45897a35142e49184a4ff0aec19e527d82f2088293dc1ab208d49e62198396a4ef010c098527583d607bc15351858e321d4a5d4c50f0a6d12062be8ba8880f12042035131802a00840635119826a0734158918497a30cc419684548be72f4488c45c7856e44622e1c5c70be6170a640c1d909b91d5e0e388e8832716bc88c826f22621d5c0c986ad190106460c884cca4e702dc85e527181420882937d0131fc20dd47fc526d96c611c45c8526b9f523e741ba8f9697d712e45f5526988de499e31084d2a0bf05241564bd197a2417a5f5c30317d543ae87583528323424c0c8522b80a248ac3718072a4cb356c71683831c2d498e02d840ca4c30be413e41f78d2e07da8b7d16f16f211c45d04e8d85820ad45954c6d98da3bf273fce7b1cfe0dd47464c6d98da3b9a893c0b7093a449a92fc1351901449e0e382ef224d49760928158a4b716b422752598c4a134a336c625099505660e0866d02b1495e2528490881306742044b8783f211bc5c352559aee3b9c1c18efca4a714245fe525180764162927c46d08de2d32925c5af05721712922c117037943b617990ec86ab14341aa523782920aaa913c0190121488604e8d8681db40c407641f78a1a07da90dc1a308b548660d1904285a7045c169520b884a4852904cba113d6118c5cf5205937a2d041608b66a3bf24641598906919b477c90288cb05662332902c2b9057e240a8efc921067a0ac447051dba3b60cf455c82b91319476e8ed82bf0566266a8edcb2b056227aa8e4c9b9057e2d7a77bc09b017d375e7778dd70796) (ReplayFast.packedGroup 6 0xcb443f806b083221cc23084d30e5e19743a291a10b1d10661968331082f04fc22b406b90fe0dc443c862503a215b4195832d065e0cc43dd914b08de01a403587290e5e43f48f186f50cba1d142aa853b1706483c2c780ad012a142427c83fb082e110c5f681f7170e20f220bc7bb10fe21e43b9832110e6113425388750832105a9bfc067259621a403692130f7541fe43e907f0c4a458c43c507f8f1a21f49c0937910e215b4069832b065e4e0c43c937f096203cc32f874f20fe16329c1c0d303a203cc32e872f262646d4434808f0f76452c43f5381a6f221c42b680d306560cb48b1887903a203cc32e865f0e5e1d3c989858f236a148c1cb8868a6ff070c3f3537d8c5a43029bcc58126f14dee8ba8874a6f30cb419780e7082545fe2bb840aa153483c8bf8cf2a07b039c81e44cf84fa1dc408b9046831f05bc0e3862108c2133c39687290e561d6435b867720e2063c14292009baf42a46eb4ff39fe611c4235898a9fe72b8c23789829dcb11ac15e909a9c2b0aac28d85b5247d37360e3849921d5150e2a18dcd006a3b922a1c033007638522a0c5410a86186a7cfc3c91f3d3c9625590469ddf0a4430643b781c20eda776cf251fe63bbc27c8eeca6ef0ac453e537589f6142c6425373879240521dbc3b70d311836281860ca677037499d50ad82e242b29b8d0f107254dbe0e3849906a54cae9798ed8a62f157424e8bd6a4cf0744933505f8b6a417a0c9c52b03251c3e285870ea46f05542c351cb809e490a054c0a90aa2088236fd32b0dbd1b8e3718586a2a3073c17a80b122a144e689c80ee8b4304d42d09236a15b071c24c90ad239612128c7c6c90df615b4069918f01a61b24363865f0e8a03c498b80ad0aaa0fe29b6c0b7184d0b2e0b782caa6d7157496853699d1a27aa077c0ef032a03d2987c61f0d8a1b1c3ac8745261e17120c9c46b0c4a064a9b3c0d32439466e069919b17054d961a991cb090d4d8e2e790b0a22b4454881528d843a0284946536188da134a606c56f0c4a3034989535f8c4a46ac9895191838646429aec86d10d6009a3e1c7c30f82009a9add35b24fe27529adc2bd0582261213ac10b04e94d662a283c087870fd41e183fca6af13c429b5355847237129a9d01520060f44714530789da14da7a9c1ed260d386e04781669b87370c7a98eef0452386a296c50b0a594d460e581cf11b94d3e0ec8164a0f34c4c83c92e6a69b0c342bf861aa697144c1b3448f89ae0684219848ea693129426a448f891e17f426a533f8956474a0bdc17b267d4cc601e9330a68f18dc1a65345875a0fca9a1cbdf0b7d0d862be836108214cde1979336a09b18042ff904ca6831804205533f82ee009a98ac3b3095615841f943b9884a47f422b86070b6206ac0a384f70772124a944c3b325114af6316931488bb0d642be8410881b102c206860f036611728bac17d22e9495e31684a5257a495a99ec5d109ed4cee2bb8698a67303742084003897a12e400153378a8a13da99ac5930c354cce31684d4a0a7414c1d546dd813e45b2001c6dd0c6e1bac36783a500060ce2998c09f004d4cbe25d84b702a211d499386ff0e214cb604c809f0d31490625e84bb24814cae38a84748ddb1bb499348c1830a4c9c460849ea653061424f5327897212ec084841ea64b0e9436c872087df0fbc06250378c62135253ac051069d09d62d3827480f701ec81b444fa4b229d422750898aee42248ac532388e2492a62cc0a918b1147e032851ea047408c101451f8a3e0daa990c5b108b54c7e0e081c311a9443e2e782e299af036c8874cd599ae33540de52e38c524b8a98ec5f90b894b8e0e992e2a6370c640ce86c50cde47a298cc34723f14c5e2b6858c8e9b073c3a65315895e1352826c357209a06cc208474d8e9a03ca92dc13708d2496a8f4c1c923d14c4e312920697a7188415e8bd313854c461ab91f88b7b187c903872d0e5e1d643a285bd261f17e42c74079858241da03bc079000201da1e1c54507854c361b392032617146c30d5309990614da547c56d0ade2a3a983c1eb04ad10ae2158440a60b15bc5b65303839e0c5a601c1cf0c4e300c18b46a38ade1634351824896db187c5b652f984224be2980c74d01e1170e0e785c2a5ff15b4871517d8b5a11948be5151a2a203d297ed0550ee2413a942c61f25094bee1028160a34f188c0e9907708d6469a97cccf3235e1bec353525f8a620322057c0af1a7945963139165062533a63128ce8a45f00ac91742558a9609527f9c5031fe523a60e488e8a4af173492b52378572497a8bcc57122f11c9e0168726883716d491b43298652106a670c4bd19c1470602d91c0a27b44f492c4ee196f22ddc24c8a3e97273b845c952f79f5637f41eb8f96a59308c47a14ee1971e11bc4e94eaf9bfa22ce7a182291d9922b61ea8dfc8f9b1f3445987d48f9b3abc3e6846911593abe23784610f8d37966b68ee09b93457c9648e2f04523bfa6e1cdc3046e08c47574dc39bca08ac6e44d6d9b8635b26aecf071aba38ea6e1c239045e08d46e14d6d9ada371c1158de29adb08dc6b64ffd9ffa3f5c1bc8fe498d7016c6354ffd86e60dfc7fe45839c52400c1e58fe08a1f143c2c152f58356123a711c3c71c454bce1148f4a975f140c01d8baea59b027c1f480c69bdb37b496652c9a2be3d7229fc6250a7e)))) (q (q (ReplayFast.packedGroup 6 0x1fda26ec32d0662115c0d184dc888f023c96544038cee1b0c89b43a9916a12bc1d48621115d0ea645a87f109e613bc25784b3115e4a6444a846f08061f1a14cc2990752111c3f844e989661faa223c3a9095e1fdc23087fa88470cb41978331201611147fb43a9895e0ea427485eb0d62111c05b8422888f111c35f83cb0d591ac623084b3113113a61d4829909e613bc2579297115e11bc31087c71d8222bc201c4030dee1e52201c4a9115605c424a832b065e448c05987690bce20bc1498dd6875312bc14c8403075212a445543a9880617ac35883a90d7e108e01084f30662108c2228dd105ea089c03582211bd5108e01084f3065a372c11382f510a2379a1d4c4230751117e7ee84451fa9108e0c1832d0846111421e82331c89108e21e8183066208cc72443a988be0cb41988447012a1ab401a83cb066e1b3c36c86ff075213a47e284450846042421e8e708d5b0cac19683310d591ac625488b68d5b3ed42228fb08807230c2f5829908061ac435646f781164b2a35fc32d066238142228e088d6318a40e3849511522f5c9bc87a7103a12cc44d80b3239d1ab6196832f018222d423187d71152075c9a0831e890f02cc5d3440389660a6424a84031185111e196832f06623eec2228fc28807226c0e381710806121c22388b488070e7c0e381710c520d4c3948717116a1bd4201448780d62072201c487090617dc2228402888f0e7c1828d4b0ae2036c37b8ce10e32111c24142998bd61254196832f06622fb45e88457083216ac2ff86070c1e04cc0d581a30366124c2098d1b10960a6435886ad117622a43fd84b3095e226c461839f0d7d1ab62f5832d06622fb420c8bd10bfe115c0d18d1b1f3211bc3d5841908de0cb4198845703660cbc5e8860f08261f140d5860709261f2c2d5813310960a6435686c10d62071c0b88bf1109e1eba7ccc5eb1eee2f442d5832d06622fb420c85ff08ae068c68d813310960a6435686c10d6206cc197860f082606ac30384930f9e22dc45287f7038205c44278bf110313dde5e885ff065a0cc490c8456909f2acc035484b865a0cc420c8bed0f6a212c23784af10911afe39886bf109d3b0625988949cf70bfc182806b0ffd39ae0588c2687e30fc40634daf9c163f446d6c2371db92f8601d850317c1369611b8dfe97c30f1c5f087629b2b1a2c14b869500a5363e105878e9acb002c37783aa9a370c7c6a2489181a6224441693790ffd160e195832f0b0531f621e84d8963b3e641418f769123034406d878117ae20b2428c06b0441202e035880a8f1f0cac19692a525960cac4148b1d1dd621443c7832b11223e62428c33106563fa41978fdf1052009441f827b1eee0a2c1378e7b10a211e421e8fec963b4b2c4148025163a31f441f827b1d823b3c157829700d640a47514c7da5962c744148ecf11221e3e965806b018209941318d8f0f1d2c769658829163a09741328267101603043c782f11a3631f42b8825f110d346e13280c104ce1e3c0e78891062131f606880c10d921b0432f9099048e08a468d4b1da59620a44478b1d26f201ac12d888705e21e3c44893670ada08dc8b24b1da596223c83f8d6518fa20a4281880b0ade363c3c78263230a03043df82f103960aec18886c121322c74027804b0491363e965880b111e03ac13590730f7e07249af816b111931f6012827b1efa20a4141828b1cd620fc414826f10a2140c196832f066210f419d8c7d0dae194401280150262052c2c34d659af636541978da5066236b49658829004a0a441418d651b1e09f4163885108f210f46d7507f805e00ec6bd4891857a224243cd379103921ce24a849710e622ea43ad0fb00e9143623c923c80a71434029487181624672404c26301811f9e2b7929e81834af443c80c1004a006c010832b002a0cbc5eb887110124d7443a87e7038e42a243ac01b002a009401080c117ae20249ae907f10ea4af443c84990fcd42a68d09012a0ff12ac4394bd7865a0cbc91a4809901221d443ec4a910e5202695e887110f201ac4048497073e352c37b86f50e321ca43f3884f8e8217c49b740c180d609ac00d8015004a0084060935d0f1b158c83f40c197ae030443c878d03a201ac404832f066202d48ce90a90cb2084437a884f1a964dea060c4af078a21cc43a825f10fa21c40608878a3e703448bac1d101e12f5e12f887090fb0cbc12f921110e121b60e891f306a50b260e88bd684bf0cb4197917e80d701ac12f806b10fa21b443a887309560b22436c86d0fce45d443c8499038e4de4438806b23420b2443ec26110f90b2643684f3059146862aa856310fa15b45eb517583ba01aa8a1c4a510e521b6010832b002a0cbc83f886d018e421a83fc32b065e404e25983f2970f0cb419884bb097a1f1420b889c90a30cbc198885122ea222a462c84917da22ba3d0c7a10f1e14ac3ce846b202521fe43f88c30c4a231243fc61f0c4222fa035c25900d521ce197833118c121a62b692dc80d70974035483d8472483a3ddc0bf07e91dce0988440818321b43c68021002a0cbc92b87e7018221d405992c280d74af4035886d0f1a4de4438887d065621e431287730aba450a3b9c78d03a215b4434887f0a7711ac942406b90fa4de4438878d04860cac196907f00ce4dfc035886918f61f22035c8790c4a07442b680d30656) (q (ReplayFast.packedGroup 6 0x148c133862101aa009400d8021002a02441a4872d0e521d6437a840704c21f2c3da87c50f86171c6a5845e84c30cbc99188470f0a210c420806d04c1101e06a87bf249620fa1d4c1e9065a09a4198832117da056c31080d500360cac00a826701220d243e4872d0f7e20fc3ac82b90b5e1702190c32d066209a45f681e902b604cc43e832f064231ec20683a901d6188443e80d5080e452c26587cb09321eaa203c0d506560cb493787290dea1cb43ac862101aa1efc41f8887026a0ae492589dd20d600ac2f9922b22f10ea631084b700360cac00a832d01220d243d087c90e5207443df888f1116124c41f88870dea04d42d7856d01a6190c2038738869303548a592670ee90c86196832b072203546c74299981a1e52134c13304d222c40f4815b09e613bc3e381cd0532225406a84f306560cbc7f090030aca4dca14cc0d506560cbc25983f30aaa0a64434889c85330354196832f26f248d440886ad0f2909a6099887d11560354197878d04be22541a4889c84c30e7c6d141e9895e4df40f4415b82660354196833109ba22bc5f6841910921f3c15c829904c221fc45f87f702b619c43ae85c50a562234046878e82b710643e781c1065a0cc45f68849026a03540ad426184c2072c1344261865e4cec45282b9026a21f445b84b907520c84130881901b6190c0b887f686430354190429988321f3c196833117da212415c813510fa22dc06a879d03920a64190c66b02b7120c0ad429989720a62099c87d01aa0cbc274937d026622dc190878d04be22644528349873e400a190c4e926fa04cc45f832110fe0ea443e88b70b5a12ec1978331088e223463d852b200e403c23f9038826704cc010832b002a0cbc1a484b30f750d2606a86210c76481c39a86cb0e5e197443e834903a202c48ce858325a601aa2c1c0d5101a1ffc2c1881486930354310863b240e1cbc32e81d10fbe1fac1a480b500d646743ed463b826621f43cc84e901aa1e043bc8499031e43b43c480c1059f075c384413389d21bdc9be8133111a04cc274937d101220cc15e85ad01aa0cac19687f72576148c04487c8826713a43588133059e1f7c1a4c0d5062b188495f87350d96074c15e8318859f035431092bf0e6a1b2c43e82cf062a20c2167c0d50c424afc39486f50e5a1c3424c90ed059e1ffc9bc882d08120d242b6839f0d7d0b3e0e9862101aa0cb4341863b105a33c429d88348267188427481d50b5a21f406a806b01821c2437c813310621f7c41087ff0d064292099c6f90c4216b425d87190fe61f8c3ed81730b920bac10882cf0d721d4c2b3857102661fba38cc62101aa071c38c818f102a18ec5eb88a0831f0bb424c818e8e33071c06a88050c762f5c42b470985f2434a358c6210dee21f406a8021065620a444587e905ee160c85e8883015a12cc5eb83c2880b074c5e943498e521bd4396870d22fa0d240ce840482670cb4197813289d313a435887b085331fdc1d4879d02e20a6432146f986020c1440246b1826e13a443e80d5004a005473d81310fbe1ac441887810df220cc31088910ed51ac62748015004a04c437c88330d62098c41346f9888600941959143095e10aa35fc82b0f1a20d2358c1cd21c913a60f484e901aa009400d8021002a12bc25984a90f561f3c3e187cb0c42160e17b927289d30354012801503d212cc098913109d217ac09282f71ce913a606a858309d11ab60e8935e8d070cb42b78571106a33c4416467d89de099429b463b8ae24a022fec2b7234d150e0e991a5210616bc422426984d2030226ec32d066216b42d788c489b31e9c45480d110f1124e17f830510150a6606980d10531120e033878e87af0b6c16e81a10bfa0c7a06ac0250656005419880d507ae10643b9445f80d61eba211d26121a50f5e1eb8423088e4a62211c0d509b10f5e06a81e9804a0cac00a83310ee5035606a84b3226104ce06e841281ab03540f485e702650ea617f830500d62062190c56d0ade0a664529379103107a625984af01aa2264230889a82670cac196833103d204cc14c83d1064238620f4c32d066207a421183cb1c6211147104321888a384a14cc32b065a0cbc198845e82670f5c1e4813283d30cac19683311fd611147ec4133865a0cbc1988e1d088a389206cc535072103561d480d5095e1064012801b0042005406c84b30f850366259889908de226a06ac32d07522f44307832f0662115c0d984130356181c249884b060604cc20c8bed05321254190832b01b207a443f86ad0c76070424188c3117622a49b7839f0e52150c38b80d4890707041e2832f0662124c1368321065611bc45b88a5117e05c41cf856d0a86035442f871f05be19f417291e7106507a67bb83a881b30cb41d48bd10662115c0d185ff20860a641d484dd065a2f44307832f0662115c0d984130356181c249884b060604cc20c849506420cac31d81c101b2230c45d88a9073e150c06a871b0e2e1be439491af06a62074314806a81b304cc195832f08de22dc452839f0a8605c425c81c106060c8406a871b0e3e1be434191af01a62064130879c81ab05c40f48741090617dc085842119c21c2406a80d9001518ee0f4832106560cbc3e787d70f961f145c38621038e05c41cf936f0a861ca438b86430906035406c810b0c76108226ec4dd0d5b10643d587fb08de) (ReplayFast.packedGroup 6 0x4c2a1c0bf0422150a31dc2ef03de07b4874863b08be213231dd0b50b8d18c624c87408b8f171c07a801f0026084420c863b045208ac31880bf1c0d18c613381ef03da43a43f080f503de07b487488610ade18c231dc4191db118c6131918b109910660f781ed21d210622fec24304d5171e0f781ed21d217f442e86310b8e2132318c1ef03da43a407a801f0026098c05f87871ada175413288608bfb17f40f682ef1e9517f60f781ed21d210642f9c1ed1d5a07bc79c8f3f05061f722eac56f0c4a46e4857454383de07b41778f391bc602c43c585430f0609bc3be45c783de07b4874845f1e95162605b87908b0718c4894454383de07ac15382a5099717fc0d1831e8927075c869441988320bac17b87e08833207c17787dc87e318942b6910d241d0cbe72782851d890b6e19f83fa858f148c10641e9867e0e5a07ac543065e03d412d82590f1609743cf82c70f0e07a416d879705ca440424c8776858f0cc43c9856d03a6007c0f6801305ce0fc487140f581ea03ac2a1832f0662007c0f6801304ba096443d886f058e0fc605f915e858f034c2b6862503a216348df90fd0e9e02d432f86fb10d603cc5c1806706f60d1c8ad886681eb150c19783f1058e10640e886290662440489b92d70b121b1c3a286c90cbe07b426580cb1ea6159c871858f0aba457c2918893015a03d40338492899707443149101226e4b5c2c486c70e8a1b2432f81ed243a03cc8ca80ad00ce224c8af858b0a46124e1c2917711091066197830f09250b1e163830f0b8e097420c80d30c5245ac05887f887e3150c197858307e20b9416d825d10c10fc619785430b06440412e83f110c207a426545c78662097445345838c5207441988583220244dc2c4885503d2227c24c87ec8b131b1c3a286c90df6197c24a856d26ce300c97f918f207e2e0c2c783d900ce0d1c29183991101160e19882e505b621540f68583237e08bc11a8eb28b0707b411682331d65150e1f8832f0662228c12e88bd04b2096c43b879b0a860b9417382db10b9150e0e7856d03da4d9c97790e289e7405c77d822b1eb113be88782fa89d30cfc1c844dd9d7e3b341428e4685d31e2c3c382e90eed13662c491211759132e45c88bc89270b9416d845f0fca0bbc426445f85ce0bd43f04403839e4b9a1f8c32f07e207ac0f684030c02095c0d284ac883321ec1738860880f14ac9874403a2520fc216dc1ef03da0b6c16e81ad0c123d4a1f8c32f04b60cbc95a825d07e10cc607385811ea50cbe197833125d50fc627a856507ad0cc6198832f865e07b42f48dc887af07b46e443318026007c05f84070662201c8c488170806004c00f80bf2312205c3ec80ad065e101c1988b6f102607a417d432f880e0cc4403801f0026106422f80bf25d60fc49669189065e205c40987fd226e17341eb86c509161d64212881b1386203a197c1ef09ea462440b927d0662201c3ec8499065d120e133856488bf101c0f6932b08bd11fe2b681d321c5117e2038e06888f4bcc7034419880e3b64203841904563f3220cc1ed1e96101e198880705e21ff21ebc331100e0af440d43a9893a4402198c331075220021a4c0b11bb637e414b8df286630f5c3d681ef03d6417c407813706920cc4401802303da004c40d84690fb204c43fe816f024a0afc720925d045239521ebc1ef03d60ea4873880087530d24198880303de07b440d87fd04de0acc7b18f371d7217a41158f6c86930cc440182ef0fb10cc60f781ed05f20f5a0f4c17d03d10cbe40187d905d246248808816865b15ec12b432b8ada056a14cc03918260cea134d2a5053209a41b98da08643165c84342999b3a09a61bd83811fad09867038fc9030a39ca12fc1c7038a070c49641e983de07b42ea82e282b7189c60741339d9e3eb41158f4481b307448cf40d59b02365a060cd5718ed01ae359868c804b00bc43a402182e2126c17a936c802b005401080c1004a05ac4614025802a131c0ad887f01b2005409987a703d222a4010806b103a00943eb81c910fa22ec06a88731a96478426641e9898e056c12f887e82b7005409987a701aa481c397865d002a0084035881d004a1f5c09987a70392467405887fa8043008400a815b03d2230a0adc133002a098426c815a84c3005409987a701a607a4461815b85fe0c3c00a80250fae21f445d80d5065a0cc4314909b1a8a2fb445a8fff0ff504ce00a81dd1186005401287d7039a035413180c10c524afc01090de81b31e3444d4025802a21f445d80d526fa230c012806b018220740eb833d0e121fec43281c702e2126417b85c904224084266402581aa00549be88c30c524afc39a86cb03a60c5c010c01505ea1fea00ac0d5002a0084047878e8043005420c81e902b604cc06a888900421e540e892670e5e197401291a7057a20ba012c06b102221c43f84021804204cc0f4815b002a106443e88ab0c4203540ea80892076047c3f8882f038e05c424c90eb21da0b9486980c0804304cc0f4815b002a10644448845004a036413080890041098644e80d50f2a0744896926681b303549bc85fd1022030413288b104c614ac14c402580ce008609980150832211444481e902b60cac19687c90a4619f406082b70a85006e37f8420802b0c84196832b01b20c843c6832d04d20cbc198840d17da07a40ad887d0752))) (q (q (ReplayFast.packedGroup 6 0x29240b8860b0c0612542f78b53057a188c8e3828b0f3211e465942ad879a12fc1dd8197112e056430c860b036e180c0d88611149217a434182f7195a0b7c28a8b37055a48221e6c4bf0776065c0ac860b03620f3408f8c8704ba29242f482f7096a0b848fb8bf8879b13042618cdb098213145ff84bf0776065c52485e905ee30841e68ce68ae3313c23c8c5a896b165c2724315a6b62d544d782bf1599065e18a819702b20eec36a8571081309744fa4315832e05641dd8a4d062a099451782bd0eb90c560cb83bb02b20c541a4c265145d0c5618a82f10eb90c560e982ff0f7a0eec52685ad0c4211842608a470c2a180c25a84c5235a1c7429186c10b3a1ce45ff847d1a49065e1dd84c1093227040cb8b51171a1304230831515d1065e1328159877613040cb811f06921b540ac875d08121e5c24c8b8b05ee1af45a885fb0162098c49e46bd898231bc96c45fb838e13045c6846124b21cac33b818b02de2cd417c8cee8813047c25f84c3170a2e3c17b856d0e762e442d6861f081213942fd4409897e2e3c08f82f70ada1cec5c8861f09862e142d68523081217ee2fd8263018917ee25f84c1171206dc25a861117f22e8c17c8b370b922fac2fd8b1f0d7a45248384409897e2e3c30f856d09862e14058893f0b1e1d243a38cf50e1a1bd42048b628e7712fc2608b8902e22e3c5a98d07038a1b2433d818b09ca148c3a14159832e047c1dd84bf0f362e3c0ac8b530e762baa0acc3bb0f360d240cb811f0eba12fc4e8879f05ee130c08c84c3097e2e1409b84c1171205c40ac80b104c624fa3cfc4bf057e2e423cdc349032e047c1dd84c10f2e12645c589cf0c4a118c23d875d057e2e3239dc4bf13a2072c2618b85026e189c17881191a9111ee09b906a86930eec3de8a4d097e29242308d32832f0eec36a87a10f36292c2b6862509820eec5238797096a1d7452684610b5a1e7c4ae87a706924394900847b032e1cea3d3c1b7035218441598a1b25f60aaa3cfc1cd057e43923cdc79b0f3e30aa3d0cc2b0f360eec25f8a490f3f0614604479b98561e6c5e383a08f371e6c26084c5213a348a3cdcd2d08f213041dd81b703522ba40628a47024a273c04481608f330bec3ae828b19760b441158c9e8ebb0eec25f84c11b111b561dd84bf098213145bf8b810932290a1e6c3bb097e13045c48a4908f2061c67643bb87761e6469143bb8f320f3c1e387a1078e33fc3cd83cf0daa1e641dd861503760f3460487a70eba1e7a3d3c26307dd1e7e0db861104d6081c67a82ab12fa33423cdc799077631741e646d58f32348c1e38cff0f361e6469183cf0776130c26286d5181234442b284ed25160dba36ac79b0f32348c1e78c0922560dc469980af0daa10cc69684790212111461a90648f3b193c3b74799998a1e621ddc79f098a13043ce83bb1a451e861e68cff225630223cfc3cf1812099c062479d8f3613b427a86828f371e641e6cd43079a348a3ccc4c1098a42746a183d918111e5e4e087bc8b33166499a479581c2039438c4793822249da1ebc2470bee464a0c9c2b3032502fe0cf85e9003e004c05f83d68f2318942c7478f80ce059a3c6c1a520851e2e1e08698890f12742434789884a115a09ac135026e014a3c3c26505f51e16312913e8f0702c48b5478182fa466203cc7350d9601e228ac1f50a3a145405747339e723aec1158f7286530ca4399477d81ca009a3bcc2f522011dde21291ed095249ea3bac171038e4d923adc001001204a21a8c75b06a11dce0e393168d2f0724036911316d9014e34b80528edf00ac5f145178a2e4c2a3aec20704ad005600a93308ea7005499e43b9802a0ee20bdc01502f51d0600a925e8e3f00548bd471b802a4b1a240c01509011c6600a91f08df3005483a46f7802a432235fc01522a91ace00a8b028d6300548594683802a43ca2b9c0150ae519f600a876e819300540644671802a40ba335c0151629051e00a8146804f005401344f7802a13da31dcce3067917f627a84f10f9917d611582371bb117ce6e082311d25171e24c8af68b133c3c1148dde8af307349b0454383a641e2257c629257d129627e8c6680f704ec03d448383a64d421dbc579076d117e00a824301ea43ba076c1d101d91026232840888330c3c95343498c4240020b9c17322cd037606e869885d302d42ae907a81b3189406c419f883207bc0f690e9033e1f8407a82110be5067e0cf81ef03da43a407a8243003e004c1a4845f05d21e1c05f8de5042209ac6f185630b11117e2e3918925d60d240f781ed21d213d4252884d08be120c6f244a583da35b407a84f504220bbc2418f4e86930c3c131819f03de07b487480f5003e004c2a18786833f171c85a863b01d6171c0f781ed21d2007c00985fd033e02fc1a48de50ac6214c25792c086931294335419f8cd618ec075801f0026067c05f867103de07b487481eb069220ea252c0eb003e004c05f8670833f19ac31d81c301d6171c0f781ed21d203d400f81eb0026417c05f85f5094a067c25d8c8d04222162252c4a50ce3070c07a80d103da02c46b6823e894b18b40f781ed21d2216c42c84a5026e43643db45f58c5a07bc0f690e902de4d2442d419f81ea03441828643033e1b0435393030bea188c123821110c517f607a80eb0bf919ae07581ef03da43a442680f5003e) (ReplayFast.packedGroup 6 0x1d262b792e080f301e48a5474381b6423237cd0dd0a8e0fda36ac46108de276a359c42525111a0621284a72429199616887708c9b140c928445f88be095a30dc24b01510186030805d02c10df6028837d029e00ac03a410182020582286c3c70a19184658b82b9138917ee05281608b972b5417c8ac48b33183c28d80dd06d5145e28b815502a2390228bcd7102a6357a045c08b0a2d161e04585988a83022c2a0453981164a3228ec08b2699139604593088137022c04d44c581164c32261c08b204513060459050897f022c64144b5811642e2200c08b19210e3604586f8822b022c08a433b81161aca0dec08b210106de04585ca8363022c837410d81160432087c08b021d065e045861a82c3022c0de4159811607ac2eb85df0ac2147427b40ed89f60cea057c09d1aa5022e69980ed0116111469680af085e34da076c0ed1a7a05841bf8c570b0e0582076c159098a0e34688408b81da022c6918d4d096a315c64e8c0881db065c26184c515dd022e200816106e605640338197015e12fc261833d15be2bec3108ce30116243c07680b1141906a6571846115bd05863088cfe82b302bc69b815902c210e45e2416198ae00ec0ac816117b606a40cb80af1a6e10bc5ea91330dae19a45dc84e483530dc40ac81b7097e130c0d4816908ce2f6a0accd33015e34dc217816118ae00b40cb81b102b210e430681971a021304611864d0cca2ee2260d1cb246e304225ac0af1a6e130426290b6869705c46e641bb87da41220d8c371070a0dec69e85fb1a2105860dd81b7097e130c0d481b10d02047c0b0834b06e214e21a5c1a9036e1a045df8c3f037606c425a834b19a9161e0cb860c896b00b40cb86d5198e12d432686650b0e2ecc6694587815e10b469b44b5805a12d42c38c3a8dab065c0578d370a0643e42178cd28d03056460e4615805a18548994667a2661d0c36b4615a14e12d2308c0af0d01139621e8bb0896b00b45de444986f61af21d0c8dd11b2118447042ad801a46ea147c03f011e342a0cbc0af1a6e05642f5828e82b302bc21e8d36815f06dc25f84c30c220ab41d08449015e07d4155815919a20ac415f8b271652118c36a4159889210fc1568d3d02b20f1425a8c3f032e331a25ac611036e0ab405781f50556112469e86d50b760cf20cbc4fb032d11261d08c2b0892054c6994449855a30ac69e8159078a12542248cc709f6110468c8ca9096a30fa224c159067e0e840a581bb036e12fc26181a9036214e21d0c159037606dc25f84c3035206c41d08449023e139419f81650a73119c66a44e58742315c1568d3d0892011c654811f0982130c66d8495088111261d08611036e0ab405781f5055634f462b84fd03c627840ac83c51856139421f8437205a2fd46638cd319520c8c9288be10b4e1b3c29c8cca874318440db82ad015e07d41558d3d18ae27840ac83c5074230ac21f902d0c2a16ec19e8283195e00ec68e43a18c2206dc15680af03ea0aac69e8c5709fa319c14892290d22041433383a108911d0e32885868e3b0e0c306467f83ea0832301c6d90dfe19fa224cbc9020a09ec224428f851e180c60e828d1841180e148829319850a3e61f8c19051e310a156c159078a06dc2618611098a180c1b8833f055a1d0c3ae871d21e20e343a482ab009240b421b87630f2e1e6401d8ce50d9e1aa43cd8bd517761e1c5db479ba4861b523cccd05178a055401680748f2f191c32886a90dae33946088caf1a021e1e14b828304e91d8e0ac83c518be311c6198d5517691d763a182ad02b2180c19f8371078a125426184c10856110408280191a321d2467b8c2519620a143668d148e93130c262873a8d9b054c01c8c1f0d990ab61568743868e1c760ac8603067e082c1c942ad8e3a06dc2618611098a332487882ab055a40b465442ad8c060dc40ac833f198e332415684c5071a2efc3a18ccb078a00bc19b86cf0dfe1c743b1843719a51d0e0ac8d4d07d2322c66f822b187d1c760ac8603067e125426184c1098a10ac00c871d19921cee289836e8e3b180c1b88159067e331c1e28c1d0d9a1b5c3288039041606c40dd81b7035233541a58587177d1af622283bb18021082301ccd10c0606dc25f84c30352119c341c20b02d1180e62f86110d0630b40d481b702ca081c63f85fb1a2a0aac301803705221af418f82f90bd209e46a88cbd1b2a3d02341c2070c2206dc15586828dab06ec0db81a903623354341c68318bd1af60dd81b7097e130c0d481b108ce25f466a4683887e40b430ac159078a341430a8cbc8c33140c14881968c2b140c14181968c1700fc09845fb898613149a5457189f62c1a25ac28b032d0f3629984f68777111483242ad82b20cfc24a84c1098a144c85580170785065e9289187185d05661dd84bf032e2bac26084c3079a336c15684bf0776065c5c48159098a12d484e8d290ae208ac11a860b08f2339c2fd8c968c1713042618cdb19da327c2fdc2d1013a097410e44b5896a17ec6a68ca518d208c461b45fb9a5208dc2b844b5982e2fa4605822b08f22fba1e6c4bf032e0eec5c8860b055a180c24a85ef02b206c425a83cd1a9a0b8c3c344b5832e0eec25f8a49086e0e845e385fb096a2fa22fdc185185512d65f98be4879b12fc26083bb032e2e240ac857104ca12fc26083bb032e2e241568d29046e)) (q (ReplayFast.packedGroup 6 0xc7418d82d7053649a4129819705461fca583c5cf20cd215641f885526a92c0e04f83f28fbb1f748614afb873a0f7257bd31115e52ba619f91c2821f03dc0874adf849e4a3a56ccf431f5608ac7664a7d9d6a08bc76e4a638ade22aa523c48101b9286e2b792dc93ef226413e483f9bf23b1c11b8f94906b20d441f49e19df238a41198fc69107220c7cb49db8902102a43bc2331c75213e71a884f203d1eb67078fd28f571eac43b87ac80a7111402949959e0a3a3c1458f8291b33dc41458e7287970f2c4ca88d8938b3bf471682372031270e29184e890ef08e46d6487590ee21d411b82391db1270677a83d11dfd26ce6b692ec933715bc2b689f69333177c2eb880c932b0f547114989936611844dd495586b20ebc27b481b8c1e206a44cc113113124fe40180c8910339b4769828b1ed5045e13d81170226220413c48938c5e224a2a6c5490a9924f6240933891b3385c1e78fda918b0b0493f482190422252406c30b1019230e7e48e2b03063a1245fce3303063a2a37cc4ed0df122f605483f6917715bc96f48b98902104245bc3e3247115062ef85410ac922d63fe871e9163262419e429987020a6210dc1ed043511ee231847a8f070bd43c1477589321dd2170c2f105c11ace2e886b28107021c041808d017e009a28ac1f50a2922be1938d648b430c0c2d048ad85ea39aa455c49d19d11f7e1e287de9153427c80a48a79f3e3eaa452ccab19b50aa615481eb05490f2e8028e2b07963f8a451c2a5055607bc3fe471fa4ea1c7a450c2bb13911fc63f882af2535227e5c88aeb057a2d4a44ecfab1f2e0f4c7d3479993321e6244dd21f055e0aec4c94899822e05820a3c14708b120d692788351359225e0e689ae822b110408a842a908718ac0fa802903d6210a44ac807032d031e02180c6912717340cb48918c1217ba189c6230625223e6cc8fc706f63ef23aec75d05a6439a446c7fd0a41145601485149117310467d417b82f61232444cf911d9e08cc6ff488785de2812173ccc11912089c61e42e185ce0bd450142dd85c205d413d82dc878305ec1e04885993208a462948339eb208a477d47eb893612645b147cb8f961fac01d8dc48287050c41948038b62200a441c8ad1f4d2206184816090cb219411582351e9521fe79f8ec704563e522c4c5891d5121f62ff8c6490f700ec9ba4879845608dc6f748779c5e3bfc1198fcc8f5b374c3d68e0a90eb373c11a8e06905f20bc38d48739de23be41bd8d7690e30f9482447078a061c1a437d2c51ebd21ae7ae82271f99219e19f811890cb3acc1178ed890c7011419f80c686bf0d7c01348619e92089c7ca485f9ea23b9c1158fe690bb361c1158d7690b735d41158d84821b19ac013810d02c921662a7821e8f573f443d58f0490af08cc7014855846a08dc6fc4853867a26142378aea90a33b346fe82371f55213e11b8f02909b37541188eb690974bc49648dc504563782424cfad1b4a3b3a423cb6322022d02422c13f0b6d144628885b6908707fc42042b5856a27244c982b7135921062af80c910190ad65d582b505822c6a3e2c1f5005217743e2483f936e4b6c5ae483b992a1e5c4ca89ae8f2f1e5c5a7483588d626ea04dc09b0ed90aa63fe82a8903b0b4413c47bf8f7e207415f9376903b20744bd4833884e115a418c97715422ab2417c04302cd20b62ed84e49057255415989529053144c9904827836213da410c613036a116a355d0151b560e047f344218d56108240fcd9307023e5a40dc60710351fce3f98538903b0acc4b442d78a9e0b5a40dc5530ff92066254904686d749ac666836a902f15843fe42d785ae087a1d8c3b10d3120562b180c4902702c450948118a2a130a407c44d122520363fe8196901718cc86047f99daa1fe47374809978e49da403c5b109ed20164c582b9156d1ef63de8b5c90070d7429046118c222dea3cccb110f322d72400c1cd11a11f763ee8d6902a636c23ffc4b307f51e5e3cb82b916190dae045836a8ffb16cc27b47fb848603d4186821505aa19ac0b043a1928a0e82248c17b092115362a681968ff30a2c7b647f78a8e13da3f9c2d502c117962ee85e5032d1fc658582b316991e6615c89b680c7018c3cc47ef9f0e0dfc7c847ed94fa0ad44bd47eb806a1f2a018c0311c0d1fa63f48fb706f23ec23f4c37306fe3efa3f2cfb31f960dd47de40319f923f0473980311f891f8e05b80b511d51f860588a2c8fbf410484347dd82aa053c74743c7878e3eca3edc1f50052058433884c28533054491782990dae0024328876e8fb328fc17a8b4a8faf0a4491447cf8a163ca23e6c5090f950f1e7e483c71f811f2e27d8c848f8f2a1c4b782c115311f1628a82028f8703fc07b816080ab015493147bf867a298c4b3421b84ee086c01347bd85662c423ddc2b706791ede7f9833c8ea71d4c24547b59d1a266c9b447b196ae0ad459147af887e39a23d3c14708ad029e0d4833c8147029c05184c08f3f38a480a8603846e3be2095c79f025638841148f54825708ac11b8de6806304240c280310c06198c09541a98f4e06a23d6c2350f5708cc71b47a788d6119457d47a18f420a441418e5c8f4339a41458f688f3f372c77982311d611e6e0bc8175004d1e662298ad88783029c1e04797856a0b0459047879ffa49ba3b1c2e725b11d76185813d02c1) (ReplayFast.packedGroup 6 0x1eec55c4b618456360a42bc85715fb00bc5d2484795c62b2c57085c7140d13763d084dc8113022457e47eba55e211c51a87eb16c12e6e56a82f51421221e65182571576480a170c2e1110d16c665f904b0b6242fa57ec1d5020605a22e8c2d104fd126e57e849b1b11088e90a90cd04461744245487984723752426cd5d109a21e46ae4b8b9dfa40641158f5a95ff10fc144c08902cd0a1e1438ebf05123b622d9cb79173611945d0449b9716126c57f4483890616ca496c48317460724496481f8382207a3fdc24d0ff52b9e573833c9747120c2d989b6884f00742138146911b157c446884094af118c52b480186ae276a2d9c1d1100114762d9851c972330c44ac4b8f8f422e3c7234997932e26c25c7c2851d7d2c9e593833c971b14541014b8b95fa284208ec11d034205925c4c50b0b7634725a7cb4f15a92dfe4b091ff12c92c9e4898461121d2c3e593833c95171cec1c94a23840e2dfa420c30b10811ec651187b086bb16c41ae4893860e224a10cc0df04311fde0f687f686d70dc41b543518386441a192c32506a121063158840905b178c41647db83d61f6a433c86708cd20561338814934b11bc24c89a48763020c1c9435b8b020d6c1d84a2385822c3a3f6c7ed15150d6e1ad8aa091873ccc0fb8ffa85d702c450842e185ee0b841758a2288a7003c68b4187830e230a0b0c45302c12e1e0a981551ac52e1662e822c970302d46fe46dd839a1b725bfc20507352d9e0fd826a96ab3174223c0c5045b08b45aa8446910f0b844438abc96c702d44724b5d9bf618346e24b5783f6106a5aac233044e37a2116cdcf1d6608b476c4b51840a4dc2594cb2906792d3e0e889068eaf07443ab45a181a2168259bc20708352cd629981ff04192ca644d82c112cd2c9e50282c112a50e561ca924904192c8644c827e86bb0d7422a41b98372185c34c435986b215f42054afd95da3622573caeb08c22b9a576c497093a283a56dc8e5093a244a3bec77d04c3120434c4187830e098255ac011244d2a863be841092e7409c235846d13a90ec6013877d076120c6045923e81d320c4074897312f503a64188aa12571017e02f80e891b3118457e4187830e06246dc42938bae177c272428791b20a4c1438e5c901f243c40788ca927f071c2694895927e22522c6c61f0b1925ce230846f12e5170631085c0942f00bc01c8d5e93d34a8c4f4837f070a36724f4cfe5070236a2144c2891c8d26fe816906908811df6070877c80bb01742084991882203849ac493f8c1224fa45ec5ff0c0e183c44a48a9816603ba450c0351b9d227e6228cfa9137299454582bf12d921565718b7b057a2d22061c0c304191ef63de833d15aa0adc55b47bd8f7a0abc15e8b2886431ff48ab40c38186166c8608320907f1fc441f45fb814217ea41fc83f0679214667d8baf18a5104e1158e568643030c132841304ba14d42cb826710aa03146e48267018a165c0548d0d0642439c3cf8851113e21fc2358b21067a0abc5aa487f8fe22b6a42ac0c302ce165c1338b03238520fe55a82b71595104e20980c30b2e26cc0b3859704ce2c0a209c0c304ce02fc209859710e91f8e3f190c6904302d448c47e181a21e0a3e7c0a91b91030e95e80c28b4b1f84494441980da0744868857886cf14243e7431181520fd215cc0a907f50396072929d11420cf215ac419142e256415c8a3281cb4acc5a640c3841a20fc41083110b2e030c12e82650a620ad420d85a504d20d9c1b6801701ca2bb46f645a59152481445e8dec856b165c6e480a906420fdc41d40c38b2e165441f88210622099c29882b501863fe47f08da7202a3be4134805109fe1694741822b008641147ab42b584ce0c44410883f0b2e097413289190f320ad46d38f31202a3be4036823504563f1c96c8f57132248b414b82d11ef9030e20d80bf06ce0db4996800d01862c9c45a483f86223e92413c83f10aa209c4db4855857e0aec5ae483f867a2b54160898a904f0af44f448218a6a0e6a40fc1c311b91b760e881c7118d1aae7648f9a85470a8c42a887e86230c442cb820c86230c44106451796aa2d4c23789ae8623099412e82670a6a119c41a841b06221e6448c8629113611b423586ab236e25ec11a82371b350c4629a8267103e1b7429a8467104e050c40f826704ca20d4241859b0b2a097405f87b705e20c4436090990e82208413d87f90a2e2cd43ee4517903e0f1425983f301520ebc06a85171d9226fc4b7921719ad209e40f853504ce209c36ec6dd0fba1b848e1482784ce099429a883508ce14c42cd80bf0f6e0bc441f882705f609e4732483f88a211042f584b3018a20fa59ac0c525ed20a641484f68dbb0f1445386dd25ed2c9e1b6934b00be0ebc34c4b23a02a38a41ec9010914f229c7cb4b1f9b260b160a88e6880d70b1403581f29637147c1b3441382ce436c04e81d5105d018e0318412962f069c0da816885af0c7416b8196962b069486b4b118bca434a10cc21904ad2c3625f84f685571ff4155436788360d9c639851b05552aee2c08aba94fb3be480a822b1ead21be53e886f046a08ac7a64a7d94fa3c1255dc0e704ad1f765b38b628a2f1f7455d822b0a2d2c0e062843d16061db2265c4550996115a430c7fd054d215e017807090ab08bc11a8eaa8547218476a429b90aa20fc42b8ed484a7))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac77f44139d12104c723435986b2391c0158d7685af49a416b416d82da433a031c0a90a7221649348063032d18ae4bf821112cd14be2b782488a1314241bc852e87db0fb40624607811a03122f2c19f17d1177600f8be48b2706b45f6454b8a962fba2c3c0e7110d02260eb8088884f0044213457d811a456a2bdcba5223d157e1058bb480c7183c031452185f24d8a241c92d098e120a28ac1c7103d08662bd821883db099c0f643eb835e0faa0e9c1d3098e3b7c03d875685af0c1c16b409b835e026a283c4ff1ec2215a262cb1b19250dae0e081c3038a23420f6c4c5011a17a403d854703da317487a80fd246246242f385d70bbe1fdc04588b904b607b411091d3111610cc45e836a898b151c0f684c52462175c2ef8b0c898b317491881590419102e10882ef173910065cc8a4687ef356c6c382291aed0e564198e2a86c703cc836879086b300b401b8d628407080c31086231691080e5bd8629169906e60e891831789038682b8be680bb103c101857d0d3203840d2840b06c603741ac84ed00ba06e48f784f1072a0fda0dcc57d0816103c0dc80dd0d32069428d8401162209aa1cac04107291006276857d081e0d6434c80e10406158c02ed23920b6372402e8564879724240588a06872b1ac404842038afa13b4054820286d7119c4f0423f8ac60e5402e8345001e09748ac8593001a48e440a862b0b2e083442187c5045901762f38597047e097440a83cb211201741b585dd04590dae44f858680bb0e54315823f06d6164c12e860700ba1004061405d8a2a0172200c267017e157c40386130c0e0e5431588310b2e1e1a1e5c3950b2e18ac2af823f04ba205413380bf0796181c3098807098a1e1a1e5c5930802465c1e585e504590f2e4428c0486d7099c05f855f0ffa0c2c2b185970b26161c42088430b9a148406182ab22ae2c6c38581b30f1508fe40a839506d6157c315856304ce02fc12e859304ca08fc41f83cb0ffa203442191570b9a030c3859358847f157c31585630aaa099c05f8931151a2d0406881cf0fc608fc59785cf101a21fa1b5c5970a0e09747668dfd1ab249ac02d862b046608a47c68f430bba42241b5450791063e5c2b1859704ba09945468b4104ce24c42c287e3146a38046e28b5d05ee1f2c43d85070ea90e5640a8597111a164c13283950186023c2f48267257a157c05f85630bce21444018beb12fa220c08c8888872b164c12e8597040a210c1ca488d911a09742c988951086492244ac597249922362cb820d04ce2fcc1a08815011e2f4c95e855f0c56165c13380bf0b260994446889512fa2e042f4888897030e845c0886697e7165c18fc307061619fc047831e8cff19fc0144bb3802a030a445cd47013a0fd2428c267017e13da3f8c60d1f0d05160a282a48d070e0427f802485cf082c5da8280835f0b9c185902d036a069c34181ae85cf1fc4185902d005207d4106808f035f48cc1858307035e25f417347f19a5e00a40fa820d087e222c185902d087e1fc41e280fd01891fc69198851035e0c2c18387f105cd06be91981af060e13ba149cbb305251d763ae8aea97e3092c1064bef849e143a5f6c1ab035e1fca0b0c161032d076e31781da863f25f466641db83b60c7a5ccc54517312fae276899897d31e6c8674be589ee1bdc10c4be38f0e412c4f4499193222ffa45ec8bd08a92f760d281b302c924ce49d893308c224da5edc01d001e085422f4bd5894a053c5ea46cd850a041c3664bd7870218325ead06100ed2f4e02d838b01212e661f1856487d7043c370410187d648e207cc0f902012ca601e8ef70eda0264260870a913744e420146d59652226c15e82bb12f5125e24b86d517322f725e8ce671ece0a2c765459d8c5616725e2c0f122ea24b21afc42706bd2efe2f085d9161916fe31185be910f221c81e4bbd9e1a08ac79746178c1e185c2a0889080c706cc0314bbb838602c48844a9f8ada15bc54f4bb38c56175c2af8b0c8f1b2ecc3c64bb98416059a0efc43d03bd2ede21a8392873f0e7c8974bb5840e030a34bc0d10ade1a5a5d8c067068e2ec23c6c357209a1e34208474d839201b4238862305824c6c3a64bb386ae1804307921a9763148c1cc4a8b95160e6a5d6c2371d992d4e6da8dbf045636ca44bc89716a6072c4e8489783a6225a448c60111212eae8509014974f0e748974b0ba06203ba101d2710d310176924805d04050c0e18182ff1615256e4ad8a408d470654351410f80f6043a5d2c54f044122fe5d28dbb117d2e9673a8e0b030a3f3a5d1c5f9237919ae335935296572d2417a8a3c962f1f3c1fc4b0786820ee257fc50b03c920be228851b0b6d1df611b8f348ebb4404566466b815237b21c6c56f038e14ea1b0c267260e096c5fd428986c24372032c1eb00ca009a0eacf471da208ac7d74089a2ae17fc3ae831e80f7461404480fd01120754144819f105e027c0b3812f02d204e403d908f15fe0e341cd83930a661df41b7438d84c602240b3812f0512067c0ea81690cd62c5c58a807b071a423c57f8b2b17462c1c9574ba383aa423c144807b15fe2cac0b3902d1f663b64812860c965727a491182688cd702ec05e866a95730bc417b8a2c8513022407e826305110abe15782bd1655236646c833c85130a2417d83090112075407b807b21760e3481684ee8f77) (q (ReplayFast.packedGroup 6 0x1c4c076405982a6333a001c0031a1e33f4002805906e20e2c4244059820a10e469a84bd225621c43888d411a421bb4815400598521284002805902aa333a002c00502f501660028059070205ee69d820b179d016662a8007897612dc3899224800b31541bf84bb096e4894369871508e616ec66740038006001469584371851000e003800300b20dd46a74059800e000c25e84bb096e0dcc1ba8cdd02a6112a003c05919f9000e0f58003078a016467e8d311a8213fc1b9817b066a1b3c31b8355041231e2001c3c500b2041425e84b909760fa467e8d311a420dcc00184e109be0e8c382834c800712f425c84bb00061ba41a78007074907ae02c8347020a07ac6a0881f0c0e0e4a0f5c20b02f705ec02c800519fa34c46958bcf09fe211431b86cf0e9648bc1e98c29086234d20bdc05902f6340c1bd8bc282f70ddc1b98bd880b31c44002cd31000a33f411882930e021b6c1aa8347020a30a463c86df03d62f3c02c817b07ca21c491d8371248234ea0bdc1050872011420a817b257a1032149c005094108c60029327094230a2002c4bd097212ec69883730526107c20e800504610a4e25e84bb0e0218f436d86d3069a0d3c26f8c4a84630024271873d069d06262ef8561011613da082c3cf185210f40828d41031217a467541899a6a0a4c19983d5180e12e425b818907b1041614983331a6a0f541e78c29180e1d84369872508ea33ac08284371a5504161498c070ec21b3c37f84b90976107c60a8105196e31241188c9a879f0f3c695842f180e0a4c19984b9096e0f5469a818507b3193424f43cf980e0a4c993863d0da61d846a085e705264c9c38187230666301c25c84b707aa4ca469a4293980e33f421f8293078a30a425c84b7087210cc69a88c11a550a4e2478cfd052634c41b89239179e0e1469d4293891e0dc467e8c07079e10e4149843f185234d46a0818507b212e425b849f10ae1c82149c3e3068a004c14943cf99fa301c21f8c291a4210e41e78d34891f128460384b9096e33f461484391a6a06143fa8a3d091e28ea3facc071a6a061425e84b90fea21ac2478a4e90d7301c69a8185097212ec3c6848f14a51fd60c284bd097212ec25b8a510fea296452a8357160d103625e84b9097612dc5ca840d172d21264248bce90af1bfc993871090934cbc388c4331a55128621f8cfc88eb12e425b81890941112e42b847509be4d1c38840ed86fe03b21bac3751092112a36fc4bb096e05441bd86df097a12ec53a4857897a12ec25b837308ea1c4438a86370da621aa326c7250da619321aac4bd09760d521e7c095097a12e41e7932510ad1ba625e84bb0dd21b6436d86cf10d7312c1a74857897212dc1e7932890a3201c8fe43d5980e34d41ea8cfc90934174920464d8c9a3152422c4bd097601441bb834e85af087c16b853909da04f442248438b76212a420d1f904d520ce2019283170520c60e79300905b39dc1bc8e7c8f17188c9a1878a903f17a40cf829284a30944135481596a608c411b8e3c90233a4472682371b7913961e5890915962b949b38adc805300a427240638052018a0b0c02902c10a4e0148292814700a4051480d80522ca22fdc0290bf5200e0148bbe81f300a407c47f3805222f2129c02904a5043e014810e8fbb00a459047cf805227da3e5c02911311536014854c8a8300a42a04115805204523e1c0290fe51ec6014882c8d1300a440840618052018233fc0290f8505660148158811700a40454539805214e2261c0290985130601484c0897f00a425f44b5805212d219dc029067506f601481bc832f00a40cb45c782e2171a335d1ed084a4bd20dbc02904ce02fc0db84f68373034c0dc461394822ccc5be893b23222a6215cd22d05710a2e72a828b1e6d181614182911cc1174e4848ae5140e2afc8c88a668ba302c451f45078392446a10dc21b0ba5136e1bf8eee88772e1c950442d82a2141a0e0c1cd038229221e8c53b0a562e8a18fc25914d10c36058920e821b00a42fd810c83b30764358430992e61f7217ec3090a6a0bf41a28011247610e481b8433087e165c0b38467209e21d46e485d109ba1eda184c2fd247610fc2cb826504ba19ac0b3831510910bf621c859707f2165c12e87ce836b255413041afa492413c87841a795722b2c17a8a0680530bf418481af005206d40d38613085a116469781650d12119a17ec2fd06130c2401481b5034e10fc0b24309835e00a40da8605034e184c69784db08ce10cc22c430792b6483461c896085fb10ec01442258f62265c4ec41af98a608940d78029036a069c18f838f02c60c241838c1b05160bf46534309834e00a418f838f044a06bc0da81631a5e184c1c4845b0d1218ea140c50122d108961128067212e0a0411280670a6a19fa112cbcd180a22143098029071606d422d8d2f0d120c2418682252462347c69f83d1011e219a1b5c36b11d22e42344c605034e410a31fc5af0b810c2e03f8085004d00a6344802919990b9e27d8b0880530b9c31f8cfb061600a401a8d2f0f8b251c1bf8d088f2325f403d91de8d130b9c69c430b8d123012183c30b060e25f2173c20b0f22425c1734791815a1a260d78ab08b43095c55d8c6a8913122462c407399b21b5c32886cf0d2a0e0c285804f189a1a242b892170b4201ca3c5c1c515651d5e25985208eab) (ReplayFast.packedGroup 6 0x111a20fc4f50ac9028e0518718822f075c12a8bdd022d107600e8bdb04f910460a7862a881b2d8c0e0440983a6097c51840638c5e0be403143e987d241f2203c03b142d0f8e01c803723510f86276836287b304fc8d143d7897e0d8a1eac81516a6393c1148e5887a7175c0c443cf897e022c1cb41af841a096c0d743a58c5a179c26a4375811e42ea1b2c26b040e0cb20d7d0f108a206ba1b1c1b10a6d0a9e40d82a686ab06c41354349846a3e32094ce891f5636ac79a8f8100560a5c0a7810702510c66631904508bd04a609486630d2a1aa427391ea84eb108413a42fd83a20d8a160c5f50b110506914869100121e72008c2d1103a09f41698011028219fc82242a1845a07b443a429d817e158c40b8b670e3d09e63f68bc114ed09de0b7821107ad072e2b981b1047e16720e0c29d145e09dc52681c1148a072c524846125c5072e14e8a2f03964df44ae41cb949a188c13b81c1148a16b40e58469196a0c6451a86c50cde1c343ac914f24b62ec42e24277949a07045228279145e09dc52582a112ba11a412c89f504c605ac47686ad14910a8613c82a1145d09de13c8348838307045178279149a09dc51a82c1149207048d38a2e85830b0413388ed04ee28d452681c1145e4df43a6895c858307045178a4d26fa2574160862303960c6413b8a3508e2101c52541c184ee293413281c084ef293495e8a49053a28bc13b807912b90a76132829d0542257214eca4b149a4af452482fd11da11bc14e42fd83ba292403d895d149a01e41318a2e85430a844058a488543293413281c103ae023c8478a4508c20994525807b11da0a76356829c853f118498941c1949628d414f895d00f6096447689f5260a1d1c84c90af0382084451341c183820be485a429f84c60964476869713e90706524829f12ba070429d856f05390a7e03d88ed0c4211ac903872f0e8a0994525852b210a0a7612c89f484f309e45264277811e2934517827704f30af450442778c4601ec47681cf06321b2437d8279068e0d5c13b8a431706292a13cc417176e059a13bca4d0c4601ec47681cf06321b2437d834706ae290c8bc8408813300fc1f580fd0eda3bdc04c84c084ab075c32d423195c2211c0b88a0683df26142ae898c837b2c2c93341bb8c4620c2013c51b06ca109c01341b1836210fc2af41b7882206cc22d41b1837a06c40db853503764af418441bb8376165c12e855f03de0f8458b41ef89660fe20ddc1b1037a14d42cb82070abe099482480450b06119c20d897d04ce411456c41b18abe14d42cb81b103761e7a0d8c20b040e0bf4808820b2542157c219900d0a62157c29a904907ca099c05f8753008a166c2ca8265040e06f429181b11f4211e44f289b50b86236a0d8c53104ce02fc27b81bd0b2e1d042f781b10aa625f4152809d0ce106f62af820b087e059a086c15f021906de0db820b040e0bf20dbc3c50a6a41242af4133805a358207dc70b007a2f9c77b80fb0379046e8e08be681f309f400e83550f95038e04e91ee81830cf450884611419006608d80190bd603044df92b705a20be407c813302f616d4071413381f217ac06092b705f207bc11840e38c1e0a7c061826b23f62aec0718a8a81f303042f589bf256e09dc17c82d100320b4c2f185e903de01ec09980f90b2206dc3fe82a1076619fc3b28315109506de2f580c1256e17a42f1801905a226fc13b813301f2164408d825b04ce07bc0bd854d0902143c1cd41338836081c96740f980f610ac3c991c3223a01ec6f68765023103062198255209e0b4c2f59047023617a41ba8263087e00642f185db03de2cd427b82fb04c6447403d8267067e0b941688edf0182328433f855301f2159c2918279036e04ca13cc07b062a209c279841315da125c1488ef8818303046f6884b02aa219c0398b7f0752209a12ac2d30bd20dd4131807b212a09e44be867f05a2212a0dbc86700e6277c2ae92ac823717a400c808d06e903e614e820c8033046c13d8019212a0b4c2f185e90bb60dd413387b101f2096c5c6411b823605ec14f82a105a617a41ba82670f6203e607c820c823717a41ba81b70bc6046c2f5911d00f6119c2f4825b01fa37b41689268836f178c08d85eb223a01ec23382670f620b4c2f481ef0902083414e82550cfe37b208dd04f023649842f185db1926022c2da817b03de17a4332814905a61bdc0db826b0cfe3722118c6f704610e8e5ac929516b50dde4b28959057a254a1bac37704fa00741ba82fb04b208746e4437785a237241bac5e30bb60dd417c8c6304f606c45b3826b0a3a0ddc2ee929086ef0dd417c8c6304f606c45b382d104d6178c2ed851d018a17ac0f784f70dee17740bd85530eda16d41d9842a83630dd42f181ef06ee05ec0d8857509ed0dde2ed83751a4e318c43e827b05a207bc25a829f103632845d9437598c609f217ec20d05fa030a1aac24d04390d3e8189312869b299c57189090d5a2b9219ac5e91f190a4e99c8840846315cc13540f5848603d437b4073a22e2624231846f16b5000e00180728413000c34241eb8006190a0cbc0030e7105ee2f185db032d041619f87fe81db4a545a4405780ae479202cc083247d001e3598806800b1e0c0cd88ac800734c462a8059179e0014001838102a2001a02cc005041634ec02c8005000600e425d84b706fe))) (q (q (ReplayFast.packedGroup 6 0x3e92049c37b1f3901365dc804d084210fc03d8b02809b02ac049804c815702ac21082071bba1df474f40ab812607d403d80bf0416059c85d843f018609a463e83e10642108481684370f62200c24990d50eca0ff482387ea8127386c21f80ab040e024a055c217041642440eb816902762c5412c807b017e02a41308a8a8127386c10b81d721a610f4317820b20e640b4848843702d204ec58a83750a6610841b8807b017e052c1e685b70d620b340bd80930156120495480c5078a0a041b284491d323c541418f20889311246b58ea31d523a6c3414449a44a3c2c36782830db23c747848f1b0a1a3c5a1b2c365242e364c22482831b2208ac6bf44499af235bc6ba86bd1af50d961b28d731d7a3ba42248eea86cb2c7425f8ec9050608ac79d4281829614c41b285351b3e3fbc1408eea8a6b2ebc90b8d7a8a630d942988baf242e35f46bc8d6f0d7a216a298c4bf0a6235cc75e8ee908931124771453185022d8225fcfeb1ef21af47ec436586ca2ef474c4365975e35ac7528e951d3a3a8474d802f191d085e03d80bf0a66082c58a84210362386c10b84f706ca436c43a421786ea01ec2f185db097e085c00c84ee842f02fc1aa82fb042e13da297c5af0b7e2f7c559451d90de2fec3d54511818a1eaa287c467061221441f9910507f910ae98a842a82b7056c54f878b133513d62b684f487c70f8c72144ff8ade13d630f858e89e30734236913c89cf17c42fb858e89c70c1c4f044e1940e11ac50844df9fca3cb46268d9c8453391c6dc82291cad0b9e28582e689831bc457d840e88a30964533435f857e3e920a1c14308a20d7a210c421103d12f605f83cc884306bc2f48420897741a43b8841b1149118e1bd86e307750506280815102823d0220fc3eb1ce5104619f84a088030bcc77241c5838a12645fb43db8c4e073c0588d0705ea45443c186c900ce066c33d82418316047c0b340219a0e1b1c3a286c30d3e1b24379865f05ea02c49b386270aba00849b59195048222a42c58569019a1c74393905307b50fa690783f10cba16ec3979312878f15b431291e287130e2402643998f562dcc4374341956a182a16ed1db13be3e9213ac29704e906be16e92d5035e0b7496741af85ba099c20f8541080202340d7839885bb177c2eb84bf0bd2076c03d85e704ce12ec1f4819f011a07b427b856104b62f1c9458809078e0b8486785e519560b740d081ad06822cdc08a43c7882217941a083c7062a3e32208ce7304fa118c7c68f4b0822366225dc5e9054112e603d826312f912de21e8e68836b06d445c43b1841638b20a1c143067e0ec2206c40d08f211fa25ac31b04d50596402833c810305a40b2808101451286253934485db48b416342cd8a221532020c2ed0081094e1258252801f003c166407d89e201f2099c03b0265127e0d08592892f16542a5440184ce1002247c4f117d5121e1b88be286b72e7c2d9433186620d6a035c4fd00d511fe058890a88f302dc206445f816a02dc4794455816244bc223d111241d101689390930f090da60568ae883974af44e880d9112e27540e589d3062a0f444de89af130a10144e682f10f82111c2aa907d10020da2223c0d9135e26144de831505e2072c4e984471f2a0a8c14d855b013a031407e8d9310c603ac8d88f86888f03640e089af130a275420289cd05e244dc36487310396274c31385eb05f64dbc90589ce845f10bc8d940d98396274c13188d503824c7c06280b104b225c42b79191233a268432c82f9213242d470380d9215e274424a822f059111161ab893c81b3072c4e9826304b2235498f90b512e202c44e880d92302155429089a083971f040e54431816207021e0c84d108637b21dcc5730b390e3e91d84268717428c8fd436993a6272c4d7847f13a10d1604e9290859b007404e845e858f21943aa42af85220a34739427789f61f12100c56f048906ce2b786590cbe42643a7852f0b1e07d41634147a39223144c682bd13d5046e08d8b1315ae0acc5af411b855e1eea080c91904f220ec3da82b5090e1e62048c965057628ca03ec4ed04022182019c07d007600cc70b407d91423b9a02bc15d00ad015684c86b704ed01060b782cc804f10fc013403181fa0a82013c055008200c41c5805b004e10cc2d880908063082c7398fbd1f963f1c1bc8430804f01041a283c5087210cc018807b231201f4013810123661152013c0550082067c1b4904b004e02ec150405580aa10fc739838b071e0dc4218405d90421e5a02ac1b30082067c219904910e201544ed805d247e046c30785990d32111c048411ba17e051c05d811a836700c443a410190ce3f1a018c1b3020222dc895843f086639cc7c6803105223b620d9c041033e023419f838b1f8e11e41e08439087e10cc0d98fbd1f8a11141f781871c0e070405a88ee8367067c1dc84570f4e1fcc5ff81ab0366151c06280aa878315dc1e04479811a11d619f8b5487830cfc4c7917f154215144c883c108522062218cfc708623f2c76c8fbd1f1a0a4401b925288e70ebc4ed44639ce6399414882851d75116e3d6845b10ee3c1a22dc23510f1112e4479015046a21ca223c79517b910c67c685bb1f9508260a987d6809b144c1b1404b809601341044427a54210ec58f41a58bd202fc42090d3034a22e2210c81f017e14cc27b85470ac2) (ReplayFast.packedGroup 6 0x3b9c1468f96814b024c7f380131dce04046ce802d020602847a8809d02023b9c0098fe51b3a1c9c345869501b2154405e809307e6031c73c8ee700263f946ce80191f2e02947ba4103887a39e47f089e90281036600980a11ea22fec26880d8820302840578f5081b3090c26f40bd81263b9c7f382351f65024e0098fe51f2e024c7738f97067a0a342f48fb2815708dc70b40a180260282052c107248d02867cb8fe501263e5c0508fb300323dd47738283067902861138ee6812716ec7f040919aee08dc6d54073853616ec22d40719462049456a405fa3ee0c42026c32f1da900ae14882831cc5008e03d8a4112762d341ed8b7c803f1544196401d961e0ddc15f80908027004c2108263003e3eac766834900260964131801f0842007417c80aa803f02fc00f8421002600740d88207009a148c10582590a66008c27b802b00be4a44062876d18c612cc215402b82d6106c46691db0f7e00ac0b2805f0eda318c13d8b8e80bf21d46e4805d85f20872015c56f01a21b74312816905d206cc0aa91f306d20362011c0bf003e14cc06480130842008c85884b30a21008e00982590842007417c821d14f9007e009862f02d606c49ab83e1103e1ec41eb90d30b9e068c0508398802700740d8804d003e096c0ee801307c20d8c40f87b10a260884151897d24da1472009c421003e082c00e8207009a148c02e8fa51b26017c20d802309660cfc57480bd07d6004c0a184408047081c02f841b0886007c105805d1b263e94210837101d6007402685230026111401181cb1e46013c039802b00e2191c31b90651f3a0e2444e88a709520ef2039ce690f5e10f444e4023803e07740268edf0416364c7d2825b0362148c0a88e69087a10fc21b889d1726145c1f5810308b216ac0ad40138026008c052813a80bf01747d2801f03ba096c0d8804d0a46277c2fe80730c7603a42b7805f02320bc42ae84d880bf10842be84b3067e2ba428980ff01ee043c27b931502290176210801f03ba096c0d88207009a148c4be81470daa14cc59b805f062a12cc19f8ae900ba03fc07b810f0942045202fc56f1dbe209c3f388ab116201cc15d8b7e80bb15f419f8ae906de0fcc08781450152110400c84ba803f00740d8804d0a46082c210801f22c6040404983f3025214cc1c98347036e0ebc98a85510a92086402e81ef03c20e2c545805f055a045210cc01f0202108404983f3036e154456c41b7897a04a605f820b01260d8c289826907c2040400f9163078a108402680e51f4a119c0db850e8127013400f9163090602fc105801d040e0cfc21f834307c222d44be8092820312cc00fc20b009a007c0808fa51b2604a40e58151096d04a605f801f020210e42f58421114e200c2a882a28203007c21c804d003e17642f083d704160e4c1a381ef020247d424a92bd087a209c31d8073084e344c1798b7e8203108400f85eb0a21007e210820b009a04a400f810117560c52080c43f003e013421080c5071e2c8c0e5401f809a082c210801f02520f841b893330362081c10c8389087e0894221841b056a20ec0808799093a090c461422590ce01cc21388270c760ddc17983a8843301341058421003e04a41f0933307260d1c0f78119018a1d920f7c0bf041606c4103804d0a46106c0db805c825300740268fa51b2604a444e81cb02a239a47d58ecd22da08dc6fe41299f4a081c1c4843f1cd2054401584331f463e742318f22803f01349998483084202fc105801f1f4a04a444e8389087e0f349368092825301341e68308803f013418a8421017e007c448801d036204a41df80c50eca0e241494129817e007c062842104161d949a9843f030e04a200fc207009a006400f413b8f521ee43ea813b0f6502ae10e8ad881270d8c289804d0a463e940558d93012627244d6852f132506de0d881ef07260f845d48807036d07be289835706c504a6213804d056a2cdc103826116fd028602683e11052119a00fc86112f9007602680a1041600741c9833f087e007c13181b1084e072c103843908664af421082fd018a2c8c10c84cb00322e3c0f78128843306c40268b7f13be0e8405892e8803f007400f83cd257a0284026820b003a0e4c19f843f05fa06c4291820704320e3c0e58827028e1b545318376803b4af400e421f858e2fec43a401d803a007c0d88421040e0f8417e804d0f6208941eb85cf04fa21844be8259043d089602682fd03621ec4210820b014218bc4be80e524da112a0b0c5cd267d02960a881311cd102862898281014206c42108347002e0134291873b166e029412d92bd059a08943da82790e861e6209dc5af0f1502960d880170e762cdc0508421068e013429182cd00bb089448c87b50ada034c5c1908d0dfa1bd43cc86610e8e13d42c7861d0c4e13544dd836b0962017407840a185fa01340d8801f0a26082c1c4836306e2108412c8263058a005c39d84f7040e04ec53e8497013a0294050854f0f5612d418e816082770c840aa8365058e217c6e48019013e04ec06283c507e61b3421e841286cb02743ef86f903950c866d58d77046e08ac9108d5a85fb1084166cfab1d9a2b6411b809d1bf9087e10f82c6858b144c140c01f076e13da130c4d509ae17fc958421787d637b20b4c56f01a20bf209dcf191eea3dec7c0804f07921a0a055cd93058a)) (q (ReplayFast.packedGroup 6 0x8645c58263005a052403d8d07137616ec53e4031809e08340fa826304b610fc016814900f6083c0f6861b006215bc12286a721321cc437d86c10e8e01ac02280f701fe02745fd84ed0fb606ac09584dd12a6341c4c0406b809e0d64133802300ee01ac72382371d1101ae0a4856f01223bfc80c858d25a20a44035409184ce008c0a4807b01d608dc77e8ef5138202540e583f9092a024405c8d070f0a46244db40918ca6195436c8649074e0df48bc4077809e0242018c04f041a186c0f6826304b610fc016807b04ce25b401880230542271405e82e503da052403d80770a5625ea03bc0ab009e0d6407580770c96192432b868d021e051411b8e46821f01ec0758bd51dea270404a81cb017246240c2910112ed00c6027820d04b610fc03d804501ee03fc04e8bfb09da1f6c0d5812b09ba259a016c04f1b263b34018802d00263ea41c28fa4806313f42808fa908423eaa016cecd005a3e3411a82271f5607b47a1402d8062043c016801909b900b60278d931d9a00c4087802d01d607cc348864f084e01da07ec013041900460758bd5002102361bf8092809f06bc03d81dd04c6013c76f80fd011a099c41381470046081412d841b0daa119c3018a1a835f12e4027c0fd006100461408011009e08640f683f6809f004412d80131b5236ac106843f1aee13e46c98d630522319c347868d0d6a18e42138da70b7614241618da1052a4922018c267004609e40274011812605240188281052606bc6d5855d1b2635dc5d780bd04d20a0c0088d8c8527098c03d80e51b250a06131808d00f60a040728ecc8503099c07e8023046e023403d80e501fa3eac13cc1ed1d5d00c60188d771b32364c049828d0c1909a642e8daa8293098c133807b028e09e412d80eb1f560a4c6c9828106e20a8c04982cd009e2b641348ecd15be00cc05484ed046a037407f80f7114e3e34383849f0f863c8c261814916a10a8e140837104f20a4c6c98fab04b603ac199804f059a2b641348ecd00660874276823501fe03dc0228f8d05a2029424f87a10fb6418c791428184f20a4c1408fab04b6013c1668ad904d23b34019821d06c213b411a80ff01ee011410687db05aa3e32149c26701fa013c0114281812609e412d8d93005e013c1668ad900662b7c054836101ba229c7d48d59041a147c3e68f9c84f307b413c8f431d9a089c19a427984ce01ec0a34269859a088456c426580f608fc249826b048605a212ec2051d2d08962c8857b10b2474210cc1af2255043605f8057021908067618df7046e3e120d8c1d705ad03e616880f8821b00fc086412b85b214e2071c84d1bda0de409540c79b8621346f68277018d030e100823f04ce030c12e89c504ca0d52061c2190402099c11f81b11716038c1a280c28433089410c8201047e081c80c8efd046a3f2a112c201047e081c4e24219840208fc13382050362097480c8b8b1dfa3ea46d4922d21b614041688e871efe053c08387d68403148c11f8267017e0ee20a9c0bf1a4e1242055c4fd0155051677f8c671d11013e5d68faa8067008c11f887502a6004c7168145004608fc0098e2d0066356c6e482051bba142c717858502a6373c28181e306660c8c43d852d078a40243b285590e7e4334244873705a2389c2d38df48067019c01181530666004c93282651bfa0e6c1004023804609840a98333006637f40098e2d043237240548205210e013a10cc26102a60ccc2f4822d18ba179c02f404f9bba2e247144023802638a471680230b7637f2011c1531ab638a41c083330736089410c8269009e377465189c92122008a134c1530702373c28183330066086457e8074844b004c112426184c237f40a98e291b9e356c1c08eef1b7208645eb8615050637746fa81fb205909866fe8e29041638b413082051bb909860a98333006609da112c15306661e1c70f8dcf006608643338d5a843338a40a983331bfa05546ad8033040a377413b83b082a7373c0528db902a6373c0528db9052237f20a9c1530432385a0a9c2251c52054c6fe4225a45213f40098e2c843304242198e26840702cc8e241d9907e07ec072912521ce183c20e81d910a905a6100883f098e080c10c81fb16ae039403d90e704da069c01181691576083c11292d9057a06a2112c929252a2d2c51685a522e63fc485e8495093a2cb45a39141168105a627282bd125205a45a54219898e080c100883f152e1f1c5438a9900f623e4112930325b21b1c10c85bb0e8a413c2738415084a27cc8568a92844b2a1c17a89f28403080412e8a8715320af4533421995222a62100c2250432080c0688267040209843c18a41057a281a130c203169a2d145a4846103a2134c397865d0b4a03c2112c2190402099c494893712664b6417a88ea843332040724201836208fc10085770b390806262883e83df328c1b6851b22ad06de08f878e82d32d0c2d283e882cb07ec155415b8386073c516414586fe38a20a1c8131229050609d823f035e17a423a413b887244ac09d85e9067a4af44f0818709c104ee21f84dc8253098c5a5411980264062038c071136d04561788b9a82070bd400e410188ce3e9206cc1f50401031e2c482c10be502f60488d5a815713e477f40a5887e024a050c0fd1019024e0498fe71dce02ac0508f511dce029405e8fb300223dd41418f96817b) (ReplayFast.packedGroup 6 0x5920a1c0110285054e0088152837300440dc430b80760c2a1a6c01106990d060088340871700441e54081807602021c4c01108bd0e16008847886ff00ec239437d80761afa1a2c01106890dee008847e86ef004420440a38076028a1b9c01108190c660088318854f00ec153436f80760f4a0d2c01103490db600883ee81f7004407d429d80220a7202bc01100ad09460088250800f00ec0034189807606221b5c0110c250da600885d2836b00ec0da436780220daa1b2c01107d90d8e01d879a86c300445b3435b80224a42070c01101c10d5600889328693004428a434380222c9a19dc011169d0cbe01d8860865b004456d43238022203a190c01115690c5600887e286230044631409b8022026a184c0110db90bf600885a485e7004486242f18022349a16cc0110741097e008825e802b00ec00a42d780761c6a169c01112890b1600891f48587004477b42c18022233215ec0110e150aee008876c856b00ec38c42ad80760cea155c03b0d61032601d80c88547004482242a1807619c2062c011018909ae008826a852f00443bf429580221dea0f0c01103c10a4e00888de850300443d1427980221e9213bc011120909b6008890684cf004448442638022240a12ec011121d096e00889128493004446542358022249a114c0111249089e0088922843700444674219807613da0fac01111c507ce00888f683db004447a41dd802223f20edc0111285071600888d6835f00444a641ab802224a20cfc01111a50656008891a830b004449a4179802223e20aac011126d0526008894a828b00444a0412b80222432094c0111229043e008891c8213004449d40ff802223ea07bc011119103ae008890081bb004448540bf8022239205ec01111b902ee00888e08173004446340ab8022239a04ac01111e5024600888f081170044475407b8022248203bc011129d01ae008891e80bf004447f405b8022234202cc011125d014e008892a809f0044488404d8022236a024c011129100ee00880be806b3a3c71b8185203900ae3fc802b0099009e73f882d06e60dfc7404001800210dc013804f1f9600d41b887e906fe1fbc02b82831c2a017a01ac03f004e00d401d8f8f1f0e3c7c91286cf0bae18dc1dd8f8900b6179c7c985df011601247b18c870fee1792024c19f17c24cdc7c5403b807e009c2dd8283009200ec02982771e25014e01f819f205a321c088841b244a1b4431c90cb0a0a0d9c02c84f700b605e410d4049847e13f40cf8fb51e4e3dbc387902d190e10f439f82950d2a014c57f8fb100921e6c10d85d70312185c4cc4035804e3ee4795803b04ee3e52000c205006a3f2c013808d0fe213f42dd853d1e4e1c3c5fe873f00021a5457f8295052e017e8168f6e806b3f2c013804f1dae3a5c1bf850b1d8e09dc2dd80350ae22f2c6e340399f9636640138e7300d6017c01c8ec680bf39cc7e5802700ee024c7e5837f040a08fc013860d050e10bc25d90690fee317402f824f091d01de7dc84db1f2901ae7398d99004e3f2c0358f8d1f9639cc013810900ee00e676b803904ee097203bc4fd041101ae7da8edb09b63e3a011c0c3004501064758937038a24d2011c04100ee076c49c85d10926271c01192bd1dc228fc0358ae505ee049420f8e0c808301ec49c85d115ca4af45bc807b1272008c5bb8a3f05ca2dbc33c865d241e2dac33a87170d6e01dc04881d71dc21c2459885c9173a102c02090710d42083c54b8b1904da0e7482a85868123024403d80fb00462ddc51f82e5257a2de40568b6f0cee1cac4e381c71dc201ac57286e1024a359c73481550999024603d893900464af4770806b0ba238aa03dc26300ef004449c92bd16f22d2c314802316ee28fc7708171115901ae035893909662d9451f92bd16f2008c5bb80b70b8e04a2035ca3f09662d94032c0eb016603140194023a57a01ac5a5806501d62b9403b85d100f606ac0d0802301360b4c26e407b8952411c2128b71082a01942e88b7916fa0d6c21b844d037a1e3c4e3407795ca28fc2548b7d21a6124c0d089c7208e049415f84371cd101ae035830f0fb101ae5bc92d9220212540358a3f07522d941d68c61084a0d6a035cb7900ca074431483170d92197c5b585d1241d0196008893880630cfc049402d8b3e168c0cb4011805a098c0098011009e01ec1cd89e901c90046009843f005a013c21d825b087e01ec13380310022008c032822d1b9217b41ca806b12a101961338011004600c4027820d03ea098c21f814900f637242aa822d05ca17b41ca806512b201ae0c2822880cb15bc31386a321c50046018826304b610fc016801119420192008c219009e01ec4b6841304d22e2c0358eff002201be1c28a7c80d7086403d82c705ca013c13481490aba072c8c4897725b20e1419f896e80cb0864018804f041a07d421f802d029215bc03286c12132335c122824901ae013c1ac814901d6104c1348b8b00de02ac32386490db21a340a284a50aba025c77a4065829215bc10c80450062098c027820d087e00b403290990e8e01aa032c1490ade03fc07b81f5009e0d6403d80eb19ae09240ca80d7058e09a45c5874905ca01bc055913b0c9226c44cf868d01ba48d4922814500ca157405d81ca80d708640188263029201ec16382e500d6256489d936b0396462476f406b8062)))) (q (q (ReplayFast.packedGroup 6 0x16602c918d05390b5e1f9801507f906061b182e282ff0674058807681df212c14883d480eb03bc0788381019e1dba025c2eb04b5005e3a586d70ca204940c0817f2362012c03a400d801a005c03f82d6840712a462c80c50bd6179c4d940c38186080a09cc0c302710da606183688287030c0a1434d81860d320a3c0c3028d046e061811a84a3030c128436b81860daa1b0c0c306c10dbe06188d886cf030c8b7429381860a4a1a7c0c314250cee0618ac6866f030c4d4433581862cfa180c0c314e50b86061897885bf030c57a42dd8186275a166c0c313d50ae60618a5c8553030c4f342a581862a8a0a4c0c3029104a606181288543030c4c6429d81862d7a13dc0c3160909b6061896284d7030c5574077818601da035c0c300d5017e061805e84cb030c541426381862aaa130c0c313f9097e0618a1e845f030c4f1422181861f420fdc0c30fa506e60618ba0836f030c4dc419d818629820c8c0c31601060e0618aa682eb03242a98218829b0a841524121868a21ba079cd93016701940148ecd046e0b346a9803280cb00a47d5405380a610c4119403180ca28140598ad5018600c401480f3067e09b456b8455073a404a079c0c3029902ce8b1806480632b3c0618ad704da0cf40188121159614ac05980f3130225f40368b5715a24c64238925b0dca0e1a079cacb01864df407940b3867a030c56b826d14ca03442b793050d2e1d3c4c0865f140a070c29d80f115aa02cc0c141218062030c567812112fa09ac00fc0e703f6103c22e801f0431048603481750186048456b4069818609aa018cacf067a01a401889811f4a11bc2348ad50f1a2b42018c06901862b5c19e826d140a070c7d2817515aa11845688357027e105c3c4841515a6126485685f70062270c65c4121824247e2034c33d01862b5c1368acb032201a44c041918a56187c23881910ea21d7c98e8b6c832319843398507033a47a2034c33d159601a40bac1750307484c5664175940a09b405983c5046501a60618ad702ea2b52018c0c3140a2b4c0b8802904da2b3424e80b315ae060c3129135250e0b9419e803100d2458409f8357045e115a034cacd04da28140598ad302e22b5c312928700622b4423081b7037900c6502803100d10196566826d00ca28120c1c26d15a62b5c5668acf073e1bf4330802f140905360798aca82430d1c502833b15aa09b40588123159e0d5c56881210679048e2238b82824311842d6844f033a0502079cad515ae09b4038c33d08d614ac2de4069940a26040a6914b067900c64c08ad70c4a0d9c0a884d3098e00c40798071157900c64c0826d00da2b2c03481210246208c412819b019a18d43678183159a0cdc018418395ae189413684c7224601c4170414d8e5e1974110826c81e71cbc32e8729060205bc136898103d60534079407184da01c40328acc80e301c41368ad71302024419e846f24ce1ca437a825f15a612640c88ad704da260419e846f24ce1ca437a825f15a612643128183037221b47fa8acf019606d4565425f84da129c8a08591174e2b3a11fc5f7215908ce0628032845b02c40194225818a02d40194221816203ba0c8c4cd0ef21cbc136865d0162422c0c8400584b62b543138004840702fc50986ad13d904e65f8826a823b04e408e41ffa1a642bc0d0883683a702c43128224834f00a44ca402f8386080a001c02f0005069601487de80ab0bbc02a41a3a32e0ae20c4c3810859061e1e2838482eb0cec1e841658b0215fc2434159947a02c40aa4141869e45d2048c25f0121044e24c91728123074c0488376822342648ea41018d5a1142072c0c506e5028e85d84ee8073004c1cd40298bd20444014816b04c6158486981a3055200e40518259037e004c08985d7092608fc2aa821903124c840d287c905ba119c0808a8f25ba184201cc1110282098c00985d703120e42014c1110aaa17a401482630ac2004c07282e102820564033808f040a0cbc4be8fa51d8e000401c4141887e05020acc02904c615842eb85df02770f3c10c40e58052098c2b0823f04d6175c2f485df022243a416f821502ea086419f8083079d00a6131823f0bd2044408985d70bbe00a409d82e102b203941b787e481cb08fc13580e504ca00ea0acc23f0bae177c01485e9022204ec170833482771584874927d05be068425680a317e1044e21f813a8223059413d811102b2098a088c1110226061c07e80a3269e0c820c3c16504c60cfc2f389be82cb098c0b28561043207fc45181a30226108a0b2c16504c608fc135836101fa03d4043841d053905961d280a304c6056407e40a38bd2098c11f822104d6028c1b791f88147098c11f822104d60814259816500fe061c0d380a1087e028c1fa41a797ba03d412b4187847e08840b2808500fe0814105826b04c61584033855521ea0434127831904c2278401c836f0466069c77e83791de1059611f82630442158413584b3057a0e4c67c818700ae028421f81650f020f0a0c3c39304c612cc057818709c50886131856109260af412c8d53044208b21c9c2bd1aa608b21c7c52b25c90dce1b9803287130e24218814484c708fc2f480c5170908963b4819b10d902a6054822483b3096c4ee82628123073c0484133880e04cc1f14011802245c2020c01100810436008810c807700ec0ec41658076) (q (ReplayFast.packedGroup 6 0x14014804b06864384259821901921acc858804f006212643bc404b8c4a012a023c01f067a0014312846b008e02fc025c93f0e6a1b2c2498d070061011e03880048043008401481188043007c19e8029008e12548d9804b000a02042dd84c9016a00c4034851920ee15b436487310cbe0404002833d08c204bc12e8aef0182039c0da802115cd04be31291610eee05f45054101867a00142378ce32622261a05ac047092a020400f833d000a11bc01482590926148412489670c561752040c01f008e125401491b31122001419e8081016a00c4034807925c609248928790816b096424981ed11760922040c33d03a2499c35692dd0e5a1cd42fc87590d9617040408259112627b424c8a6e81030cf40188069056e341c00e91251401012e0238495003e001401491b3067a012c13381d10102499c35692dd0e5a299c2fc875904b205a42e04081867a00140d487b7217e10945708499140d012e19e852b08d6162c3a7873124b212bc0df90d30061011e00280812206074431291ab008e012c18f803105c61d72025c02900950206023802901ba012e2599016808f061c0028047003e0cf40408267078a00a40258415016a11bc1a1824921c242fc20b860f23660d5c101801102ea10e40d240b5800a011c29f866d0ada15bc395812b098207b2040c46b071d012e00280470096013c05f823f0ee5012e1e28029018a12a471c40478c4a074488182c9222a02d4819872d0e521cac8d585f90bee15b42b5856910da1c5c34f86f103360334067903507ba0f7c193838309f6012c0408485075622bc3778641008e1a1c13985a881030ca437383aa8097078c0f3823c808f1a6c34982130e4e08f2017c005067a1edc2958100803f00a402381c90096007c06e83ad09560704630401f803e0be40258277010200bc002832d0809012e0e48047003e0be4040802f05ca00148b98495093a0cf409781cf08de11ac025836906ea0df40e541cf825e0724002802f05ca02048b9849d067a007c02382f90d5a16f4534852b06fa0da2025cac900950726023801f05f200140408625005e0b940e4917309322b0c8c8825914dd07261728277009e05bc2e4936f0eea1ca41ce86b72326103c0f64047803e0be4040802f05ca00140238259039e072409541cf8c4a073c058917301a6483c24c86591586015453741cf84ee013c0f6936f01b601543944047803e0be40408005005e071c0148047015a02c405b837b025609dc255856d025e0cf40f6853b25f2099c1ce82da808f007c17c8081000a00bc0e382e5039e04ac13b816f067a04bc0f680db2556015410886a50e5219d434e874704761ae48a5818b09ea011c16541cf800a0204312802f038e007c0e7872f2356197490781b2839f001401782e5010245cc19e801f092a004c17c931308d609641b481c908aa0fc4091839d0b760d1c63080b324f10726560919114d502060178005003e0964180812901a2050c0e3919d0cb20be402a833a805f0d3c05f801f05ca0be45018081005e283a040c0e50b9a020401483ad0956122c0e0c43307e504be12c801e818709640f64081817e00140e8812f069e282c312856d01a60ba40e084ab000a07241a7856d03a2189406982e903820d3c2b6801f0636001419e853b140e020412c80c281030cf40028029018211bc4a982db027e02020e4c34f0ada074431280d305d20704056920f07e2048c0a091b50a460d1c50381611aa60d6c1cb41b384b229aa0a8c48d086a0fea097c01f05f20b941a78a0f140600be0b9825913d9007e1728005005200c431491370d921cc433d865f0df60bec8808495005e054424d801f02fa02fc505812f241e300c1ce80ad05b60e2a0bed36f009e0c345784151800a00c4880849525b244dc36486fb0cbe05f42c89215073a04bc19e846f08c206cc0588151241e0b7a0d9c24907b209720a8c455084a2bba097c0bf069e44bc505402f85ca00140189101092a4b6403491370d921cc417d802f22820392025cae707b2214a017c005006218a4017936f067a11842358af926222b82017c005067a03042359311140d007e0a1834f16de0642002c12f0062096c0e7827b0c4e001417283170d9219ec00f898b1422012c8a8878300ce066c1204005805e04bc00f898b00d209ec01487bd224a46cc24a8005142104be097825914e104be12d8a110386012c187827b233a460432c8ac50b96045684c85cf03fd00be0598151005e262c00f8259022904b612c8030822b096c53880d1016600bc4c581c904f60cf430f804b036603c2017c27b04b6284419e861f03f200c401787e114e100be0fc8031022a02cc12d827b08061b2432f8a11025e04b4195852305d62bcc419802f068e07a457542eb84f60bac12d432b84b6070c13d832b15e60bae198802115d507e6508825904f6096c5389191059e2b1208ac25b0166364c571806d13160cf408a8fa5212206a208ac25b1422070c08f827b0062189c20186c90cf6045402590ff0f0505467d28e691b26059c0a8898a803f0bac1b88031029609ec12d80690486007c55b879908061b143578363067a18ec0fc846915ee07dc41943638296007c3cc8fa4803f0bac018827b0c4e096c00f87831421007e034825b01a6007a175c03104b62b8c3a6833c803f007c57942e385ea070214ec01921cd) (ReplayFast.packedGroup 6 0xe22040ca2b16724dbc1558161167501de0308aad13fe18940588ff512f6124c0eb82e522e6127424c8a9d155201b60b082aa80c306e4135807701a20744014817f033a45d432c865d00aa1cbc19a82f90a42124c24a800b08da1332026d2bd001203f40118067009a12545bd8625021200a45209151169a148412c836a80b70024106404d96f604240e880230c4a440c8d58a9904b204240e880230c4a440c8d58b4d02d21d9a004c009009a092c03482f904a500260048051805221d2026c02900123722023c22b0516009611582830522394a004c009004a288a004c0470bd2004c1028009049604e4008922c801308140048039002205ac12c8167009a4bf42338a7c809b011c18e85db05e22e32004c005002600947768047040a02b400483610032028c1f5897d005639a45e880d50d563e941c0813307920a6418185eb002e0752023c0470072012c008831104f9012e1438004808f00a4025402586da0094023804b80d2092c1634047804a0db4008825905d900960628045058610fc1b683c5004a004418e831b02d6094c0308047040a059c025801920aa219c53e404b8bb62e32023c259004b0db4004806904a207f41258174801300a4102804700960f94049804d0c36104c023804b07ca081c77683c5009a04cc02883e7015a186c30c92550c32416436b866904d213cc628814f004a00243ad8017024d014630d8ad8809f05ac034404d8c3600a46e4809f0575012e30d8dc8808f00a430d80c51b91010e01781ca80730fac009804303ae026c249862f04b204f40ae82c3041a176c344403589ba0012008c02905f2173c00890b0801700bc95e8035045e09b4154802d016205c424c800b05ba034c018835080170aa401483ff005a02c42e381b7093205c40e8822103f6072c25980310a422dbc1a8915322160cdc33a80cd019e40d435d85c920e2457438b8631012e1214377810b001500d695e82a9005200bc0e5802d094e00d40db862904da02c417a93030d92197c90782dd2282104419b80230ec611ac1664035805e072c01a84a70052148400283eb099e137201ac02d006602c4136403185ee0012017c02d078a0892016c0b9005a072c06280b7006500b695e80bd005a016c0178779017100be017804d0172126495e80bc805b02e4017804d02e20a4c50a8029017a18949b787290d6e12cc290821b0b920bbc8c9802c805f4af4254802f052602e41a480bd005202ec01a81c50ada14ec0cf833f0062156c0b083c500723c94220822302ee49dc098803f1b8646c46ab4039895200bc14980b9069202f405d8035038a15b429d819f00720ecc19f81610b9a001417b8429084a0b6496c805b0c5e020c09d4039867e0584254802905b6354c01c4035895200bc05d800501720d2405e829306fa067c29d84010ade00b402d4031895200bc0b080bb000a02f401a81c506fa2b248a08031033e06840d687cf057611ac0d34035895200bc05c8349017a0a4c434800705b100c6254802f00522b241d6803102ee43dc3ff4031895200bc01480bb017a02e41be819f08d600d2017c0bd005202e414981cb018a02dc2ae849d1c7100b612c80f680430acc31f4005a57a0012003c0070eed007e123824501ae0792002c02d0062008400f800500520d3c0a182f50b8e1de496c8191092a0dbc2e691b30cd500b6010801f005a124c150402d800a0cf4010812904b20c040a181d1239a452a010c005067a011c017824900f200c4061802d003e0cf40028047005e09248a5872f0e8a1ca437a909900f200c423781cd0042157406e83050ade2db405a812b22f233cc66b80db2556083c09a81eb02da09da016c33d000a011c017824922961cbc3a287290dea4264396870d00f200c423780210aba0a5c14a804b0aae156c312825d064604dc92d805104b207b4182856f09fe2db4016852509d60c943758cf301b646bc05f876b247900be0238005009e18ec356802f12ce096401892e302064b62017c005008e013c31d93130e5a1c34356833d0042157403c8031063e00bc0d9806d24b60d1c8fc801f0052029a036c25914d900be19e800500f200c4023804f0c761ab4010855d063e4c4c39787450cba00a41e3920f09ea0e740568105005d013e0258047003e0cf4010855d000a013c98986ad0e5e1974040806d00f200c418f80b50366483c41e82371db102d612c801f00520d341ab80a786fe087a040c6ad03a20cf44b38081130e4c444c183d104b22d5c4be40818d5a259c989872f0cba20f496c812c809f012c0338047004215743db8853067e00e2025c047067a00842ae800500961edc671846f10a6092400981d109d209241a383572336261a025c047003e0cf400280290096092403c914b03b200c439490990102013c107886e8103012c00f833d000a011c124914b0e5a19bc0e680210aba0374014825d064604dc20a8157023e02fc25988bf02421102027c25903da036420d404b803e0cf4002802900e206f2023c04b008e052c00f833d004215742ad80050052013c03881bd0282033c3d58121004a024a038c0ad0f55013e07280470052013c0568ae90715013e0728047005200cc1788311009e12cc009833f05ae45da027c2f1003e00a4053813f096646cc3bb90bf046210dc0eb80e102c5012e05f80210aba03740238267003e))) (q (q (ReplayFast.packedGroup 6 0x68c0139191134a268c21286b306ba0862013c521001200b44af89570836460441588b28043002c0168003135646444b24007800e202c01740078c66285486081ca8007013c034800700060082003c04b1512001c17c802700962a24003801103ba00a44fd80b100623842013c04b1512001c13180290aba1d5c54d4021804e2ab2003c04900424af40038493000a014c0ee89fb155a02c402c8a7b00aa0acc1378e1b007247746f8405980120a7202ad2bd00420124003805304c62a54556852b092606c40028a7b056609bc757831104fe004c7b540538006009a003d2bd000e25da024c049257a2ab40028051857e013605980348093052c0034021950a4af40108a80804f01a41358007009200a40eb849313fe0b948b9801f092a127424c83751c36003454e8aa90072009c15a400780924af400280070daa1efc001826b12f627fc31281250012007c17b80b103a6106c1a5849d01d22aa454e814106fa475a003c02113fe01244bd826b0c4a0014092847b154a0bdc0e9834b093a2aa40038a9c80970c3c034402180d2000e00280450092000c4a88493059e09844f88009009627e414f84610e5a1d6414e802113dd012e1309147083627cc0c989ee800701240018493059e06c4025849305ca0b3c31080b1009a01440c190bd031e11ac152914700450146167849305ca0134004917309320a7453c82b303263abc54980391c350136132811314fd012e0eb804900da031411640038092074401482e1008600bc259800905ee14848b9896b093205bc4ba80a9099e0584009804b0f7e25a4757826f1aa60d6c7b58f651b16000c788404b865e0ecc153404981d601a4024802903ea012c39586770e5a19bc00282f7009a124c0168071057e0662026c00900923e9415f82b3005a0a740f9404b80be187c49f404988d61184237817901fe451c016404588de0d7a020c00f00d1009e1da8150803700b48c8800a802f09b401686ad12c1003e0208259003e005c0148009001e004c00d884f0a563e9400c814721ce046a00dc0130012083403380f3003e003c009801708ca11c4020804b003e16ec0148009087e0064219805104020a1400d8ea704ea3c0200dc107050a08245e485010cc6006c80d400f8026005c0048027008a354c0b2800e808b005c4f48027802e01140248345004d012600b801f08ca11ac1b282590012019c6a980fb01e6037c04e800f0b42183c30091d922ae43641d182b716490116014834514f9010600f8013006a012401480730f5500ee2388fa4806f00a47318e3f046e36da00bc25900760194029801704720c5400f803b062612cc95e809102b24b6495e8159003e118401480ad07f21b2439880230c3e002401b918f016228dc51c8abb01ce0a2201bd2bd0082001c1aa4017846612cc0148033002e0fcc02280090099005e95e803700663284049809f00a60bfc011855d0ab6007c01d861f01220aec6a992e70d921cc432f805908ee005c8668061231e01545b4406182aa4b8c3408354802f0d6419c86d30e4a1b5c328802909e629f420982690946005c03a818880b3007c0048c711a8e010412b80cb037500de02992bd0076002455d840f228a00dc0aa81850b8e022a01bc023257a024497386c30d3e1b2432f867b041e007c30f805516ea2cac51e81710476062c613803705fe15742ad889b0066328404980170c1901562ae854300f245d444d8033019e3284341809280a74af4011855d048606ac0298b4900aa103c8a28b47145a0bf424c803322e60f9c48b40558356056c95e8b49003e008c30f800916860154069856d01da118441a813f00b216e417e812301e221b41a381f70cb21e2463a86f5032e2d1c23e914c80b34af45a481ab00460bf41f84055a57a008c0d58b431692034c17e81408077090c0b4803a80a300a4408404b805202344e24035801203f2013c029171601bc134401f801203f402a804b004e03ec15e8321003e4af40f0805105aa0b44156803480ab009c07d80291b91009e00f806900120214013804d81ea0c62013c0291b92007c03f8069049a043402a804b0416007c026800900b20b44873802680b3012c00f8050804f01a412782d1042a0c2c08e817b105e00149358c6d0522009a02ac3330096007c03480291b92029402882d1042a0c2c219811c80a300cc1c482e50052433495e83f905e6125488080591465012e00f806900a20126050804b007a00246a9831105e20c6415e860f0c12455c33e401f84b20134004816b00c201dc0d780eb04f20a0404a856f0ee6051402a80cb0336036c0ed804921a60b9417c8063000a08d410884b3003e00b4044807b0fba09bc79e84990101007e10881c70ade18942bc846d09e21ca450d91191fe2149c29490990aae007c1388644809315bc3b98145038e18940d081d7159200b4024857908da12643958a1b0cee0634092800480ab15bc31280830342075c18d802d0af21ca484c8055048e20e411a40838ade1dcc0a2862521a60be411a80550e5215e49b7802d010301b40244077809a05ac03b806101020bcc52f81c32322467459e865905f20452040c04d02d601dc0688061005218940e886ad083246ac1a984950a42020418391911355020601481d10c4a46ac1a984950a4215bc06882e90926075c172808102e646048c88a5b00da) (ReplayFast.packedGroup 5 0x1c001801f000a002c7d28013005a0b3c249802708d608a400cc2110041004e022847102a9002e007801f0006001c00282bf056600b42498059021e06541c680aa800f003c0b58013000a002c00380190572011400a4019800e002c0ce4007800e004c0028051002b00540074007801e004c0028011000e0064158804c8033003c0098011000e002c0048a5f14421ab420d8a5680274af40094017857e00ea009c00f003e001400580170046004c24982b908d601647d282b304bd005e007800b003e000c00280130926005c167802700b200ac51e8a251432074400c91808057002c00f8003260a11ac3a381111451005e00780130926002c00f8003000a3e9435682b300b22872009c00b00060c1c009801680330acc459401381a2002c00f80130d5a188420c8022802728f434b82b8801f004c00c80408007003c00140078486001a013c24303610096121821c80030004725402180023aaa00ec0011db9006602d808f01660b1495e800b00390006009805b000a009c03380f300320abc00080af051a0a0c014828f0e650006013806701e6001400c82af051a082c1028283005236bc000828f046e37ca00cc019066602940174019804e023c00c8099007e0014013806701e600a4102820b0042096400382bf05620a3c0ef80250582002c5104025807e114c0a64021800a01a44ce81f10042053403e85dc804334340634019804e023c013806701e60014014808700420a8c00c80248043019c079800500420c6c1488283005203bc07c80368043009c102806701e600140098291050600a41b8814703e2006401580211cb6397c728855d0b760b9a012c025005500be002806701e600645c74027804e0284014800501f6354c04e8041022e011c0154027804e0d040178493008100be013834102be082c02b8029005e096400f83c10bf60172017c15f007e01a417d807f0032176c3fd8180804f00a40028027055e0a6a013c029000a009c020800f01de0b3c0d840278052001415e804104b2017407740218c0a220200ac2590041004612c8002801708b400885db003217ac17280130016002418882f1041a019c01e8015015e02cc0a98181004e09640038005024a0afc9498bba804f176c01e82f1003202bc0c082fa802308b4009800b00520b1c05783450735002e05880290386003c0208003233a196484c8027092600444d9820f215e002c1b387aa80230104007801105d9009e0208019000a00cc01c84dc804301a4003c0070037023c01a4007800e00a40108961008600a4001801b0eae269a010c00b005a010c00183090c4a1ab48d59103092a14840108461067e)) (q (ReplayFast.packedGroup 2 0x85a004c007005a0b04003800908360b4a005c0070129000e003800300164af40a4400b801e000c011801f000e00a4004800508d6005c7d2802d0566075c249800d00d6106c12a907321ce07bc01c820b01f2038a001d2bd001e007c0018007000a002c7d28013005a124c1678027004200641134021801e) (ReplayFast.packedGroup 1 0x40268003000a0afc00a4001801e05ac02680030036003c0038005005a0044004800b05ee04940078029003a000417c8453004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25290 : (runProg 6 (evenMask 217) (s25290,get4 s25290 0) p25290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h40 h78 h82 h84 h86 h88 h92 h104 h106 h108 h122 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u126 (R u122 (R u106 Z2997 106) 122) 126)
  have u124 := (R u126 (R u122 (R u106 Z3003 106) 122) 126)
  have u114 := (R u126 (R u122 (R u106 Z3008 106) 122) 126)
  have u90 := (R u126 (R u122 (R u106 Z3010 106) 122) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4318,(R Z7787 u108 108),(R u1 Z3 1)⟩,⟨Z961,(R (R Z5102 u78 78) u90 90),Z961,Z961⟩,⟨Z1990,Z6070,Z1990,Z1990⟩,⟨(R u127 Z3250 127),(R Z6979 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z176,Z4554,Z176,Z176⟩,⟨Z1289,Z5450,Z1289,Z1289⟩,⟨Z2315,Z6280,Z2315,Z2315⟩,⟨Z3462,Z7142,Z3462,Z3462⟩⟩,⟨⟨(R u88 Z396 88),(R Z4811 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5578 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6548,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3699,(R Z7280 u82 82),Z3699,Z3699⟩⟩,⟨⟨Z684,(R Z4968 u90 90),Z684,Z684⟩,⟨Z1833,Z5792,Z1833,Z1833⟩,⟨(R u127 Z2852 127),(R Z6781 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨(R Z3996 u90 90),(R (R Z7616 u40 40) u104 104),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4376 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R (R Z5125 u78 78) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2107 u42 42),Z6128,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3270 63),Z7007,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z5495,Z1383,Z1383⟩,⟨(R Z2372 u62 62),Z6336,(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨Z3531,(R Z7182 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z460,(R Z4836 u124 124),Z460,Z460⟩,⟨Z1659,(R Z5623 u124 124),Z1659,Z1659⟩,⟨Z2645,(R (R Z6603 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3742,(R Z7333 u92 92),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z742 79),Z4993,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R Z5869 u124 124),Z1886,Z1886⟩,⟨(R u49 Z2927 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z4040,(R (R Z7662 u92 92) u108 108),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4436,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z5155 u78 78) u124 124),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6190 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3326,(R (R Z7041 u82 82) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z295 u78 78),(R Z4714 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1413,(R Z5524 u90 90),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6450 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3614,(R (R Z7222 u82 82) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z550 79),(R Z4874 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1753 106),Z5708,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2727 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3794,(R Z7424 u92 92),Z3794,Z3794⟩⟩,⟨⟨(R u15 Z759 15),Z5015,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,Z5990,Z1922,Z1922⟩,⟨(R Z3094 u58 58),(R Z6901 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨Z4086,(R (R Z7705 u40 40) u104 104),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4502,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),(R (R Z5190 u78 78) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2248,(R Z6218 u82 82),Z2248,Z2248⟩,⟨Z3399,Z7104,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z341 79),(R Z4749 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1497,(R Z5546 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3649,(R Z7246 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R Z612 u92 92),(R Z4917 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1808,Z5756,Z1808,Z1808⟩,⟨(R u126 Z2787 126),Z6738,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3866,Z7486,Z3866,Z3866⟩⟩,⟨⟨(R Z810 u78 78),(R Z5045 u124 124),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1955,Z6022,Z1955,Z1955⟩,⟨(R u126 (R u122 Z3215 122) 126),(R Z6934 u92 92),(R u126 (R u122 Z3215 122) 126),(R u126 (R u122 Z3215 122) 126)⟩,⟨(R Z4142 u78 78),(R (R (R Z7749 u40 40) u104 104) u108 108),(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4328,(R (R Z7801 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u84 Z1006 84),(R (R Z5106 u78 78) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2002 u40 40),(R (R Z6076 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3254 127),Z6986,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u84 Z184 84),Z4568,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1294,Z5460,Z1294,Z1294⟩,⟨Z2326,(R Z6302 u92 92),Z2326,Z2326⟩,⟨Z3467,(R (R Z7156 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z415 1),(R Z4816 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5584 u90 90) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6558,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3706,Z7294,Z3706,Z3706⟩⟩,⟨⟨Z691,(R Z4973 u90 90),Z691,Z691⟩,⟨Z1847,Z5807,Z1847,Z1847⟩,⟨(R Z2881 u24 24),Z6791,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z4004,(R Z7634 u92 92),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z35,(R Z4384 u90 90),Z35,Z35⟩,⟨(R u22 Z1082 22),(R Z5134 u78 78),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2116 106),(R (R Z6143 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3274 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4644 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1390 u92 92),(R Z5501 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6404 u92 92),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3553,(R Z7186 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z483 u42 42),Z4849,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5648 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,Z6624,Z2659,Z2659⟩,⟨Z3758,Z7344,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z746 79),Z4999,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,(R Z5934 u108 108),Z1896,Z1896⟩,⟨(R Z2935 u58 58),(R (R Z6866 u40 40) u104 104),(R Z2935 u58 58),(R Z2935 u58 58)⟩,⟨(R Z4050 u78 78),(R (R (R Z7670 u40 40) u92 92) u104 104),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨Z88,Z4456,Z88,Z88⟩,⟨(R Z1154 u24 24),(R Z5161 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,(R Z6198 u82 82),Z2198,Z2198⟩,⟨Z3352,(R Z7047 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4736,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1452,(R (R Z5530 u90 90) u124 124),Z1452,Z1452⟩,⟨Z2467,(R Z6460 u92 92),Z2467,Z2467⟩,⟨Z3618,(R (R Z7228 u82 82) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z557 79),(R Z4896 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1770,Z5713,Z1770,Z1770⟩,⟨(R u113 Z2738 113),Z6668,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3828,(R Z7432 u92 92),Z3828,Z3828⟩⟩,⟨⟨(R u15 Z763 15),(R Z5019 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,Z5996,Z1930,Z1930⟩,⟨(R u63 Z3140 63),(R Z6907 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4100,(R (R Z7714 u40 40) u104 104),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z146,Z4516,Z146,Z146⟩,⟨(R u88 Z1228 88),(R Z5422 u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2252,(R Z6228 u82 82),Z2252,Z2252⟩,⟨Z3420,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z349,(R Z4757 u78 78),Z349,Z349⟩,⟨Z1503,(R Z5554 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3663,(R Z7251 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4953,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1813,Z5764,Z1813,Z1813⟩,⟨(R u63 Z2808 63),Z6746,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3881,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5052 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1960,(R Z6036 u82 82),Z1960,Z1960⟩,⟨(R u126 (R u122 Z3221 122) 126),(R (R Z6939 u40 40) u104 104),(R u126 (R u122 Z3221 122) 126),(R u126 (R u122 Z3221 122) 126)⟩,⟨(R Z4152 u78 78),(R Z7754 u108 108),(R Z4152 u78 78),(R Z4152 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),(R (R Z5111 u78 78) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2028 u104 104),Z6090,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3258 127),Z6990,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z189,(R Z4584 u124 124),Z189,Z189⟩,⟨Z1302,Z5467,Z1302,Z1302⟩,⟨Z2345,Z6314,Z2345,Z2345⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z440 65),(R Z4821 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1627 u24 24),Z5604,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3725,(R Z7320 u92 92),Z3725,Z3725⟩⟩,⟨⟨Z695,Z4980,Z695,Z695⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5812 u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6816,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z4014,(R (R Z7638 u92 92) u108 108),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4404 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),(R Z5144 u78 78),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2169 106),Z6164,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3298 127),Z7025,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4684,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1397,(R Z5509 u90 90),Z1397,Z1397⟩,⟨(R u126 Z2388 126),Z6416,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3578,(R Z7193 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4859,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5669,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2680 84),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3762,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z750 79),Z5004,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,Z5960,Z1901,Z1901⟩,⟨(R u127 Z3061 127),(R Z6876 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4068 u90 90),Z7688,(R Z4068 u90 90),(R Z4068 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4476,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z5168 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2229,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2229,Z2229⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z308 15),Z4740,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1478,(R Z5536 u90 90),Z1478,Z1478⟩,⟨(R Z2478 u40 40),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3633,(R (R Z7234 u82 82) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z580,(R Z4906 u78 78),Z580,Z580⟩,⟨Z1788,Z5720,Z1788,Z1788⟩,⟨(R u113 Z2745 113),(R Z6684 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3832,(R (R Z7446 u40 40) u104 104),Z3832,Z3832⟩⟩,⟨⟨(R u15 Z767 15),Z5025,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,(R (R Z6004 u40 40) u104 104),Z1934,Z1934⟩,⟨(R u127 Z3164 127),(R Z6911 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4109,(R Z7725 u108 108),Z4109,Z4109⟩⟩⟩,⟨⟨⟨Z163,Z4524,Z163,Z163⟩,⟨Z1242,(R Z5427 u90 90),Z1242,Z1242⟩,⟨Z2262,Z6256,Z2262,Z2262⟩,⟨Z3437,Z7119,Z3437,Z3437⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4764 u78 78),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u22 Z1511 22),(R Z5561 u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2533 113),Z6520,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3672,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z622 15),Z4957,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z5776,Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R (R Z6752 u82 82) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3886,(R (R Z7581 u40 40) u104 104),Z3886,Z3886⟩⟩,⟨⟨(R u22 Z881 22),(R Z5090 u78 78),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1970,Z6050,Z1970,Z1970⟩,⟨(R u63 Z3232 63),(R Z6959 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨(R Z4168 u78 78),Z7764,(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4356,(R (R Z7830 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z1065,(R Z5117 u78 78),Z1065,Z1065⟩,⟨Z2096,(R Z6104 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3262 127),Z6995,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4608,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z5471 u124 124),Z1364,Z1364⟩,⟨Z2352,(R (R Z6322 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3506,(R Z7178 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z450 65),Z4827,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1631 u24 24),Z5614,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z6590,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3735,(R (R Z7325 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z731 15),Z4987,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5855 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u88 Z2900 88),(R (R Z6832 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z4032,(R (R Z7647 u92 92) u108 108),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4415 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1096 22),(R Z5151 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u122 (R u106 Z2179 106) 122),(R Z6182 u82 82),(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨Z3320,Z7032,Z3320,Z3320⟩⟩,⟨⟨Z269,Z4698,Z269,Z269⟩,⟨Z1404,(R Z5518 u90 90),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6426,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3591,(R (R Z7215 u82 82) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z539 79),Z4865,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1735,(R Z5678 u124 124),Z1735,Z1735⟩,⟨Z2700,(R (R Z6642 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3769,Z7412,Z3769,Z3769⟩⟩,⟨⟨(R u79 Z754 79),Z5009,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,Z5970,Z1917,Z1917⟩,⟨Z3079,(R (R Z6894 u40 40) u104 104),Z3079,Z3079⟩,⟨Z4078,Z7695,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4490,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5183 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2238 u108 108),(R Z6210 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3392,Z7080,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z318 15),Z4745,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1490,(R (R Z5540 u90 90) u124 124),Z1490,Z1490⟩,⟨(R Z2503 u108 108),(R Z6480 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3642,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z588,(R Z4910 u78 78),Z588,Z588⟩,⟨Z1797,Z5739,Z1797,Z1797⟩,⟨(R u22 Z2763 22),Z6716,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3860,(R (R Z7470 u40 40) u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u79 Z791 79),(R Z5034 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1944,(R Z6011 u108 108),Z1944,Z1944⟩,⟨(R u126 (R u122 Z3209 122) 126),Z6917,(R u126 (R u122 Z3209 122) 126),(R u126 (R u122 Z3209 122) 126)⟩,⟨(R Z4130 u78 78),Z7739,(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4540,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1283 u90 90) u121 121),Z5438,(R (R Z1283 u90 90) u121 121),(R (R Z1283 u90 90) u121 121)⟩,⟨Z2300,(R (R Z6267 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3455,(R (R Z7130 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u88 Z385 88),Z4803,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u126 Z1530 126),(R Z5572 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3684,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z658 79),Z4963,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1826,Z5783,Z1826,Z1826⟩,⟨(R u127 Z2846 127),(R Z6758 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R Z3980 u78 78),Z7595,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩,⟨⟨(R Z941 u20 20),(R Z5096 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1974 u104 104),Z6060,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z3241 63),(R Z6971 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨(R Z4178 u78 78),(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z4178 u78 78),(R Z4178 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5103 u78 78) u90 90),Z969,Z969⟩,⟨(R Z1998 u40 40),Z6072,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3251 127),(R Z6980 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u84 Z177 84),Z4556,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1290,Z5451,Z1290,Z1290⟩,⟨Z2317,Z6288,Z2317,Z2317⟩,⟨Z3463,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z401 u104 104),(R Z4813 u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5579 u90 90) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6551 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3701,(R (R Z7284 u82 82) u108 108),Z3701,Z3701⟩⟩,⟨⟨Z688,(R Z4969 u90 90),Z688,Z688⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨Z2855,Z6783,Z2855,Z2855⟩,⟨Z3998,(R Z7625 u108 108),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4377 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u86 86),(R Z5127 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2108 u42 42),Z6132,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3271 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4634,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,Z5496,Z1387,Z1387⟩,⟨(R (R Z2373 u42 42) u62 62),Z6338,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3536,(R (R Z7183 u82 82) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z470,Z4839,Z470,Z470⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5630 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R (R Z6604 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3745,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z743 79),Z4996,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z5878,Z1892,Z1892⟩,⟨(R u49 Z2929 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨(R Z4041 u124 124),(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z4041 u124 124),(R Z4041 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4440,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5157 u78 78),Z1129,Z1129⟩,⟨Z2189,(R Z6192 u82 82),Z2189,Z2189⟩,⟨Z3327,(R Z7043 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z296 u86 86),(R Z4716 u124 124),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1418 u20 20),(R Z5527 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6452 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3615,(R Z7224 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z551 79),(R Z4881 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1756 106),Z5709,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2731 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3799,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u15 Z760 15),Z5016,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5991,Z1923,Z1923⟩,⟨(R Z3095 u58 58),(R Z6902 u82 82),(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨Z4088,Z7706,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4506 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5418 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2249,(R Z6220 u82 82),Z2249,Z2249⟩,⟨Z3412,Z7105,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z343 79),(R Z4753 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1499,(R Z5547 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6498,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3651,(R Z7248 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R Z613 u108 108),(R Z4918 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1810,Z5757,Z1810,Z1810⟩,⟨(R u126 Z2793 126),(R (R Z6741 u40 40) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3868,(R Z7567 u92 92),Z3868,Z3868⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5048,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨(R u126 (R u122 Z3216 122) 126),Z6935,(R u126 (R u122 Z3216 122) 126),(R u126 (R u122 Z3216 122) 126)⟩,⟨(R Z4144 u78 78),(R (R Z7750 u40 40) u104 104),(R Z4144 u78 78),(R Z4144 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4332,Z7806,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5107 u78 78) u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2024 u104 104),Z6080,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3255 127),(R Z6987 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z185,Z4572,Z185,Z185⟩,⟨Z1296,(R Z5462 u124 124),Z1296,Z1296⟩,⟨Z2342,(R Z6304 u92 92),Z2342,Z2342⟩,⟨Z3488,(R Z7163 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z426 1),(R Z4817 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5598,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6564,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3716,(R Z7295 u92 92),Z3716,Z3716⟩⟩,⟨⟨Z692,(R Z4975 u90 90),Z692,Z692⟩,⟨Z1848,Z5808,Z1848,Z1848⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6806 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z4006,(R Z7635 u92 92),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4388 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1083 22),(R (R Z5136 u78 78) u124 124),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2135 u121 121),(R (R Z6144 u40 40) u104 104),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7018 u40 40) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z244,Z4676,Z244,Z244⟩,⟨(R Z1392 u92 92),Z5503,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2382 126),Z6406,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3560,(R (R Z7190 u82 82) u92 92),Z3560,Z3560⟩⟩,⟨⟨(R Z484 u42 42),Z4850,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5650 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R (R Z6631 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3759,Z7351,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z747 79),(R Z5000 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨Z3018,(R (R Z6867 u40 40) u104 104),Z3018,Z3018⟩,⟨(R Z4052 u78 78),(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4464 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1156 88),(R Z5162 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2204,(R Z6200 u82 82),Z2204,Z2204⟩,⟨Z3353,(R (R Z7048 u82 82) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z300,(R Z4737 u90 90),Z300,Z300⟩,⟨Z1468,(R Z5532 u90 90),Z1468,Z1468⟩,⟨(R Z2475 u40 40),(R Z6464 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3619,(R (R Z7230 u82 82) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z565,Z4898,Z565,Z565⟩,⟨Z1783,Z5714,Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6676 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3829,(R (R Z7437 u40 40) u104 104),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z764 15),Z5021,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6908 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩,⟨Z4104,(R (R Z7715 u40 40) u104 104),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z152,Z4518,Z152,Z152⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5423 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3432,(R (R Z7113 u92 92) u108 108),Z3432,Z3432⟩⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨(R u22 Z1505 22),(R Z5555 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2524 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3665,(R (R Z7252 u82 82) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4954,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨(R u63 Z2811 63),(R Z6748 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3882,(R Z7575 u92 92),Z3882,Z3882⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5054 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1967,Z6040,Z1967,Z1967⟩,⟨(R u126 (R u122 Z3222 122) 126),Z6940,(R u126 (R u122 Z3222 122) 126),(R u126 (R u122 Z3222 122) 126)⟩,⟨(R Z4156 u78 78),Z7757,(R Z4156 u78 78),(R Z4156 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u65 Z22 65)⟩,⟨Z1049,(R (R Z5112 u78 78) u90 90),Z1049,Z1049⟩,⟨Z2029,Z6092,Z2029,Z2029⟩,⟨(R u127 Z3259 127),Z6992,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z194,Z4590,Z194,Z194⟩,⟨Z1305,Z5468,Z1305,Z1305⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨Z3496,(R Z7173 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z446 65),(R Z4822 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1628 u24 24),Z5605,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),Z6580,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3726,Z7321,Z3726,Z3726⟩⟩,⟨⟨(R u15 Z727 15),Z4981,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5814 u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u88 Z2889 88),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z4018,(R Z7639 u92 92),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1093 22),(R (R Z5146 u78 78) u124 124),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6172 u82 82),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u127 Z3300 127),(R Z7027 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z262,(R Z4686 u124 124),Z262,Z262⟩,⟨Z1398,(R Z5510 u90 90),Z1398,Z1398⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6420,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3582,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3582,Z3582⟩⟩,⟨⟨Z512,Z4862,Z512,Z512⟩,⟨Z1712,(R Z5670 u124 124),Z1712,Z1712⟩,⟨(R u84 Z2683 84),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3763,(R (R Z7379 u40 40) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z751 79),Z5006,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R Z5962 u82 82),Z1905,Z1905⟩,⟨(R u127 Z3062 127),(R Z6884 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4070,(R (R Z7690 u40 40) u104 104),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4478,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5178 u78 78),Z1167,Z1167⟩,⟨Z2235,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2235,Z2235⟩,⟨Z3372,Z7069,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z309 15),Z4741,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1479,(R Z5537 u90 90),Z1479,Z1479⟩,⟨(R Z2479 u40 40),(R Z6472 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3637,(R (R Z7235 u82 82) u92 92),Z3637,Z3637⟩⟩,⟨⟨Z581,(R (R Z4907 u78 78) u90 90),Z581,Z581⟩,⟨Z1789,Z5721,Z1789,Z1789⟩,⟨Z2750,Z6696,Z2750,Z2750⟩,⟨Z3837,Z7451,Z3837,Z3837⟩⟩,⟨⟨(R u15 Z768 15),Z5026,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1941,Z6006,Z1941,Z1941⟩,⟨(R u127 Z3165 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4111,Z7730,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4532,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1254,(R Z5428 u90 90),Z1254,Z1254⟩,⟨(R Z2263 u42 42),Z6260,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3439,(R (R Z7121 u40 40) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4766 u78 78) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1512,(R Z5562 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6526,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3677,(R Z7263 u82 82),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z634 15),Z4960,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,(R Z5777 u124 124),Z1820,Z1820⟩,⟨(R u127 Z2834 127),(R Z6754 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3930,Z7586,Z3930,Z3930⟩⟩,⟨⟨(R Z888 u20 20),(R Z5092 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1971 u104 104),Z6052,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z3233 63),Z6960,(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨(R Z4172 u78 78),Z7766,(R Z4172 u78 78),(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4362 u124 124),Z7840,(R u65 Z27 65)⟩,⟨Z1069,(R Z5118 u78 78),Z1069,Z1069⟩,⟨Z2102,(R Z6122 u92 92),Z2102,Z2102⟩,⟨(R u127 Z3263 127),Z6999,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4616 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,Z5477,Z1366,Z1366⟩,⟨Z2357,(R (R Z6323 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3525,(R Z7179 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z452 65),Z4828,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1646 88),(R Z5615 u124 124),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2634 113),Z6594,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3738,Z7326,Z3738,Z3738⟩⟩,⟨⟨(R u15 Z732 15),Z4988,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5857,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u88 Z2903 88),Z6839,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z4034,(R Z7650 u92 92),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5152 u78 78),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u106 Z2180 106),(R Z6184 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3323,Z7034,Z3323,Z3323⟩⟩,⟨⟨Z277,(R Z4704 u124 124),Z277,Z277⟩,⟨Z1406,(R (R Z5519 u90 90) u124 124),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3595,(R Z7216 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z543 79),(R Z4866 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1736 u42 42),(R Z5700 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3773,Z7413,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z755 79),(R Z5010 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨Z3091,(R Z6896 u108 108),Z3091,Z3091⟩,⟨Z4080,Z7697,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4494,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5185 u78 78) u124 124),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2240 u108 108),(R Z6212 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3393,Z7097,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z320 15),Z4746,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1494,(R Z5542 u90 90),Z1494,Z1494⟩,⟨(R Z2504 u104 104),(R Z6482 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3644,(R Z7242 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z590,(R Z4911 u78 78),Z590,Z590⟩,⟨Z1798,(R Z5741 u124 124),Z1798,Z1798⟩,⟨(R u22 Z2766 22),(R (R Z6724 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3861,(R (R Z7471 u40 40) u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u79 Z792 79),Z5042,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1947 u40 40),(R Z6012 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 (R u122 Z3210 122) 126),Z6921,(R u126 (R u122 Z3210 122) 126),(R u126 (R u122 Z3210 122) 126)⟩,⟨(R Z4132 u78 78),(R (R Z7741 u40 40) u104 104),(R Z4132 u78 78),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨Z172,Z4542,Z172,Z172⟩,⟨(R (R Z1285 u90 90) u121 121),Z5439,(R (R Z1285 u90 90) u121 121),(R (R Z1285 u90 90) u121 121)⟩,⟨Z2301,(R (R Z6268 u40 40) u104 104),Z2301,Z2301⟩,⟨Z3456,(R Z7132 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z390,Z4807,Z390,Z390⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z5573 u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3686,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z659 79),(R Z4964 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1827,(R Z5784 u124 124),Z1827,Z1827⟩,⟨(R u127 Z2847 127),(R (R Z6759 u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R Z3993 u90 90),(R (R Z7605 u40 40) u104 104),(R Z3993 u90 90),(R Z3993 u90 90)⟩⟩,⟨⟨(R u84 Z948 84),(R Z5098 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨(R u63 Z3247 63),(R Z6972 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R (R Z4184 u78 78) u124 124),(R (R Z7778 u40 40) u104 104),(R (R Z4184 u78 78) u124 124),(R (R Z4184 u78 78) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4324,(R (R Z7799 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5104 u78 78) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1999 u40 40),(R (R Z6074 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3252 127),Z6983,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u84 Z181 84),Z4558,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1291,(R Z5452 u124 124),Z1291,Z1291⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨Z3464,(R (R Z7154 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z406,(R Z4814 u90 90),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5581 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6552 u108 108),Z2594,Z2594⟩,⟨Z3703,(R (R Z7285 u82 82) u108 108),Z3703,Z3703⟩⟩,⟨⟨Z689,(R Z4970 u90 90),Z689,Z689⟩,⟨Z1838,Z5803,Z1838,Z1838⟩,⟨Z2859,Z6784,Z2859,Z2859⟩,⟨Z4000,Z7630,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4379 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z5128 u78 78),Z1075,Z1075⟩,⟨(R u106 Z2110 106),Z6136,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3272 63),Z7010,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1388 u92 92),(R Z5497 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2377 126),Z6344,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3538,(R Z7184 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z471,Z4845,Z471,Z471⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5639,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R Z6612 u108 108),Z2652,Z2652⟩,⟨Z3746,(R Z7341 u92 92),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z744 79),Z4997,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,(R Z5887 u82 82),Z1893,Z1893⟩,⟨(R u49 Z2930 49),(R Z6858 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨(R Z4043 u124 124),(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R Z4043 u124 124),(R Z4043 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1151 u24 24),(R Z5159 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2191,(R Z6194 u82 82),Z2191,Z2191⟩,⟨Z3328,(R Z7044 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4724 u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1420 u20 20),(R Z5528 u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6454 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3616,(R Z7225 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z555 79),Z4890,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1761 u114 114),Z5711,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2732 113),(R Z6656 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3823,(R (R Z7429 u92 92) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z761 15),Z5017,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨Z3096,(R (R Z6905 u82 82) u92 92),Z3096,Z3096⟩,⟨Z4092,(R (R Z7712 u40 40) u104 104),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4508 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5420 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2250,(R Z6222 u82 82),Z2250,Z2250⟩,⟨Z3417,(R Z7107 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4754 u78 78) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1500,(R Z5548 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6500,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3652,(R Z7249 u82 82),Z3652,Z3652⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4919 u78 78) u124 124),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1811,Z5758,Z1811,Z1811⟩,⟨(R (R Z2802 u86 86) u114 114),(R Z6743 u108 108),(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,⟨Z3875,(R Z7568 u92 92),Z3875,Z3875⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5049 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨(R u126 Z3218 126),Z6936,(R u126 Z3218 126),(R u126 Z3218 126)⟩,⟨(R Z4146 u78 78),(R (R Z7751 u40 40) u104 104),(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z5109 u78 78) u90 90),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2025 u104 104),(R Z6084 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3256 127),Z6988,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u84 Z186 84),Z4576,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1299,Z5464,Z1299,Z1299⟩,⟨Z2343,Z6307,Z2343,Z2343⟩,⟨Z3489,(R Z7164 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z434 65),(R Z4818 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5599,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6570,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3719,Z7297,Z3719,Z3719⟩⟩,⟨⟨Z693,(R Z4976 u90 90),Z693,Z693⟩,⟨Z1854,(R Z5809 u124 124),Z1854,Z1854⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6811 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z4008,(R (R (R Z7636 u40 40) u92 92) u104 104),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4392 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1084 22),(R Z5138 u78 78),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u106 Z2167 106),(R Z6152 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7019 u40 40) u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z247,Z4678,Z247,Z247⟩,⟨Z1393,(R Z5504 u124 124),Z1393,Z1393⟩,⟨(R u106 Z2385 106),Z6408,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3572,(R Z7191 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u106 Z489 106),Z4855,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5653,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u20 20),(R (R Z6632 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3760,(R (R Z7355 u40 40) u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z748 79),Z5002,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,Z5956,Z1899,Z1899⟩,⟨(R u63 Z3024 63),(R Z6869 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4062,(R (R Z7680 u92 92) u108 108),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4470,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R (R Z5163 u78 78) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,(R Z6202 u82 82),Z2212,Z2212⟩,⟨Z3355,(R Z7050 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z302 15),Z4738,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1470,(R Z5533 u90 90),Z1470,Z1470⟩,⟨(R Z2476 u40 40),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3620,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z567,(R Z4899 u124 124),Z567,Z567⟩,⟨Z1786,(R Z5715 u124 124),Z1786,Z1786⟩,⟨(R u113 Z2743 113),(R Z6678 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3830,(R Z7439 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z765 15),Z5023,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,(R (R Z6002 u40 40) u104 104),Z1932,Z1932⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6909 u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩,⟨Z4106,(R (R Z7716 u40 40) u104 104),Z4106,Z4106⟩⟩⟩,⟨⟨⟨Z159,Z4520,Z159,Z159⟩,⟨Z1235,(R Z5425 u90 90),Z1235,Z1235⟩,⟨Z2260,(R Z6248 u92 92),Z2260,Z2260⟩,⟨Z3433,(R Z7115 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z375 u40 40),(R Z4759 u78 78),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1506,(R (R Z5557 u90 90) u124 124),Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6512,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3668,(R Z7254 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z618,Z4955,Z618,Z618⟩,⟨Z1815,Z5774,Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R Z6749 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3883,(R Z7576 u92 92),Z3883,Z3883⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5088 u78 78) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1968,Z6042,Z1968,Z1968⟩,⟨(R u126 Z3223 126),(R Z6941 u108 108),(R u126 Z3223 126),(R u126 Z3223 126)⟩,⟨(R Z4158 u78 78),(R Z7759 u108 108),(R Z4158 u78 78),(R Z4158 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u65 Z23 65)⟩,⟨Z1063,(R (R (R Z5113 u78 78) u90 90) u124 124),Z1063,Z1063⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u127 Z3260 127),Z6993,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4600,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z5469,Z1341,Z1341⟩,⟨Z2348,Z6318,Z2348,Z2348⟩,⟨Z3498,(R Z7175 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z447 65),(R Z4823 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1629,(R Z5606 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R Z6584 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3729,Z7322,Z3729,Z3729⟩⟩,⟨⟨(R u15 Z728 15),Z4982,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1867 u104 104),Z5828,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z6824 u92 92) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z4028,(R Z7641 u92 92),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4412 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1094 22),(R Z5148 u78 78),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2171 106),(R Z6174 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,(R Z7028 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u22 Z263 22),(R Z4688 u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1400,(R Z5511 u90 90),Z1400,Z1400⟩,⟨Z2401,(R (R Z6422 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3585,(R (R Z7197 u82 82) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z518 15),Z4863,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1733 u42 42),Z5675,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u84 Z2692 84),(R (R Z6639 u40 40) u104 104),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3764,(R (R Z7381 u40 40) u104 104),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z752 79),Z5007,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,(R Z5964 u82 82),Z1906,Z1906⟩,⟨(R u127 Z3063 127),Z6886,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4072,Z7691,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4482,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5179 u78 78),Z1168,Z1168⟩,⟨(R Z2236 u108 108),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,(R Z7070 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z315 15),Z4742,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1481,(R Z5538 u90 90),Z1481,Z1481⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6474 u92 92) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3639,(R (R Z7236 u82 82) u92 92),Z3639,Z3639⟩⟩,⟨⟨Z585,(R Z4908 u78 78),Z585,Z585⟩,⟨Z1791,(R Z5723 u124 124),Z1791,Z1791⟩,⟨Z2753,Z6702,Z2753,Z2753⟩,⟨Z3854,Z7459,Z3854,Z3854⟩⟩,⟨⟨(R u79 Z789 79),(R Z5027 u124 124),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1942,Z6008,Z1942,Z1942⟩,⟨(R u127 Z3166 127),(R Z6914 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4114 u124 124),Z7733,(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4536,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1259,(R (R Z5429 u90 90) u124 124),Z1259,Z1259⟩,⟨(R Z2264 u42 42),(R (R Z6265 u40 40) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3451,(R Z7123 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4799 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u22 Z1514 22),(R Z5563 u90 90),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2536 113),Z6534,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3680,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z656 79),Z4961,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R Z6755 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3976,(R (R Z7590 u40 40) u104 104),Z3976,Z3976⟩⟩,⟨⟨Z917,(R Z5093 u78 78),Z917,Z917⟩,⟨(R Z1972 u104 104),(R Z6056 u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3234 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨(R Z4174 u78 78),(R Z7771 u108 108),(R Z4174 u78 78),(R Z4174 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4364 u124 124),(R Z7844 u108 108),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R Z5123 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2104 u42 42),(R Z6124 u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3264,Z7001,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z226 65),Z4628,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1381,(R Z5479 u124 124),Z1381,Z1381⟩,⟨Z2363,(R (R Z6324 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3527,(R Z7180 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z455,Z4834,Z455,Z455⟩,⟨(R u88 Z1647 88),Z5619,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2635 113),Z6596,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,Z7328,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z735 15),(R Z4989 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R Z5858 u124 124),Z1871,Z1871⟩,⟨(R Z2906 u104 104),(R (R Z6841 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z4036,(R (R (R Z7653 u40 40) u92 92) u104 104),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5153 u78 78),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u122 (R u106 Z2181 106) 122),(R (R Z6186 u82 82) u92 92),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3324,(R Z7038 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z286,Z4710,Z286,Z286⟩,⟨Z1407,(R Z5521 u90 90),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3596,(R Z7217 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z544 79),Z4871,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1737 u42 42),(R Z5703 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2707 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3774,Z7419,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z757 79),Z5012,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,(R Z5982 u92 92),Z1919,Z1919⟩,⟨(R Z3092 u58 58),Z6898,(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨Z4081,(R (R Z7698 u40 40) u104 104),Z4081,Z4081⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5187 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2241,(R (R Z6214 u82 82) u108 108),Z2241,Z2241⟩,⟨Z3395,(R (R Z7100 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z335 79),Z4747,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1495,(R Z5543 u90 90),Z1495,Z1495⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6483 u92 92),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3645,(R (R Z7243 u82 82) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z593,(R Z4912 u78 78),Z593,Z593⟩,⟨Z1799,(R Z5748 u124 124),Z1799,Z1799⟩,⟨(R u22 Z2769 22),Z6729,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3863,(R (R Z7472 u40 40) u104 104),Z3863,Z3863⟩⟩,⟨⟨(R u79 Z793 79),Z5043,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1948 u40 40),Z6014,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z3212 126),(R (R Z6925 u40 40) u104 104),(R u126 Z3212 126),(R u126 Z3212 126)⟩,⟨(R (R Z4134 u78 78) u90 90),Z7742,(R (R Z4134 u78 78) u90 90),(R (R Z4134 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4544,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1286 u90 90) u121 121),(R Z5441 u124 124),(R (R Z1286 u90 90) u121 121),(R (R Z1286 u90 90) u121 121)⟩,⟨Z2303,Z6272,Z2303,Z2303⟩,⟨Z3458,Z7134,Z3458,Z3458⟩⟩,⟨⟨(R u88 Z391 88),Z4809,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1553,(R Z5574 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3688,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z660 79),(R Z4966 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1828,(R Z5786 u124 124),Z1828,Z1828⟩,⟨(R u127 Z2849 127),(R Z6762 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R Z3994 u90 90),(R (R (R Z7613 u40 40) u104 104) u108 108),(R Z3994 u90 90),(R Z3994 u90 90)⟩⟩,⟨⟨(R u84 Z950 84),(R Z5099 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1976 u104 104),Z6066,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3248 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨(R Z4314 u90 90),(R (R Z7779 u40 40) u104 104),(R Z4314 u90 90),(R Z4314 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4326,(R (R Z7800 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5105 u78 78) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2001 u40 40),(R (R Z6075 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3253 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u84 Z183 84),Z4560,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1293,Z5454,Z1293,Z1293⟩,⟨Z2319,Z6300,Z2319,Z2319⟩,⟨Z3465,(R (R Z7155 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z414 1),(R Z4815 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5582 u90 90) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),Z6556,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3704,(R Z7290 u82 82),Z3704,Z3704⟩⟩,⟨⟨Z690,(R Z4971 u90 90),Z690,Z690⟩,⟨(R Z1843 u40 40),(R Z5805 u124 124),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2860,(R (R Z6786 u40 40) u104 104),Z2860,Z2860⟩,⟨Z4002,(R Z7633 u92 92),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4380 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1081 22),(R Z5129 u78 78),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u106 Z2113 106),(R (R Z6142 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3273 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4638,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1389 u92 92),Z5500,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u106 Z2379 106),(R Z6402 u92 92),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3542,(R Z7185 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R Z481 u42 42),(R Z4847 u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5641 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,Z6618,Z2653,Z2653⟩,⟨Z3756,Z7343,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z745 79),Z4998,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,Z5930,Z1894,Z1894⟩,⟨(R u49 Z2932 49),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4044 u124 124),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R Z5160 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2193,(R Z6196 u82 82),Z2193,Z2193⟩,⟨Z3351,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4733 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1447,(R Z5529 u90 90),Z1447,Z1447⟩,⟨Z2454,(R Z6456 u92 92),Z2454,Z2454⟩,⟨Z3617,(R (R Z7227 u82 82) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z556 79),(R Z4892 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6662,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3826,(R Z7430 u92 92),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z762 15),Z5018,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,Z5994,Z1929,Z1929⟩,⟨(R Z3097 u58 58),(R Z6906 u82 82),(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨Z4098,(R (R (R Z7713 u40 40) u104 104) u108 108),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z141,Z4514,Z141,Z141⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5421 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2251,(R Z6226 u82 82),Z2251,Z2251⟩,⟨Z3418,(R Z7110 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z346 79),(R Z4755 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1502 22),(R Z5553 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),Z6504,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3661,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4952 u90 90),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1812,(R Z5759 u124 124),Z1812,Z1812⟩,⟨Z2806,Z6744,Z2806,Z2806⟩,⟨Z3880,(R Z7570 u92 92),Z3880,Z3880⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5051,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1959,(R Z6034 u82 82),Z1959,Z1959⟩,⟨(R u126 (R u122 Z3220 122) 126),Z6937,(R u126 (R u122 Z3220 122) 126),(R u126 (R u122 Z3220 122) 126)⟩,⟨(R Z4148 u78 78),(R (R Z7752 u40 40) u104 104),(R Z4148 u78 78),(R Z4148 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R (R Z7820 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5110 u78 78) u90 90),Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z6088,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3257 127),Z6989,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4580,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1300,Z5465,Z1300,Z1300⟩,⟨Z2344,Z6312,Z2344,Z2344⟩,⟨Z3493,(R Z7165 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z437 65),(R Z4820 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,Z5600,Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3722,Z7305,Z3722,Z3722⟩⟩,⟨⟨Z694,(R (R Z4977 u90 90) u124 124),Z694,Z694⟩,⟨Z1860,Z5811,Z1860,Z1860⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6813 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z4012,(R Z7637 u92 92),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4400 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1085 22),(R Z5139 u78 78),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u122 (R u106 Z2168 106) 122),Z6158,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7020 u40 40) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z249,Z4680,Z249,Z249⟩,⟨Z1395,(R Z5506 u124 124),Z1395,Z1395⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6412,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3575,(R Z7192 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u106 Z500 106),(R Z4857 u124 124),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5663,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u20 20),(R (R (R Z6634 u40 40) u104 104) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3761,Z7360,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z749 79),Z5003,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,Z5958,Z1900,Z1900⟩,⟨(R u63 Z3025 63),(R Z6874 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4064,(R Z7683 u92 92),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5167 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R Z6204 u82 82),Z2214,Z2214⟩,⟨Z3357,(R Z7051 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z305 15),Z4739,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1471,(R Z5534 u90 90),Z1471,Z1471⟩,⟨Z2477,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2477,Z2477⟩,⟨Z3632,(R (R (R Z7233 u82 82) u92 92) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z579,(R Z4901 u124 124),Z579,Z579⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨(R u113 Z2744 113),(R Z6679 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3831,Z7442,Z3831,Z3831⟩⟩,⟨⟨(R u15 Z766 15),Z5024,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,(R (R Z6003 u40 40) u104 104),Z1933,Z1933⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩,⟨Z4108,(R Z7723 u108 108),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4522,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1236,(R Z5426 u90 90),Z1236,Z1236⟩,⟨Z2261,Z6252,Z2261,Z2261⟩,⟨Z3434,(R Z7116 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4762 u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u22 Z1508 22),(R Z5560 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2532 113),(R Z6516 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3670,(R Z7255 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z621 15),Z4956,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z5775,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6751 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3885,Z7578,Z3885,Z3885⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5089 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1969,Z6044,Z1969,Z1969⟩,⟨(R u126 Z3227 126),Z6943,(R u126 Z3227 126),(R u126 Z3227 126)⟩,⟨(R Z4160 u78 78),(R Z7761 u108 108),(R Z4160 u78 78),(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4354,(R (R Z7828 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1064,(R Z5116 u78 78),Z1064,Z1064⟩,⟨Z2095,Z6096,Z2095,Z2095⟩,⟨(R u127 Z3261 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4606,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z5470,Z1343,Z1343⟩,⟨Z2350,Z6320,Z2350,Z2350⟩,⟨Z3505,(R Z7177 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4824 u90 90) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1630 u24 24),Z5613,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3733,Z7324,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z729 15),Z4983,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1868 u108 108),Z5853,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u88 Z2898 88),(R Z6827 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z4030,(R (R (R Z7645 u40 40) u92 92) u104 104),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4413 u90 90) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1095 22),(R Z5149 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R Z6176 u82 82),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨Z3318,(R Z7029 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u22 Z267 22),Z4696,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1401,(R Z5517 u90 90),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6423 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3589,(R Z7199 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z519 15),Z4864,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1734 u42 42),Z5676,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2694 u114 114) u124 124),(R (R Z6640 u40 40) u104 104),(R (R Z2694 u114 114) u124 124),(R (R Z2694 u114 114) u124 124)⟩,⟨Z3765,(R Z7411 u92 92),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z753 79),Z5008,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1913,Z5968,Z1913,Z1913⟩,⟨(R (R Z3068 u121 121) u124 124),Z6888,(R (R Z3068 u121 121) u124 124),(R (R Z3068 u121 121) u124 124)⟩,⟨Z4074,Z7694,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4484,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R (R Z5181 u78 78) u124 124),Z1181,Z1181⟩,⟨(R Z2237 u108 108),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,(R (R Z7075 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z317 15),Z4743,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1482,(R Z5539 u90 90),Z1482,Z1482⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6476 u92 92) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3641,(R Z7238 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z587,(R Z4909 u78 78),Z587,Z587⟩,⟨Z1796,(R Z5730 u124 124),Z1796,Z1796⟩,⟨(R u22 Z2757 22),(R Z6714 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3858,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u79 Z790 79),Z5033,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1943,(R Z6010 u108 108),Z1943,Z1943⟩,⟨(R u126 (R u122 Z3208 122) 126),(R Z6915 u82 82),(R u126 (R u122 Z3208 122) 126),(R u126 (R u122 Z3208 122) 126)⟩,⟨(R Z4116 u124 124),(R (R Z7734 u40 40) u104 104),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4538,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1273,Z5432,Z1273,Z1273⟩,⟨Z2295,(R (R Z6266 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3452,Z7128,Z3452,Z3452⟩⟩,⟨⟨(R u88 Z382 88),Z4800,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u22 Z1517 22),(R (R Z5564 u90 90) u124 124),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u121 121),Z6536,(R (R (R u113 Z2540 113) u114 114) u121 121),(R (R (R u113 Z2540 113) u114 114) u121 121)⟩,⟨Z3682,(R Z7270 u82 82),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z657 79),Z4962,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,Z5780,Z1822,Z1822⟩,⟨(R u127 Z2840 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨(R Z3978 u78 78),(R Z7592 u108 108),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5094 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z3238 63),Z6968,(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R Z4176 u78 78),Z7774,(R Z4176 u78 78),(R Z4176 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4374 u90 90),(R Z7846 u108 108),(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R Z5124 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2105 u42 42),Z6126,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3269 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4630,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,(R Z5486 u124 124),Z1382,Z1382⟩,⟨(R Z2370 u42 42),Z6328,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3528,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z459,Z4835,Z459,Z459⟩,⟨(R Z1655 u92 92),Z5621,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2636 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3741,(R Z7332 u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z741 15),Z4991,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5860 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2926 49),(R Z6843 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z4038,(R (R (R Z7660 u40 40) u92 92) u104 104),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5154 u78 78),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u122 (R u106 Z2182 106) 122),(R (R Z6188 u82 82) u92 92),(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨Z3325,(R Z7040 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4712,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1410,(R Z5522 u90 90),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6442,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3613,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z545 79),Z4872,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u106 Z1749 106),(R Z5705 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2719 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3793,(R Z7423 u92 92),Z3793,Z3793⟩⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨Z1920,(R Z5984 u92 92),Z1920,Z1920⟩,⟨(R Z3093 u58 58),Z6899,(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨Z4084,Z7702,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1216 88),(R (R Z5188 u78 78) u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2247,(R (R Z6216 u82 82) u108 108),Z2247,Z2247⟩,⟨Z3397,(R Z7102 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z340 79),Z4748,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1496,(R Z5545 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z6488 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3647,(R Z7245 u82 82),Z3647,Z3647⟩⟩,⟨⟨Z602,(R Z4915 u78 78),Z602,Z602⟩,⟨Z1800,(R Z5750 u124 124),Z1800,Z1800⟩,⟨(R u126 Z2781 126),(R Z6731 u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3864,(R Z7481 u108 108),Z3864,Z3864⟩⟩,⟨⟨(R u79 Z794 79),Z5044,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1950 u40 40),Z6018,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 (R u122 Z3214 122) 126),Z6930,(R u126 (R u122 Z3214 122) 126),(R u126 (R u122 Z3214 122) 126)⟩,⟨(R (R Z4136 u78 78) u90 90),(R Z7743 u108 108),(R (R Z4136 u78 78) u90 90),(R (R Z4136 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4548 u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1287 u121 121),Z5449,(R Z1287 u121 121),(R Z1287 u121 121)⟩,⟨Z2312,(R Z6276 u108 108),Z2312,Z2312⟩,⟨Z3460,(R Z7140 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u88 Z393 88),Z4810,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5577 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3697,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3697,Z3697⟩⟩,⟨⟨Z678,(R Z4967 u90 90),Z678,Z678⟩,⟨Z1832,Z5791,Z1832,Z1832⟩,⟨(R u127 Z2850 127),Z6780,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R Z3995 u90 90),(R (R Z7615 u40 40) u104 104),(R Z3995 u90 90),(R Z3995 u90 90)⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5100 u78 78) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u127 Z3249 127),(R (R Z6977 u92 92) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨(R Z4316 u90 90),(R Z7782 u108 108),(R Z4316 u90 90),(R Z4316 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25290 ok25290)
