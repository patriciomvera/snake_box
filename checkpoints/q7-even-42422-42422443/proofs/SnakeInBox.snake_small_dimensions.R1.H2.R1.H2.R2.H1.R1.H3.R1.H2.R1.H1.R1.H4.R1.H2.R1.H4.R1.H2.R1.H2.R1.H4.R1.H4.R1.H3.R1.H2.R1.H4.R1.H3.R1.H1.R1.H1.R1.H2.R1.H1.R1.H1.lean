import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 1826959) (lf 7527172387765978988572) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 122604942491660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 9932865556) (lf 16175194319) (lf 16175194319))) (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1941645) (lf 113263120072776) (lf 1941645) (lf 1941645)) (node (lf 16443400389) (lf 1004418177033715754) (lf 16443400389) (lf 16443400389)) (node (lf 2023639) (lf 11945869362) (lf 2023639) (lf 2023639))) (node (node (lf 11745222795) (lf 981886984287633466) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 981896881033134156) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 14966898758) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 13154058308) (lf 2056431) (lf 2056431))) (node (node (lf 48929945346069) (lf 100067638165528) (lf 48929945346069) (lf 48929945346069)) (node (lf 1614019) (lf 9298239989218691383372) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 74772964999176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 9298140883638609985564) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 81370236518420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 101161244229668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885902347) (lf 1008895936393117712) (lf 2885902347) (lf 2885902347)) (node (lf 16174669969) (lf 138552290541646) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 122607492595762) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134904) (lf 12348522552) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10805715081) (lf 85771570872336) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 7527109351664846848054) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 14094426194) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 13556711498) (lf 2105597) (lf 2105597))) (node (node (lf 3959644179) (lf 963875879145439256) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 74773166325768) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 115457848393736) (lf 7449960491) (lf 7449960491)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 1315106069256880132) (lf 12886376512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713566560397) (lf 1564708) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 1062977062656868388) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 1474595) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 1080962878293278766) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 108864469516348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 12348751928) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 864790094165835792) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 8043699256020504772672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 16375513183) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 129757942218856) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 1135026961187029016) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 14966390792) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930637) (lf 93467883945996) (lf 68727060930637) (lf 68727060930637)) (lf 3244349))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 138550679928886) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532684431) (lf 1004411579695415334) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549875) (lf 101166478721066) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246853) (lf 14631067738) (lf 10537246853) (lf 10537246853)) (node (lf 1098979476296319124) (lf 1135009372759359546) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057741) (lf 945863686705791044) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 111056580591676) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147990677) (lf 981870486713761816) (lf 12147990677) (lf 12147990677)) (node (lf 1564855) (lf 8265060189303468556360) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 129757338239068) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457297)) (node (node (lf 188431) (lf 837768497206870044) (lf 188431) (lf 188431)) (node (lf 99135754527523827993837576) (lf 1004393985764278284) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175177933) (lf 9395961868) (lf 16175177933) (lf 16175177933)) (lf 3162439)))) (node (node (node (node (lf 90119) (lf 3490127) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 9298059818845317169180) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 1099000914021089292) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 828753594659684388) (lf 16040911023) (lf 16040911023))) (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810471) (lf 131954818023496) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283332) (lf 860288695843356722) (lf 16376283332) (lf 16376283332)) (node (lf 16577781975) (lf 107764085456946) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1008911880586788928) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 963883582035247182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 1044943978019749958) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 134153572876356) (lf 2023647) (lf 2023647))) (node (node (lf 48929945329673) (lf 112162266251288) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760200) (lf 801715506637062152) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 12081020974) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1098983322371915796) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952553) (lf 13153894436) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476770955) (lf 13087703064) (lf 11476770955) (lf 11476770955)) (node (lf 131954281660560) (lf 123159932829786) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553853078) (lf 1062954527366152242) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 1062950674377441336) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 95667175669776) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 9298059833138968330294) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 778328) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 134153975529546) (lf 2105585) (lf 2105585))) (node (node (lf 12550643867) (lf 918844280247222296) (lf 12550643867) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 1004400582565707784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 129751499767816) (lf 16846266603) (lf 16846266603)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 14362771542) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 122609640030244) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 101166210285606) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474035109892) (lf 12483584058) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213598867) (lf 9298059828740921819182) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407790235) (lf 14965997628) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889361469) (lf 134152767569976) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15944596496389) (lf 8265006115321614434320) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311901) (lf 7896134310629814681664) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 122609640112210) (lf 7852630117) (lf 7852630117)) (lf 3178761)) (node (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 105012487979016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408012) (lf 7305739392490930634764) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 12550791339) (lf 123157785346106) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998018190) (lf 122606687289382) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549813) (lf 107763548586026) (lf 16980549813) (lf 16980549813))) (node (node (lf 7526974222789667537028) (lf 16107044899) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 963875885453852736) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861196) (lf 122608700555332) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105000128748) (lf 753724) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1677910035) (lf 1474584) (lf 1677910035) (lf 1677910035)) (node (lf 11806208975238779568160) (lf 8265105225299742343240) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 1099008064269221996) (lf 7047274535) (lf 7047274535)) (lf 3293461)) (node (node (lf 1319063) (lf 981883685282988060) (lf 1319063) (lf 1319063)) (node (lf 128106595147913) (lf 882810539720867852) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484301) (lf 134149814779916) (lf 16980484301) (lf 16980484301)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 9298077833243826683932) (lf 4362346521) (lf 4362346521)) (node (lf 129206375243915) (lf 860285395295158292) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129856946281) (lf 11408850980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452175) (lf 119860458373196) (lf 11745452175) (lf 11745452175)) (node (lf 134154513055892) (lf 1004410480989077554) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896633) (lf 11946098738) (lf 16577896633) (lf 16577896633))) (node (node (lf 1224988445433233416) (lf 1008918477656555596) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 1080981570393604182) (lf 1515577) (lf 1515577)) (node (lf 15101313184) (lf 13557555274) (lf 15101313184) (lf 15101313184)) (node (lf 9445859000902036996286) (lf 8707908145663846449220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054144109948558278664) (lf 123157382692888) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940559313576148996) (lf 9298240000213807661152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257865) (lf 828737104401334280) (lf 15638257865) (lf 15638257865)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3293533) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 112161863598126) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 122607492284452) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 108857557303332) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 138553498501216) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287234073) (lf 12819300408) (lf 53332287234073) (lf 53332287234073)) (node (lf 8255135803) (lf 7748515317645549535288) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 9298140900131284402234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1826908) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 134154512400466) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627467) (lf 1008916274136809496) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 882810539452432392) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 828739301008506892) (lf 16040943787) (lf 16040943787)) (lf 3359031))) (node (node (node (lf 882786900221427845) (lf 3228009) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127005338427527) (lf 16912908412) (lf 127005338427527) (lf 127005338427527)) (node (lf 129756131000460) (lf 127556167467044) (lf 129756131000460) (lf 129756131000460)) (node (lf 1675407238955417700) (lf 108862791794726) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537246859) (lf 13422362659) (lf 10537246859) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 963870387895713846) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126021967331803290) (lf 134155384815676) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 1062950674377703480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243006692703223812) (lf 9298167898639304491024) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1423205656064114716) (lf 8855401031261475225664) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564517) (lf 1062972121699680338) (lf 7852564517) (lf 7852564517)) (lf 3326217)) (node (node (lf 720662262378037388) (lf 112160655638556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 122604674056200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 9395732492) (lf 16175177963) (lf 16175177963)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 112163071557696) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 1004400584847409194) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664461493) (lf 11409260586) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 102266662314042) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508519) (lf 1135012671294242880) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839492374438441746460) (lf 1062957277017636932) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 974959) (lf 115454627168316) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 13690830872) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705568800) (lf 9298167929425630068808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375)) (lf 3391773)) (node (node (lf 1269911) (lf 8264979100320919928860) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 1004413776973873164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 93468420816916) (lf 7584211047) (lf 7584211047)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 6510092321) (lf 8265105201110486532124) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 1004411578487455764) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657386792662171752) (lf 891813885987192868) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1812045835) (lf 734172510832263184) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 117661569302606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 11946156082) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443580601) (lf 1062947375842820146) (lf 16443580601) (lf 16443580601))) (node (node (lf 9731956877) (lf 9663873040) (lf 9731956877) (lf 9731956877)) (node (lf 12416639157) (lf 1135026964945403994) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 122609103241290) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 129755660517446) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 864793387331960856) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 1004379691844468744) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461640) (lf 107761266884616) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 160531180961796) (lf 131953073193006) (lf 160531180961796) (lf 160531180961796)) (node (lf 12249124504285601153092) (lf 122608700391460) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577896691) (lf 753700) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 981874339434151964) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 900818893198131246) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 122607895248952) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 108863999754296) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 123154966773776) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 7896107289032050409536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 15839256684) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 16375513176) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1008918473160097816) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 1004411577682149384) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 1044912086343516172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339945998) (lf 134153237332004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 204517485224036) (lf 11140825126) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 9731940485) (lf 13691543628) (lf 9731940485) (lf 9731940485)) (node (lf 134702322573461) (lf 900822192135667770) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 13153894463) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 107758314094652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 864776894657298456) (lf 10537312403) (lf 10537312403)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 127550328922200) (lf 15638241477) (lf 15638241477)) (lf 3260685)) (node (node (lf 87971467526284) (lf 123155772080156) (lf 87971467526284) (lf 87971467526284)) (node (lf 57730333745221) (lf 1098983321566609416) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823949) (lf 882782498684698636) (lf 132507057823949) (lf 132507057823949)) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 123158187999296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309215443) (lf 1004411579963850794) (lf 16309215443) (lf 16309215443)) (node (lf 7986798647) (lf 7231952437086679138354) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 131953476264048) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1008916279774150728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 909835989198389318) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 108864805060676) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 15033171992) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9298122895628379537484) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 882780298319003656) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 1237135) (lf 8043645193033766928412) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 945860934504169484) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 107762072190996) (lf 7449927727) (lf 7449927727)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 7896107269240841109532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 1044940126306500620) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 127553281785876) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205143287027277830) (lf 3219847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15839084684) (lf 117661166649416) (lf 15839084684) (lf 15839084684)) (node (lf 14161584277) (lf 122606955757610) (lf 14161584277) (lf 14161584277)) (node (lf 2023607) (lf 945853783786094642) (lf 2023607) (lf 2023607))) (node (node (lf 13892706443) (lf 1008908582051905594) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 1008918478797406284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 1004418178912763974) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 13154091076) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301641) (lf 102266661453848) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 8855446047466539712540) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 122605479329812) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 491556) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 286744) (lf 5033517067) (lf 5033517067)) (node (lf 1581201) (lf 123159664394326) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951430) (lf 105015306584114) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135256306679992) (lf 945857082320977976) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 720655664502898824) (lf 8043483056850111528976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 7896071254737473241142) (lf 33539064487979) (lf 33539064487979)) (node (lf 876611) (lf 14093639762) (lf 876611) (lf 876611)) (node (lf 17249050865) (lf 13556744266) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 1008911876090232856) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 122604673597448) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266859) (lf 9127526408) (lf 8255266859) (lf 8255266859)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 13423247432) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 778276) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 97867675353126) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000833945388945089052676) (lf 1474723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133602810945683) (lf 8855301942174068244526) (lf 133602810945683) (lf 133602810945683)) (node (lf 138003407855819) (lf 1564732) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 12348784696) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 963869285968166928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 8265060184905422045248) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 16376389748) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 134155988795496) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 1135030259721961496) (lf 51131384569869) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 945860934235734024) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824881924623630630988) (lf 97865930522636) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277117))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 105565599039546) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998051014) (lf 12819152934) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662517) (lf 828755796099006506) (lf 16443662517) (lf 16443662517))) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098979476296319124) (lf 900825490670551104) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555702301) (lf 1004418178778546244) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975724) (lf 111056849027132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12147925125) (lf 1008892084880637976) (lf 12147925125) (lf 12147925125)) (node (lf 1564847) (lf 8855355999663247949896) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 134153237332060) (lf 1892455) (lf 1892455)) (lf 3490065)) (node (node (lf 516119) (lf 864790094971142172) (lf 516119) (lf 516119)) (node (lf 12101532535098123517960) (lf 1004400582834143244) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104127590605) (lf 9395994636) (lf 139104127590605) (lf 139104127590605)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 7896125283639350624284) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 105013292859412) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 11140382756) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174032212100) (lf 3539325) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 138551887888456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14094467220) (lf 105015306321970) (lf 14094467220) (lf 14094467220)) (node (lf 16577781943) (lf 882803389405626418) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 1080969474624847936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 1135020367875637326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 1062972120894373958) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 1044942872669519940) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846101) (lf 113261777895448) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940561512800755778) (lf 8855446081551400173658) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1621357445551800392) (lf 828737102253850632) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 102266258800686) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 122606686879780) (lf 59929625469003) (lf 59929625469003)) (node (lf 1153054011731837160) (lf 1044942872669356068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624254603) (lf 109955994902552) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 131956025983066) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1098983324385181746) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615707) (lf 1098979471933276216) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 12080775184) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 7600923351756606799930) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1826904) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 14093582418) (lf 2105569) (lf 2105569))) (node (node (lf 14698127515) (lf 927851479636181016) (lf 14698127515) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 860288693024784392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 134149546344456) (lf 15906726091) (lf 15906726091)) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 14631207002) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 12818513956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 828753597075750950) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474236461060) (lf 12885426211) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 837769598329110582) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967331868874) (lf 127556167467068) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 101161244491832) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 7527172381168909221904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423172670715281436) (lf 8855365002464456196160) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7315693637) (lf 1044950575089516626) (lf 7315693637) (lf 7315693637)) (lf 3211529)) (node (node (lf 86322065875085) (lf 102265050841116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 74773166751752) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590604) (lf 101164465455116) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 131953878499386) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 1044926379995160614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 108863060230186) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 981890283963367488) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406604316) (lf 107764958068804) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 140754468897004) (lf 15570108476) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1677910023) (lf 12482723864) (lf 1677910023) (lf 1677910023)) (node (lf 11806492703664705601592) (lf 9298122893429356281928) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927751) (lf 1099008066416705644) (lf 7449927751) (lf 7449927751)) (lf 3326229)) (node (node (lf 1319055) (lf 1008905283047260188) (lf 1319055) (lf 1319055)) (node (lf 128106595131529) (lf 1004410478438940684) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167116) (lf 8707908114877520871436) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 8043708243428550230044) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 1004400583371014164) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 97860561813540) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 109960827576454) (lf 3539327) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (node (lf 16376168596) (lf 891817741525762098) (lf 16376168596) (lf 16376168596)) (node (lf 16577798329) (lf 11946131506) (lf 16577798329) (lf 16577798329))) (node (node (lf 1224996691971784716) (lf 1008923975214694486) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 1135024765922148438) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752589668512) (lf 13556768842) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 13288276038) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 131953475846168) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953940561512599404548) (lf 122609640030271) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 9127297032) (lf 16175145189) (lf 16175145189)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3342685) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 113261375242286) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 105015708942372) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 13556596772) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 864780749122306076) (lf 13624369291) (lf 13624369291)) (node (lf 11289920815357227327522) (lf 138554572243056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1549291054346977352) (lf 12348809272) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980599027) (lf 882806687940509752) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 109960827043856) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 9298167921729048674362) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 15570821224) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 753752) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1135017065582231576) (lf 14698111115) (lf 14698111115)) (node (lf 127007486189767) (lf 882780300131205128) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 76969840771084) (lf 16846250187) (lf 16846250187)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 102266795671606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 127550328922148) (lf 1695823) (lf 1695823)) (node (lf 204517485224050) (lf 111061815083046) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 112710479093899) (lf 13422362691) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 981884786405228598) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 891820491177246788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 909834881834975292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1243008891726479364) (lf 10469212184) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1423205656265465884) (lf 9298122889031309770816) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6778560549) (lf 1098993770618060882) (lf 6778560549) (lf 6778560549)) (lf 3178765)) (node (node (lf 87971467575444) (lf 113260167282716) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745223) (lf 1044940126038065160) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639757) (lf 76971720015884) (lf 139104127639757) (lf 139104127639757)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 113262583201856) (lf 15771984011) (lf 15771984011)) (node (lf 12470512451469747699730) (lf 882810541734133802) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 127554758180906) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301739535) (lf 117660831875158) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508503) (lf 918844287226576968) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 1062972120760156228) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 6174736444) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 13825064984) (lf 5838921751) (lf 5838921751)) (node (lf 12953526433) (lf 9298239987019668127816) (lf 12953526433) (lf 12953526433)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863)) (lf 3490077)) (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1269903) (lf 1269903)) (node (lf 127556839325832) (lf 12818939916) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584211023) (lf 101165002326036) (lf 7584211023) (lf 7584211023)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 9298122869240100470812) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 12819005460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723052) (lf 12348489764) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (node (lf 1581231) (lf 119860592590926) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 14966734898) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248886969) (lf 882806686598266936) (lf 17248886969) (lf 17248886969))) (node (node (lf 9731956873) (lf 98965710372880) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 1080987067951743072) (lf 12953526455) (lf 12953526455)) (node (lf 827459) (lf 1044946177043005514) (lf 827459) (lf 827459)) (node (lf 8657969249) (lf 134153707094086) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378259) (lf 1135009369000722456) (lf 1946378259) (lf 1946378259)) (node (lf 15369609413) (lf 860268901815189512) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 8707745983091911983112) (lf 1925227) (lf 1925227)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 160535408844834) (lf 138550143057966) (lf 160535408844834) (lf 160535408844834)) (node (lf 12249124504285601153036) (lf 108864469516324) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846332147) (lf 15570108452) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 1008895937198424092) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617462112403) (lf 918833291707645998) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 1044940129259290680) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 7748524324844804292664) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 131951059927056) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 8265042170506912530496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 15838576735) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 15570108508) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477269) (lf 1135019264605519896) (lf 33537319477269) (lf 33537319477269)) (node (lf 127007083520135) (lf 909832137216704520) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 1062926485121433612) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 113261912113206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 134155384815652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 129753513033766) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537279629) (lf 13690830915) (lf 10537279629) (lf 10537279629)) (node (lf 134702591025301) (lf 918836590645182522) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605901) (lf 13154902084) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792886373586534460) (lf 1098986069003108412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147925139) (lf 900805692213133336) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 9298239982621621616704) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 129757338239064) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 270351) (lf 131951865233436) (lf 270351) (lf 270351)) (node (lf 48933166948361) (lf 1099000913752653832) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 108861046964236) (lf 16175177957) (lf 16175177957)) (lf 3260741))) (node (node (node (lf 9739988966106397196292) (lf 3342709) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400973) (lf 131954281152576) (lf 1400973) (lf 1400973)) (node (lf 14430134419) (lf 1004413778987139114) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 101167015591986) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 864793393975787578) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 1080973873812209736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 1004413780866187334) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 891820484265033796) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 16107044888) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 8265123241897275113548) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 891787497707962376) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 1004418175020449804) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 108861583835156) (lf 7449731119) (lf 7449731119)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8043681221830785957916) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1044957718492545036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205143287027277828) (lf 3391869) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 1044940128319766570) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 97862440943666) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 1135009371618508858) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 1080976072835465292) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 122608834773062) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 127556503011396) (lf 2056383) (lf 2056383))) (node (node (lf 18143619751945) (lf 105565196386328) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 8265123247394833252438) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 93467615510536) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 9298167905236374257692) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688581) (lf 1044940126843371540) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177961) (lf 5906071588) (lf 16175177961) (lf 16175177961))) (node (node (lf 9597722763) (lf 1335320) (lf 9597722763) (lf 9597722763)) (node (lf 1974465) (lf 131955757547606) (lf 1974465) (lf 1974465)) (node (lf 999917328870719638) (lf 122607492628530) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999036600) (lf 101160975827000) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1204243) (lf 8264843985735028801552) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 9298023804341949300790) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 14966997074) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 127556905664586) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361555) (lf 1080969471201902616) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 1004393985495842824) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 9127559176) (lf 7181262891) (lf 7181262891)) (lf 3506479))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 13691682892) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 1826852) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 828753594928267302) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797105876965343236) (lf 1474627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 9298023799943902789678) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 778300) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 127555697705016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 1008905282241953808) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 8855355995265201438784) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 115455096979538) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 134156257230956) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 95667980976156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486430125394151096454) (lf 945830694914506760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 828739301277106188) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 109963645616186) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999912930287337614) (lf 14966636582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 11408998442) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758472325) (lf 15033720928) (lf 13758472325) (lf 13758472325)) (node (lf 134152566751380) (lf 918839889180065856) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725987057693) (lf 107764958036036) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946164) (lf 14093533244) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 810733704834072708) (lf 1134992876326060056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 9298077857433082495048) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 134155384815708) (lf 7986815079) (lf 7986815079)) (lf 3522833)) (node (node (lf 86441664369572614215221262) (lf 900818891990171676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595147973) (lf 860288693293219852) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 127552744914956) (lf 16980484325) (lf 16980484325)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3162451) (lf 155659) (lf 155659)) (node (lf 6509830173) (lf 8043699236229295472668) (lf 6509830173) (lf 6509830173)) (node (lf 129207314784459) (lf 122605478903828) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 93462515236900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 113263388508236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283284) (lf 122607492366386) (lf 16376283284) (lf 16376283284)) (node (lf 16577650871) (lf 108863597101106) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 1135012670153392192) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 981902378591273046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 1098987173548294214) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958111) (lf 1098986069003272260) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846089) (lf 117659824472088) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953832472922519257092) (lf 9298167939321234718810) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1621357445551784008) (lf 101164197019656) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 105564793733166) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 122606955348004) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 1062957271447273508) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 123156241842200) (lf 11476787339) (lf 11476787339)) (node (lf 63225610002451) (lf 138553095848026) (lf 63225610002451) (lf 63225610002451)) (node (lf 53332287348761) (lf 1099000916571226162) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 7305793459875714990136) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422773267) (lf 100065222246416) (lf 3422773267) (lf 3422773267)) (node (lf 67623924883483) (lf 8265006138411358617658) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 1564764) (lf 1876163) (lf 1876163)) (node (lf 2105537) (lf 14093615186) (lf 2105537) (lf 2105537))) (node (node (lf 12550627475) (lf 963880277192015896) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 105012487749640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1098953083654471688) (lf 15906726059) (lf 15906726059)) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 15033860192) (lf 100617059360903) (lf 100617059360903)) (node (lf 129756131049612) (lf 14965997604) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007157) (lf 11140562982) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 864791196093382710) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999919527894007962) (lf 129757338239036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 1062950674377670712) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 8265123208911926280208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656265465914) (lf 9298086860234290741312) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315693605) (lf 1044950569250971730) (lf 7315693605) (lf 7315693605)) (lf 3227913)) (node (node (lf 88521223348365) (lf 105563585773596) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 122604674023432) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314358860) (lf 882782497342455820) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3506545) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 138550948364346) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 1062972118746890278) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 111062083518506) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973579) (lf 16107044931) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508531) (lf 1008911881727639616) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492374438441861148) (lf 122608700588100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 15838576700) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 12885426200) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 8265123239698251857992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 630578717038575624) (lf 6912794663) (lf 6912794663)) (lf 3424537)) (node (node (lf 1564833) (lf 1080962877085319196) (lf 1564833) (lf 1564833)) (node (lf 127556839325892) (lf 891817738975625228) (lf 127556839325892) (lf 127556839325892)) (node (lf 1957999) (lf 9932406804) (lf 1957999) (lf 1957999)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 8265069172313467502620) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 882810540257738772) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 11945787428) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 109960827576452) (lf 89620667195420) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745419407) (lf 131955086458956) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 1004411580500721714) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985321) (lf 129754318340146) (lf 17248985321) (lf 17248985321))) (node (node (lf 1224996691971784712) (lf 1008926174237950042) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 171528109367350) (lf 1008926175378800730) (lf 171528109367350) (lf 171528109367350)) (node (lf 843877) (lf 14966931530) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 13288308806) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210760) (lf 138550545711128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 13758963909) (lf 14965997631) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 74772965195784) (lf 15638241481) (lf 15638241481)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 119858445107246) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 12818284580) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 14093533220) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 918823944650850332) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 837768498414829614) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12691792317210438467608) (lf 14966784056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980599019) (lf 882806688208945208) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 112159850332176) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 9298239979323086733370) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 15570108511) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 15570108504) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 963882476215304216) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 1004410478170505224) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 882782497342259212) (lf 16846250155) (lf 16846250155)) (lf 3178809))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652258) (lf 105565330604086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339946054) (lf 129749620613156) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 204517015437412) (lf 115459861659686) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 13758472331) (lf 13423370312) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 1008906384169500726) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555817037) (lf 1004411581708681284) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419772) (lf 13153894460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1243008891927830532) (lf 98966515712024) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 532543) (lf 9298140903429819285568) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 14966030424) (lf 15906709733) (lf 15906709733)) (lf 3195149)) (node (node (lf 87971467575436) (lf 117658213859356) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166964745) (lf 1044909887320743944) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484331) (lf 1098955282677465100) (lf 16980484331) (lf 16980484331)) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 3228021) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816082649227) (lf 117660629778496) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 1004410480452206634) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 129753781469226) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 123157383241824) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 963880283500363848) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 1098986074036666436) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 134148203937852) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 14362001432) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 8043744298613848326220) (lf 17248559289) (lf 17248559289)) (node (lf 15638257831) (lf 8707493781512778776584) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 1564827) (lf 9297996768450533867548) (lf 1564827) (lf 1564827)) (node (lf 127556839309448) (lf 9396019212) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584210991) (lf 9932603412) (lf 7584210991) (lf 7584210991)) (lf 3260747)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 8265123215508996046876) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 9932890132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723048) (lf 945857082320945188) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 123159127523406) (lf 1433745) (lf 1433745)) (node (lf 103367511432038389123694614) (lf 1004418177570586674) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999134952) (lf 891813885987225656) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 9731940489) (lf 864770297587499024) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 1135030263480287328) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 1062972121162809418) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1044943972181147718) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 900825483422728216) (lf 3959660571) (lf 3959660571)) (node (lf 13758931077) (lf 666607518017028104) (lf 13758931077) (lf 13758931077)) (node (lf 7315742795) (lf 108860778528776) (lf 7315742795) (lf 7315742795)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 12215287862) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601103884) (lf 122608834625572) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662547) (lf 15838576676) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 1134996726765027356) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945179827) (lf 981883686490947630) (lf 133602945179827) (lf 133602945179827)) (node (lf 104575551798932480008470554) (lf 107764957872188) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 111063023042616) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 8855337980866691924032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 15839518828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 15838576732) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 1135024762163740696) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 12818907144) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 747674507984289804) (lf 68727060930667) (lf 68727060930667)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1004400584578973734) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007283) (lf 134151559610406) (lf 2007283) (lf 2007283))) (node (node (lf 112710479126669) (lf 13825761358) (lf 112710479126669) (lf 112710479126669)) (node (lf 101167217918100) (lf 1008908583192756282) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398229021) (lf 13154115652) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245805) (lf 13288128572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626117) (lf 918820090991050776) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581247) (lf 7896125307828606435400) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 134153237332056) (lf 15906676933) (lf 15906676933)) (lf 3326221)) (node (node (lf 221207) (lf 138548935098396) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 860268902083624972) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 111060070252556) (lf 139104396091597) (lf 139104396091597)) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1941675) (lf 138551351017536) (lf 1941675) (lf 1941675)) (node (lf 16309248211) (lf 12819185706) (lf 16309248211) (lf 16309248211)) (node (lf 2023667) (lf 828760194145517618) (lf 2023667) (lf 2023667))) (node (node (lf 9731956871) (lf 918836589504331834) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1135017069340753992) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 13289119814) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 111063828348996) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 16912449560) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 9298140910026889052236) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 9127100424) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 1826967) (lf 8855301932278463594524) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385855918146) (lf 105012756414476) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 111060607123476) (lf 16175194347) (lf 16175194347)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 8265042150715703230492) (lf 2214830105) (lf 2214830105)) (node (lf 120410416455883) (lf 1098983321835044876) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 134150351650836) (lf 16040911055) (lf 16040911055))) (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 123158724870216) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 1099000916034355242) (lf 16443285653) (lf 16443285653)) (node (lf 16577880247) (lf 1062947375842558002) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 918839888039215168) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 1135019268364009548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 70925010313305) (lf 122608834805830) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023663) (lf 129755526299716) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 109963242962968) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 9298140915524447191126) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 97865662087176) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 1008911880453062800) (lf 9298239962830412316700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710789) (lf 1044916484390510612) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 6174507044) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 548888) (lf 10403029131) (lf 10403029131)) (node (lf 1974417) (lf 138552827412566) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951382) (lf 1044940128856637490) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753864818872) (lf 101161244262456) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1812111379) (lf 9297861653864642740240) (lf 1812111379) (lf 1812111379)) (node (lf 67624059232299) (lf 8265042165009354391606) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 1564760) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 129755928952906) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361547) (lf 1135012667535654936) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 860285394489851912) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235)) (lf 3522863))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 13825900622) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129756131049668) (lf 115461539381284) (lf 129756131049668) (lf 129756131049668)) (node (lf 16846315699) (lf 7231952430489609371686) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461066) (lf 12215148598) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133603213631667) (lf 7527172397661583638574) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855771) (lf 122609640030268) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 129754720993336) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 1080962876280012816) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723570860061) (lf 9298077853035035983936) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 122609640079442) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 12080873500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 1004418174752014344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429734148749317144652) (lf 7231952416195958210572) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 112162668904506) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 1004418176765280294) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072821) (lf 1062942977796046890) (lf 2072821) (lf 2072821))) (node (node (lf 13758603405) (lf 15033172035) (lf 13758603405) (lf 13758603405)) (node (lf 134152768102548) (lf 927847088434823232) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718491165) (lf 107758515585092) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468946156) (lf 720956) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1237015) (lf 11677319192) (lf 1237015) (lf 1237015)) (node (lf 70922862567481) (lf 8043744296414825070664) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047274567) (lf 1062977068226936936) (lf 7047274567) (lf 7047274567)) (lf 3277077)) (node (node (lf 1319067) (lf 918833290499686428) (lf 1319067) (lf 1319067)) (node (lf 110514274869385) (lf 105012756185100) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 129751768203276) (lf 15906676941) (lf 15906676941)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3195219) (lf 548875) (lf 548875)) (node (lf 2214797329) (lf 8265060165114212745244) (lf 2214797329) (lf 2214797329)) (node (lf 120410282221707) (lf 1004393986301149204) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 909820588183601188) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 117661435084876) (lf 11745452199) (lf 11745452199)) (node (lf 134154513055892) (lf 882810542271004722) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896681) (lf 115460666966066) (lf 16577896681) (lf 16577896681))) (node (node (lf 9346855575561) (lf 918844286085726280) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 1008923976355545174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181712606) (lf 1099000917913403462) (lf 17181712606) (lf 17181712606)) (node (lf 1958079) (lf 1062957271447470148) (lf 1958079) (lf 1958079))) (node (node (lf 84626873552489231146975240) (lf 119858847760408) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926681079912863791333380) (lf 9298239996915272777818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145191) (lf 828737104132898824) (lf 16175145191) (lf 16175145191)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 109962840309806) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 105015306240036) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 13288128548) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (node (lf 63225878437907) (lf 131956428636256) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106505241) (lf 882810542673657912) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255332411) (lf 107764488110136) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570453523) (lf 102264245534736) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 8855301948771138011194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 778332) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 129756465823826) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 981894675969933336) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 122604673794056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819)) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 16107602032) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 14966030372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1675407238955417700) (lf 107763280150566) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9731940491) (lf 12885450816) (lf 9731940491) (lf 9731940491)) (node (lf 8929043885775664726162) (lf 918834391621926966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126021967331868826) (lf 134153237332028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 1098979471933505592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243008891927830546) (lf 9298140877041540218896) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11658900736126696767516) (lf 8265105220901695832128) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7852564549) (lf 1062964968028889170) (lf 7852564549) (lf 7852564549)) (lf 3293449)) (node (node (lf 720662262378037388) (lf 109961632350236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 105012488011784) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873101) (lf 891789696731414540) (lf 132507057873101) (lf 132507057873101)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 109964048269376) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 1099000915765919782) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007221) (lf 11409227818) (lf 2007221) (lf 2007221))) (node (node (lf 1140973575) (lf 16912769148) (lf 1140973575) (lf 1140973575)) (node (lf 31339772698647) (lf 1080969475765698624) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492372788972978204) (lf 1044942878508122180) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 16375513148) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 13422362648) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 9298140907827865796680) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 630578718649188360) (lf 16040927463) (lf 16040927463)) (lf 3490073)) (node (node (lf 1826977) (lf 1135006072613863452) (lf 1826977) (lf 1826977)) (node (lf 110514207752328) (lf 1004411577950584844) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211051) (lf 91269397528596) (lf 7584211051) (lf 7584211051)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (node (lf 6509830161) (lf 8043744272225569259548) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768011) (lf 1004410478975811604) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242088) (lf 101159096746020) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 1335363) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 138552156323916) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 12819251250) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985273) (lf 134152364916786) (lf 17248985273) (lf 17248985273))) (node (node (lf 1224996691971768328) (lf 1080987066810892384) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 171527639580696) (lf 1080983769416859738) (lf 171527639580696) (lf 171527639580696)) (node (lf 876645) (lf 122609103208522) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 127556637229126) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252200188107194376) (lf 864791188308672536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15369576645) (lf 860264503768612872) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 7305793433487435923464) (lf 16175145161) (lf 16175145161)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 123156980039726) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 107764957872164) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 720932) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 927831143905607708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 864790096179101742) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549287205854838808) (lf 105015709204536) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980599003) (lf 8560172056890246201400) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 113259361976336) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 7527172407557188288576) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 15571083368) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 15838576728) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 981896874993221656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 891817738707189768) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 9395535884) (lf 15772246187) (lf 15772246187)) (lf 3277113))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 109963377180726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322848423038629232654) (lf 129757338239012) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1675407238955417700) (lf 11140792358) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 86321394720901) (lf 13690830883) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025331) (lf 864793395116638266) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057755) (lf 1004413780731969604) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 107758045659196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339626131) (lf 837755296490422296) (lf 99516339626131) (lf 99516339626131)) (node (lf 516155) (lf 8855446067257749012544) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 127556167467096) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 86321998758028) (lf 119857237147676) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259986953) (lf 1062954524547579912) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 107761535320076) (lf 15906726093) (lf 15906726093)) (lf 3195205))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 119859653066816) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698602707) (lf 891817740988891178) (lf 14698602707) (lf 14698602707)) (node (lf 7986896951) (lf 828760191998033970) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723143) (lf 123158390014048) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 981894682009878600) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 1099000917779185732) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 129749620588604) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 14630469656) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 8265105227498765598796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 1826971) (lf 7600923335263932383260) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 14966423564) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 81369766526996) (lf 7449960495) (lf 7449960495)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 8855419025868775440412) (lf 15100813469) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 14966489108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706664) (lf 101160975794212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 2885804043) (lf 918823943845543952) (lf 2885804043) (lf 2885804043)) (node (lf 1974447) (lf 131955220676686) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 105015306551346) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760913526968) (lf 909828284765143096) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805715085) (lf 1008885487810838544) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897460) (lf 1135039059573309552) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 1099000918181838922) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 115462277578826) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 927847081589604376) (lf 6107144219) (lf 6107144219)) (node (lf 8412634141899923931268) (lf 105012487553032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 111059801817096) (lf 7315742763) (lf 7315742763)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069256880132) (lf 12483723322) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 122609103093796) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 16375513124) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143965709) (lf 11678277678) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 1008905284255219758) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 122608700391484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 115461069619256) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 837768496401563664) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 9298059838636526469184) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 16376127604) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 16375513180) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 1008926169741606936) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 9127583752) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 91268860657676) (lf 68727060930661) (lf 68727060930661)) (lf 3178813))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 131953610063926) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717199) (lf 1004410480183771174) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662517) (lf 97867943788586) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758505101) (lf 14362632278) (lf 13758505101) (lf 13758505101)) (node (lf 134152768102578) (lf 1080966177230815290) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605853) (lf 14966882372) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 13556596796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312389) (lf 963856087935844376) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 8043699260418551283784) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 134155384815704) (lf 16443547845) (lf 16443547845)) (lf 3375377)) (node (node (lf 221199) (lf 819754098697355292) (lf 221199) (lf 221199)) (node (lf 57730333745161) (lf 122604942032908) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980517101) (lf 115458116829196) (lf 16980517101) (lf 16980517101)) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906201741) (lf 112163608428616) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056095482002) (lf 11409285162) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023655) (lf 882803388063383602) (lf 2023655) (lf 2023655))) (node (node (lf 13892722831) (lf 927843788759089210) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 963882482523619404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 13288333382) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 115461874925636) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 864786790262095896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 9298167931624653324364) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 74772696563720) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 1564815) (lf 9298023790048298139676) (lf 1564815) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 122604942458892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 9932832788) (lf 16175194343) (lf 16175194343)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p30190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf061c183c087870e0c1e1441d870a107220fc385083d128e28084a2894b140425244d389fe134a267c4ff099d133627f84cc89a313fc2684f4f870a3d3a288c4fd0a21143e27e850ea0cf0e0c8334f978a023e5a0ecc23703b13e761b08f9c8b9b08cc2e65079808e41140b24193832641de41d876d90fe1db212bc57f04ad41d602083908f6721fc3d9507384d20ce2838c1a9039d41be32a906d872241ae3ee8878a0d31da443c506780de15fc1e446b3846e1ae435982d2a0cb0414080802c87230de41c8506389ea1c7c2844f4b83623d2a830d0550c55295e537896f0626295a82fc20b068641760ce81c6a0b706cc07d8202a0b3083442181c70eeb1f4c3ba50578d720cea286c4f50a1941562ff85fd0a79414e06d81d6a0a3018c827c047011541361bc804102a23d641c8504b870e0e0424750498a021a241db84a8a08f0e142db853c867b0d7c19e47a18f8a1e82822c01f0115410e0d8833ea083018c12c503f8afa15e4388503d84d20cea15ac231056940ee2cf822f1f610dde3938376a073020481bc8550e9f20d43a75035861a05e40484f75846615d412a47a39eea1e8a819c0f105190cfe1af833ea0630d7c35c833ea05f06a40ea502d8a8a1622130c22f0136098278ec6090c0a14f225bc495096d3c2e117809b04cd144e39785129df73c7478583d71df53c761ee83d11e3940ae1ee8545072140a637f86f50d49409e38a86d69e1f10b42148f0ea04b00f41c95023845e028c13343938a960e4a3eec8350fb91da641a87689eb31f7c3b5c7c50ed535d621884331ae9212629885330d891e6e2bf8f5884a31c14380825105311e4e1ae8731044a0dda3b0c7270dcd05c610b871b09ea17d41ad80f1064220dc41e888f10d61ddc3d1888d0ec221a4810828d0226045430d861d04ba15a402b809b0062167c2a082670f3e1e6c41a887d0e8221243c980110a4a092c0b8867703ca1bcc0cc86a9067d40862fa835b01e20a2a80fc71906d9407627a871b0a151bae07380db01a21bac033802ca03708bc319832305661eac1314fb38a923eca80cc7990f05405e35a87210e2140561c185030a020f22806c7312019404e349869b0e2140460c48150a01f028c13247a991021ea2806c4fd044a144a805c0ff024540268038f070a9e3d12803c5490a963c22802c53d0cb617aa801cf030a9e3cfa800c14108fd0be61ac82f88d4f1a9c3eb4fcd86aa3f327ffc037071d3ff61c1806902120f2272fc22f0462397a12bc23300de0a5c12b4ffb9e0210d46f04ff98156106a7fbc1ab034e106a7fac7c71fe7223c3d14ff183da07fc0914fef89ea142c0e28fed90721dc644387709fd71c6c27a85f308b618747f4cf7510011ad635a86b30a793f9e2d7860c9fcb08cc12b4fe3815610727acc2331eb13f6e7f18f071fb63bf27f1cfe30852109c6f34fe39e4e10d46ee4fe18b66107420c80270d7614f27efc35d06ed3f7635b86e69fb710bc2138dd688cf140c08484669fb302ac20f4fd79b3236a421a8d729fab3f5478384331bcd3f5621884371bad3f4e6f18f3d086a3c0a7e8c4f504323f342858fcf8f9e20fe420883e9f9b08641b84fcb86be1b042fe87109f9313fc1af86c30e213f1e027839e9f8b164434e4fc38cce1b920ecc64902820b3a0ebc1d703ce07627d8c5251f62172a11fc547047d3f062b6805d07593efe05885370a6a14c413c81ad00593ef611e8fbb80fe1d2e3c286a791061d2a351c6a70dee1a8a7dcc85b0f0d3ede36584370b953ed639a87d487170de41c54fb38d9a172a7d8c857110221127d7c6cb0cad08ee115823a9f5b08ac01d82409f5716742e34fa986f20e4a7d3c59f0b8d3e9636685c89f470e3c2e58fa18fb2216e43e885a9f3f1b3432b473f8e7e21dc32b4f9d8d1a05f418547ef8fde22043c14f9b8256054a7ccc55104813e5e346817d094d3e5610681e50a121ddc44788369f270dfc318812b08e93e460a98f8f8f121d9e43187668ef3079441288870ef13e363f788810ea53e2e34786950e213e26026839e9f0f06fc21b80ca812b1adc2674093812a004c0494f8589fa144a7bfc3851efd17362ba830300d609622e4c5cd0a2e17227c1cf4902c93e062ce842b0b953dfe2db80b508393df6360833a9ef714f4306863b0e213de628e85869e9304cc098820288cf182c233446b8a06182c23546eb83960734068820302623d22374c6e90dea1baa7a4c23301d200b40e581cd1e913dde036802c9ea708dc16c8f528f2f140c23347478e8e1e5a7bac88f10c91f8644087ee8e6b1cd43f0484d8fc2220442647fd90d61ff2707c59f0b3a383a3ccc8810f313dce3f187f090271cfc4094f718ace0eaa427c5890e731ce44274f6f8b12147c32747ad8e7e1eb27b6c031006e375a3f1c7390fc53dae3f9887d10211d0e3a1879e9ed31c5430e479191061e427b3c0350fef00c46db47438e861fda3c7c8810f1d1ed63c788810f691eae3d5887d0f35001e003800508e53d9608b8f63907a3d8643587609ebf05dc0bd802c9ebb05e40ba802c9eb703c408a4f5980de09621b7c35506dd0a46056829104f13d5e16a8135059d3d562188da49ea704d431f82ce9ea307a40f881d49e9f069c0d5841e9e9b07ac0f981d4847b08ac11e4f4b8dfa1bd4137833e9e9301ac101438d86f20e327a3c21906d9) (ReplayFast.packedGroup 6 0x425408945f9868e17e2888c0f10225443e15582f8a21b0934186910b8e0e0a62884c4e50e2e142a86ac34921a9441e3568330a20b1c648805103872a111a880c36f0db243fe43187c8a1fb0e541fa449b9036126a87dc07902291d5606485890e721d5287cc21920dd426e84d861aa1ef085c03c84b121eb143483b819481c7038c0af81d0a10f1c6c8439080a1e70fdc22c50f183be4362877c78d0fbd43b603c84b1022e43ae7b1850ca1d31ac41fc84c0a1cf0db43b78194a1cb3d7418650e381f2116a86ac20b21a943862ed853c9fc30364067802c8cf30e8c33d8173093517e6356819d06ae139438b820d09ea20dc41c87b90ee2218c198832f038e072436c86d71fc2026c2cf8633025202fc2e388570f321ea43c08265056a19e42fc8844a1bf0fdc852c5f321494376079845b07ae187286dc04b01d143661b790ab0225435e84f861a8f8b170438a84e7033e1aac1fc86d90f8a1302445c6d90eeb1dd444550d589ca41ba869c395091143461ca844aa19f018c7f250cda10e142a865c5751fc9432638c836ea18f06ac26850c58afe0f1a861c1f3024543061118510a17f067c26f86ab098142f610f85108f8b1f1444450bb880e134285cc54d20fa42de7dc85ca9fdb08347f650b5881602da859c40708cd187e0da86c309a1186630f86ed0c3142c610590af8e3a0dba856c39508a142ae3b187cea1531c7c1b7445587ee0e8422a4feda1023fb40e450a7907e1e92837c71f20dd42960798458a1473d8408a50a190d2187284fc7d110dd42761118f84a137425c286476f8ede1f3a84cc50b212f20fc436509590021d7a849c2a3012542462ba9040a11f0454846d02b0c39422e40987daa11310a471450878db2218c41c5085a102420e7b18114a0e703740e8505ba0b60db2837c36f20b71f3c41f850aa07b017c0308202a06b1d043bf4f659eca4202423c1e5108d40ce089861b20571d944375025803a022a80fc54f20dd4046300862aa01f0ec4254500581e604527ffc17d0d1a3e5c23c830f02820b423dec7bd10853fbe0a0864905a13f8636b85490db105c61af81708dd7012c3754fd58ab640127cac4f51f293e8e1bc8fa29edf150c7b74fd386c240d27e8c20d1fdd3ef601a8fbc9f8b00cc8084f8780723e1a7d7c5491f5d3f0e2a88f9e9f6f15247db4f9986aa3f427b8cfd51fa53d6e1af90729e8f13fc82d4f0f885e3c3a449c4352049224601b902a911f0d6c819488d86c640f2443c355203d0e4e1bc8392910b0de47ff48838b4a403a440c37b1ee121fe01f8f9890fb154411e423f845608fa43bc3851fc121ae33f8fc490831c847e142b184620ac211cc22b04710dc61aa837085170d6c1454263845e098a133c22f04cd09961178264880b0df42024835842a3d6a285c4f50a150e9e1bd83a6875b0dec1d642fb86b20bea125c22d0495091e1168246849308b4124428d86b60a32200c37d08010ade11882b6856708c4159482986aa3d1a1b6c35506d90dae1aa836a86d30d541b4438f86f20e3a3e9c041071911ce1bf847287530dec1d443ab86f60eaa1d7c37b075d11be1bf846e88e30dfc23844bd89ee12f2260c4f70981116627d84588ef71f4c3bd47d18fa61f423dec7d30f791e9e3e987a68ecb1f4c3b241e5908207923b9c8410ee51ffe42087fe9013210440447c5908220a23b1c8410ec51dbe420876e80231f14008478d8f8a1e323aec7c50eb91d463e287508e8320d43a04831906a20c23adc8350eb5205641a881490d321ac434480790d6201a40dc87f10351fb643f87ec90c7221c4424825910e20923fdc8870ff51eee44387ba908b223c4224745911e1d12411c88f1045206644788189003223c40047b9911e1ee23d8c88f0f61212e4318876905f218c417482190c620823e1c8630f851ede43187b6905b21f441647f390fa1fca3e0c87d0f811d5e43e8756903f220c40f478191021e02399c8810e652036440880c8de7224c379484791221bca422c88d0de5149642385248f032114292477f909614920f2c77f03c91df63be81e48ef71e040f247778ef607923a2c77703c900463a280108e831d04008473d8e7a004239dc73b00211cde39b80108e671ccc008424184561524120432f86ae0cba198c357066112fe27b84be893b13e424e449b89f2126a22bc4fb08ad115627d845488b713ec22d43ff86fa0ffa201c37d08050ff61be83fc88eb0dfc23a450989ea1422831c21920c5415e1af9056812b13fc04a451389fa144a1bbc35d06ed41061199040a08f08d48235081842e407283fc71f1f99408e2d2902284a304141284ff7870a3fda7fcc3851ff1400632490009fb30e147ec507d8a9a3eb283dc21f1f093f8e1c28fe29f830dec7e04fc787023f1a7c4c3811f113df61af8f7c85330d8c14c439f87020e7a265c4ff099510861c2842088370e1420d4419870a10627abc2371ead1196281846488c7140c23144698a0611a2184c36106110c361b0830c861f0d84187434186be0d0219dc35f06750ce61af833884b308cc12c42558466095212dc23304b50a4611a8290859708dc16542cf846e0b3a23fc38708fd094e1198252878f0e0c1e344a98a0212a2253c501094d0c1e1b0830686170d8418542d3846e0b4a166c23705990b4611b82d084f308d413c43c987060f221e2c3830789)) (q (ReplayFast.packedGroup 6 0xf3c84a839097770d7c1b083631952094a308c04317750ab61af836106c60ab46998611192632a600f82d30a660952649c36106c6094a308d22706c20d8c6478c93185e32a4129804300c62e9c308823c84b70d7c1b08363059a0b2c299801f04b534361af836119ea47bc6474c0386be0d8464991ef1a190abe1e783dd16410ab691382af19de34246288d67237e2f4c1e882ad180610d444287df0f1a41f2156d2271a120f4402c804306c20d8c8e38d1b04aa0d7c1b185310ac60ab464280a904f1471e9138d0907a2016402192271a120d841b182552482471c3f452418a62158c7f184530755220604d80c4855f49041578881242346fc5d84881910246fc5eb4881a486010c91391bf11022edc39a83cf0faa0e3c2188bce97770f3c9084881a44e0d841b1825304aa46fc029801d0a622edc5dd841d079e114c4405243884e010c913823d0f161f741c783cf164346fc5db42afa48246fc5cf42ad8b3e0de4118835f06c2109c051838f0faa1e0439982af055a2c82920d2272482334c61d83dd00864842920d23f186e159c1eb924110aa1622920c03707ae1f741c84611806e0f5c3c587dd110a10d42138610a47f159c1eb8035245d425601a90ee8c23159c1eb80590f061e2c3c287350e9e1ce4440808100fe161c10780f30c22425291ec35f06c648ee2db80b504f141a6631906906c60d8429382548a4b14942c45239a44a318a91bc5a5080148d601a8033181548b6298841ca45334b40df8c1aa0d3318c914839f237e48b27e2d0691f8948ce40987e6a463151c917d119047d48b6913836106c63dd41f9522b8dfa0d84385835d063e19bc34e522986c20d8c0098252a44f0d841b1857f00de096a912c36106c63dd2911c5970d3948862a6823d1f723e028bdc09d22f6032290fc01d01d148768778fa8a43706340405219806a154c1ed9210a42f027490ac78b0eb60322909c54700860f64908d1370479483e2b383a6a41b01941e3520b814616942015209813a0322903c35f06c248160a0864905a5480e2d585eaa4030fac8ffc049073d1cfe39f8788a3fb216c2e251fb847247e68f380c4a3ef11141cf51f58006001413387ab056d47ce432861ca3e30c8c4fa51ef8c7e0b32570c34315c147b604d80c8a3d70c8c8f4c59f1e15479e3ab8786a3cb0f6c1c849e193c627841a289eea3c70f5c2b380590759478601f81511f1e08f28efc4870d41477637e870b0d49476e1e785672059460e0219182a3b315cc1e351d78c6e04bc23951d59322263c26b8994a3a7212c32a51d18caa473e4258788a39b154431991cb8caa472643d91c78f1a08f28e2c969062629028e1c36106ba0c7a8e0c6fd0e161a728dfc36106c646f60318252a37717d430d51b995c60d1456c47b18f621f1a8dbc71d21b3085486c51b593ca2bf41a38ad8a367010c1c590efa1de08f2321c6470c8546c635686d8a35f00fc11c51ad8abe3e2288ec0f9223946ae2cb83f4a35303748d3c21b03a946961ec902ca34700d42a891a181021d2e3a5823ca33f015c01b80810d4e0e327bbc20302763dda8cec1b50d86133a8cdc7210cce1a828ccc72b0d41065e1098079032d465e07d80fd005946568558370a32706748c8c6ad065d463e2f486e6a31b1c5c26b850a87770eec2c883eca3171c7c8c45139842e44e28c4c2170a19461e33d817305f5461627281c89117139c44551838aa60e42445c34711150aee7ae802d05760c2a87ac21321e9460626b8964827704fc09d82029443138427184d5144145fe23b84a292bb45fc27084e512b945fe4dd84e312c945f60b081cea2f7137c201517986be06a4101517783520cfa0d2c0e3034a00b28bac60b021211a2835d06b0c9d42d608190b4a2c705cc8b1433186621eee3dd87c89feb3fd414550a9843242a289ac2090e2a02fc89a512b908a44aa8b9cf630225209e134833e8ffb1ff4413477d8efa044a0c0c21709ea04543af8f610e8a20f40c0850ca2e311dc253516f80ae092a884c20d221145b635586d8a2d7011c0464807900e20f28b4c0e7205d06960d2815903a1459e09a82caa2cb05f425450cd8e2e43328b0d16108ee1bfc2674385870e0e1426651638cf60be28b0c477099a129c2078f5e900b007c0b2449b893620123bac7750391222e0ce86ad1116072281ac0570ad240d28afc3570f721d14197816705560c2a292c7390a4945763b4879ea2b711dc7cb5159818a1d743ef515784ce015c8aac7410f3d454e0eb8f4d03aa048c0238087226145463608271067d453e023903d00594536023914ba07a022a85dc6b721751cbe397850ea293101c288850f03ce1bd42685147876a11928a2cf750f360fca8a1c725213945062148edea12b425422c4095890a025289fc8251071144e10f8512a27b0dbc0e4913b8ee61f3a89cc0f3022544de8778390a26b170481951338e4a41ea3d6c16b02d20ad43d6873ca20f06748835131834a069c0165107868e441a897c1ab03a944b6101830505311df67b0877c90072094401512b90ca186a894c1a502b2074a0cbc50d20ee065a893c6f70dfe1b9a892c2790505448e38c834521b144862ef8fdca23f0fe488ec5fb08b1190e3218710a23717ec14551198b121ce43c251178f9e20fc28651158d820cfa889c783047940ce07885f5206543261a490c8a12b) (ReplayFast.packedGroup 6 0xf741e78b9917de422e03283c297c31514280850323b62fbc8338be10ad216241e583dd078601945cc4bf1884a10cc5f846db8e2e1b6a834c4e7017e082438a834921e244f27c8c6c3036a0cfa4ccc349068e266277dc7190d5644026b1c06f218925864b0918112c5357639486a49aaf079c86146558a8619526a9c22b1aad348602e824899a702742168cd29a1b148423a4cf58ae60f12678c1530ecf1d9c3ac4815902a1eba672c7290d3a3386383862a997b06f4657cf91047932ae2d5841c994716dc20f4c8f813a10bc0624401813a167420043ab8ace0f5c02c83aa99170bf412c4c898d721b8a3c8c56922dd1cde3c88736880310bc2004c7385fa0b3a617c76b02a119c637f86f70ce21b8a3e0c23d06a21f043c34c29807600d46b84c1184de06c419c4be9825e0adc617823c97cb08f412587910f09277e6208b2117d230a46618be50aa6010c12d823d0f161f741c8866f13be0bac65886991a4e0f646994be58aa6010c6088c8b047a1e2c3b487dd07222f940e08ca297cb31cc5f28c8893bf07b40fa89de9853154c02182e5185232ac11e87891096323a4efc1d313bd323e6478c8b195e0d1c32c4caf991607b40fa835d195e074c4f14caf868a1962647c35f147d30a62a98043191e30a46678129047a1e2c3b481530382358a64fc71f0a15323e31985530086472a639c1550316327a60ac5531df52fa66208b2117d2323c12d8c1518e60bac657836106ba0c7c33782e498e704a401f828119e209ec2a68cbd18e608f419187830f520ac2653c23d056a30be3d48782984b43243a287c69837082c89e4c07825e18dc23a4bf9831202025f2c699193e0f646534b31801a0ada4facb31166613644fa4acb909621724efc35f06c20d745658acd0686277a5eec0f1042a448a5e1c7470fbd2c865908c40972f1e3c1244b2185562c842a985511a1a33d416b82d9195e305401f8c2f235e1e2c3b4815103163392590d20706be0d845908ce100862f0c60d8bf917ba04ac6128c070c7e354c1698be5002e007c11e878b0ed21f740a88391030e0f2c0468b96984b33845908bc318362f749038bf904b608b46ab4c1b98363484617902d0846010c1af8361047a1e0c3c5880d0ed21f740a88153072206e467c82d3184a18b431f8473095e3572690d20704b608b443f8789109619543188d20a05b010c90e4f9f8fbe1e3477dc043047933e600b802501d133ae1e5809297fb0e445e4d08b08e52f0e5908c1b04b63bec0868ce1008608f43c587890e9e212c6758bfd178630bc12d8043021a08f43c5874f19d61da45e48150985f04946174bc9823a062c5e44bc3a40e047467c8bc297fb010c11e878b0ed2481c5fc812b02a2062c5fe4efb96423bea7cdc4f908e53bee65892071aa6123a6abcd4b10fd354e1af83610c7e0b5c1664ce19642338460a4d4b8c624742675c057030e01ea670ccbd007e481c670823d0f161da47cd81c119d534263188f9e96430d847a98b210c5a34245f4823b0f12212c65e8cf505023f0c6784d1b854e1662684c04323920d847a98b210c5a195469f4cf98c621952677c59f1f6d334e25d8402998348a48f64c598f1a08ea601c23b055f3ee42e3425b84b60abc60184450e1e1bf491c862b06c60d746544c0398063162649cf810b3a45ea631c36306ba0aa2601c25b18c646fc7f8836306ba178415442af9982318c15792111926318c9138cd30ace31042a38c02855f33046208c930a8e08f46208c930a8e096c2118c63244e1e2c3ee82af071d330663191bf188200d45de4ca981be0aa2649d2391a65321619191f498ef159c2c34c5998c648e48df870f0dfa0d8c1ae8ff10c560aa2628d1eb0f3f1e7c3ad91ec98970d8c1ae8ff105512e6e01f92351735311e0c691a298771b44910425b98c6489412d4c378a7209e2617c12b184b0d7c1b0920705a618fc6a94c0b8e6a1f541c84bbb8ea2020212dd06904b6184630885470a8a30da308ccef0aa6314212dd06918c6096c30891bf244e34246778bd307a20164021836106c6094c12a8bbb003a14c42b18ca706be0d8c13c8c85047a332c3c183230f321cd481183ab1a36114c20e461198c641a4308825a976314c42f5461198c6489c1b08363237e09542b1861118c646fc834922719a62ec41eb8c0a8c23010c11e86110f0a2edc39c83dd2059302e631922720d2334c2b38beda23208ea590c35f06c20eb609a82d284b7096c61b9227187631441e791bf173e2eec01b8c2f0cde0e4462c87db0c66474a12dc25b186e47049138c3b18a20f3c8df83ad173e302c62583f10312261a56cd1c51479096e12d91c0855b0164040425ba44e311c156803f244e0de412d8d0915b208f43c587dd11212b669138b2084b7096c1e783d12129096e326825b15b2184484a4ad98252324c82681891aad0ab6156922719523bec0398ad907a2324c61281fb0e1612a41f88d5715ea12542428d4a95b301cc326825b0086489c68483dd047a1e2c3ee838f17da31dc9138cc106be0c8c1f88ad897db09fc91e8bed085233e277dd227212a3bec5905095a37e2f4a77dc6111953489c623ccd319de48fc9084c0387ae48ba1d6cc4b244e30ec8df8b9f00b200dc62883cf0ace300c3ea84850e6a311c24a83ac9807489c1c883db1df5096e12d9227180618446534c938086))) (q (q (ReplayFast.packedGroup 6 0x2d9c26c8b6891570e54501449980221204692407d802212045dc8d2b00fa1264692477989ae26ea24cc4871a623c3c27e850103de07dc27f84951a2a12ec5c28b7509c6074c50b407d9e1e34c403e84979a4a12ec68a407d87a6140427f8d25092a0e545b3401197720dec3d784ff0a06160c6b28cdf0a8a01f40088c1f1732121424b849917fe31346ad8d47194208ac02186370ef21e043ea838f0846109c7fc8d168ef3166c2ce8f651a2d126624b858300fa307c242801119be15145dc8d6509322f8c5fd8bdf0c6e04bc24a804317f9126603e8cdf0932307a279c4950c6e04bc5e444bd892a475a24cc54517723594632837b0932301c8ed88550fba12f40218390897b22445d14499977231941d08583197a0fc224bc07d183e31947a982fd24710fee3849234829b0b5c16740f58c7a11fa03ecc6500fa2ee41d0850109fe160c07a863d08fe005c031911881eb34ac5dc80f5092a349207acbb91aca14042c18c8b0cde2bd203eccdf177235942a2804107221f7c3c6876b028a01f407a848b029a08f4626414d89fe18f4280847f024a06240a981c1175d03d603e8d5503122f4203ecbb90742160c1f88cdf1aca151402083910fbe1d443b587d518ca1bec27e85010e1213fc28189ad135e26ac4d888ab1a1a400403e8125025604a464e863f0d4a19bc639407d874a0dec279814d01ea1ccc106819f07f6125c5ca8bcd1a8e01f424c80bb0ef9125e2798497092a2e4c3bc84bca00313fc280863d08fe04948264d0d828a140427f84d90916053431e812508fd32be01f8cae997b01140318ca7823a022a649c4bb1a1a334a645c3a107d9320e000839098e308ac43f901911053186280850319051cf628085030e79313e01a823e97732ee46804c0f807e32f25dcc5010a06419c63247af8ace15a462787090b061bec34e85670ad2145428f85630a0213fc3d7922f070e400424284810c7a303c638847f00820f64092801f0722413480a87d5031231845dc8c950f52430a3d7d2390ace15a428a851f0ac649043d78c9323a604ac01f8189174a47d4630904105d20bf46538c948f5f49043d78c930ad2159c5d283df0a2a00d411e878b0ed21d3c040800b24891ebe91c85670ad2147c2b191f518c241040318c8b05d23254649812f056a1ebc3b49245a3a6490e01f8150a187430c820524198e2484c64952398e12160c91ac6fb0d4948be280850318ce419c6815227808a02425d2c5010a062ee48338ba4a0db195c021906c992714042818c92a43b1404281908aa3ef015c8d051d3890e307a5cccc1f00220a045cc506385fa0b327cfc55d009a47da7b2c4ff0a0602ac2104f0f89fe140c2208ff89acb0f4c1e78ce89ac31cd47e04d51842e3d9268ecd6b1a3a35925c7cb8f144d2e665cc848717d500460088c449a3b1b446684ced804a05923d0c0571f79004600887a119d92e3e5c784d9172133b68e38ca581720a0a3d0c011212a108c01d8d370a8e1e843ef8ca519d91e8669b878d0f4133b627f80110a0616ac2108097212a10fc01d8d370a8e33b468e8d498eb61e2c11e4d1d884600ec06481c3197d346609a81649a0f48747d44cc78ad2015c1244ca5871e0f646954c938ad2159c641cc2b20ce30f2640c2190e3e0dc47e79062981f140428185690ace303c8338c1898e3140428185690ace1cf662f906719a90dfe1be837f025e1cf2627c5010a0631a48338d04980f011c449c06301211fe628084ff21e11fd609a82d0802344040088c1e8f43151c7d6437f8976301a008cd37090e12144498c4f013608bc3d08d551a923464676837f0b4a151401e84291f521f543ef8799101a31c463d8ca5025e18dc23980110f0212540298563202a341a3d0cd37090e12144498c4f1a2a16946408ce30976334c3fc87f50f42204c6038c9118e231ea640c5a5085a151401e8fa90faa1e643f08cd318e231ec64e8cc70646408a63dc63f026a0b641684c7186423c2a627c70303ee31d463d8c811906151401e84bb23a61f544068c0718e218fc09a82d9067e0b42449c485090e02e427e850109fe09f42278d1d112633a46718cd719da12ec7879226912734dc6498c4f06f23e7c4494c9386f2224c3ec885b0fbe1d743ea87e1086a00f469b854119263e7c61f4d1d8172113c27e850109fe34746b08d5b1aa233cc21484bb244f2dd45bd84ad136d48960e180c89f3f151c7cf521d8fbe1d74064473d90261cf239dc73b0fe61002284c16f042612b438b81930a1148462ce842b09760ff28fac5010a0647d2903cb0313ce136458051f580ca0f9c1e151d58fb60e328e9c4291f51474629c847e985f30bc3ef51c789fe140c87fc0b50b6e108207bc63f05a103d607a80f70e651b5687f86d4a38b13f427f91d4a37f140427f90c4a35f140427f850307820f0c298801d0841468e2198fa8937f19cc372496192c2468c4df84e51381468e26c84df138546060b081d2a23703e488d517b841a45be602850a9feb12d440f87d69f9b1c7c7e680f90bf63fd289ec71d0be60854891cc0106e1428638d9081180b425c30e4c01a1421f325f8d0ff0dad2f863a58084973330145cc854517c221543ee838b084642545f88c00a2330fb404851018df61c2434e50f1826e11fa862c3872001430e17482b4a12b13fc28185ab08312e6628085030796) (ReplayFast.packedGroup 6 0x4c7610c871f0a1a3f3c85446178e3a185a98dc6690d3d4c6633486a0a62f1c7430b9315a13e42ba989c1e903f2048a599c38307020fba512d2df0422082c4b149f1944a0d141a489f0944b2ccc1a18a24a623037c225510784d245da3ded1090f7a441a938c57724e14bbe270850a8e1b1c3c38685b104f24bbc0568202a61f0174125518f8e021be48c7530d82c2075a74fce9b1d52109c74f530b808a03a2984c5a70bd527e626b89f8a60f086428653058bca14f2369c8630da54bce979802ca5830ae4960833ca4c7498c7c243af80ba0eba981c71720994c061df8070a5ff3fbc7cb52fd826e122297dc019004e03a290fc013243d4b4e6d192d31d814be615e864aa5ef120c32552f582ae073a979c70f0e1a04e493752f184de02da977c0b125b12cb64fd8b2d068e2d62976c7010df226fa975c57707914ba631f82cea5cf03fc23240fd81fa01c2972c0591f793eee01a8fbb04714b8e23d84a6a5c3368c78983d71e694b7e10c820d0426256257bcafd15f2135c57b52dda18a123296dc9e913d6135c4f752d98b6209e296bcda31e020f4478952d59b463c041ee8f34a5a7061c6ff52cd8aee0f026fec0fd02f201c2597c527259927f65ad89fd068e2cba5aacdfd1c0a109c6fc49ff93fe13645aa5295a5364a52968c9a3040e27ea95fc63f257d4b3e2a68be0a59b14a430652cb89ce137c5bd52c98b5e1072963c0a7014a080a962c013002a042a961c06907894b060f8830aa57f4a6424752bd82fa4a6418752bba5320b92580c4e109ae2c027cac4d9033e3e5295cc06102fd4ade23e81b6a4730b0491c52b58df21c1c91150e38746438c28652b38ade1662871c80721c54ac629985390c194abe185830902f23f92956c479094d17762ee86e0a5570e5424952a98762128a953c04b02c94a96119823706114a8e01a8fbb189d2f263038bc8a0ef0b0419e4191a0ee0642950c0b90389198e380870708f2198c325529f88f24a7625384a302f60f1294dc3870706128a94cc237070e192429e46b18d62068c25f52978a9a08f294acf5f09514a4e23c84a2a23f11e47cb50e98216080a401cf351e020f3c789445ba1d2200c88f417381f205cc1d1867b08b54a4638b90f4a51f3b1475c83cf1d5d4a3615c8f9ca51739cc1ee8e68a51305f418752878df21c1c34e5059a0b2142a942c213041e24e224dc06508c9116e24d845a97fb086c5fe5273842649ca941c16d21e94a0600983c4a0b71c7c82d527f8e36143293ecd7d1c520f7471d527b8ace48c293cc0431f5149de7a4817ea4eb1c3c3868707061e0ccc10152738e3618542864be1806a2f82938c3b10c1949be09e8202875f15b41d7526d806a313c1eb80591f7549ae0be830c972f2e5c3c15269803e0232933cda91e820f5c78c5265896246228fed1fd0f0d34862b68d20a4c707a425452619d5e36341e88eb8a4bf0f5478b4825904a1f2292ec03b1a9222028b6c03b1a92031a3bac19f0eea45b23f7c7ef0805496e000838ea4b301ac12c525792f629ec1898a5ea1cf084487352559fde0c3a929ce371c520f6c6be525180de3f92927c4770911493600a801d012120a610884b11051492e0318061061d49267d08392a48f0f347175235885e116240cc01524691fae40c87ea8327064c2865245826a0b3a920c799110520a638f91171051032e09d847e818f032c00180c68d4f00dc3534cf587d2019467a46a780fe1a9c442523983520cf230ac83d10d2185291ac01d011948be10d81cea44b01941e252018c6604a415b46eb84661baa3a5c0350e950dfe118837e980715346014be98c6e2fa2876c20f21d93e8e2a58fa2a3eb026c91241978962065a8c2c20d23093b4e2b78ed2975f085c5d751a5807e08f224cc5450931468e2b491a4a32700f48d1511f81f2447a874c1a321d1444610a9110a0df085c837490d8aa62432614c043185143261a391929123082c864437986f22242441c22f110521fe115887e90531c7c414490d80860e3a482c5670ad2394245ec90d23ea24141a188bca3eb0d141a488b0921b23ec4868347116547962a9902ca3b7026c2cf8264a3a7153c8f251538436454a205c40b020611928b2c68d22c944662b785710e2143762ac9200a18715647c4508789ca421a83ac2691f214136285880708b540660d584cea00307c40f481d09f3316bc2104ed38b4e155429e4d9780d2080a22bc0f308ad343610d80fd0405322e6cb8c8b1a1a0f5c7824c8b991636626cbced31916365a769cd0d1df1355618c82549a3f0f3c7174d17825232ba686c3dd07a23c5a645cda7079e36723a5c74b00f5321e32182d097fb140c07f820297f720b44084be397c610c42138ee297c73b642158ed297a317cc07987cf0f9a1d8c404886921ba04525e4c6030a792ebe078917321012e5638f8f98972703cc2f9845a970b1be438086e096eb1c8434e4b69843a3f7a505c66f0d4526ee2f990a0935f08340e349ad9a3e471c64349ab8c660ad2455c4fd09fe2db450284e516dd12661e7907480230044695407d897610b450640119a622ee41e9807d002213f428081ef03ee13fc24c84951156121c0e889ab135a2ddc26e8b84935b140427f84e309b22dd24d5c4fd0a0213fc5058a1709aa2862455c4950a0207bc0fb89ab1156121c0e849ab892a13f428084ff072a)) (q (ReplayFast.packedGroup 6 0x3c1421a8f40a86b16ac20f5277a4ee080aa19c4291a2150c611a8282a85f11249cf8450a3cf10d471e40c1807608f48f380c08a773cdc790842f1bc114be29d852f0bd54e6e11a939aa85b45948b09250a4df0d840ba926f28571a0c1855429a262073a39bc7370491509e01c81bd019150962a682af20f9508e2b48586a8430d7c1b082d50595247e1088215123d05ce2fd8172a83f167c2e5541d8a02140c1f283c0a8371fe42445159a2b222128f1c49523c550662a891c925a111d63188474a82f157490154158882504e02680e8a367154c1ed91b2a47f151c91f4b97972e08f2a08c4c70915503e10e81d2a81b46247e79326a8171a0425154098cd6197429e540786c6182438854058436036c0ea43c18ae60f02a01c51103ce120426786f50a1d06be0d981aea7af01149eb54018ab617aa9ffc31b16d14ff60da86c306794fee2b9920ca7f31a048074c8f88ee1232344c6f90dee323a0d7c1af0059105e23b929322fe129437f868903e23d7c29e841709a54fde30092b2a277011c048436da2760db29fac7250a1d1aee35d86bf0a794fce23b8b7aa7e3153c8c953ef81fe11a29f6c5710d0a14f29f5c28f22c14fa614e91608fcb13ec27b87e4a7cf16a42d584caa7cb00ec43e40a389f613dc05185a508091cce9e7873309d14f8e394862aa7c31ca49d453df80ca0f9c04853dd80920f9c9c447e58fca1cd43f987d507fe000c1c753db8c6213dc27c846e97f713dc27c863109d22fec23744e989ee13d427453d9902e1e3443f53d7815600b2274c6cb09d1207625a8059103a1cd41d453d589f213d40c484b5278e4f4e406881ca7a320843f353cf89f613dc2ce83fca41f13ec27c920ea79b208425a4f6b9ed64f1a9e5c1bf278e2fec27553c9837e13aa9e3c4f709f204ac23853c587fe1cce3f0882a834301641d440a18f32028413381a10e650ad631b82b48807167420153c38d9a15242e2537781f24dda82dc21920b54f061b086830e2143862e890e0994702d465153bb80de4eea9dfc5930b1e14f203ec1bf00f94ef6495807912d14eee2bf83c4a7731a2425451cb8c860b32322c5512395190632286410e2118ee2ba82588c7318ec31c8710a76f1b042db833ea76b165c31553b382b2057c8324cb982ae05748324cb7997232dc10153b18e3e086488b53af8cfe19f429e53058baa4c129d6c72d063a2da29d5c5f30c35465610a9194a11f0854079871d0be6423a9d4c6810d39323e1d8900f03f211a2200cc8f1f1a10028cad19502294e9e2c893a6a3131c6c8c453a78b2a1ad29d2c7210dc14e8e1d89174810b196c5ba40838d0212a2000c0850002020a9d0c72b0a1d4e7e2d58420a73b15ec388539b84660a629ccc2152699442e885830e81eb124c07a848aa72f01a41e15395842a0dba9c9c2150e3a2f441b747a38bea186c3d1828ca6ef17ec88e937705193e3e8ca8112829700fc11e8f8f02954e462f9934c82ab17cc0aa538f811e017c0328468a71b0f049c5c3c700d21e5a9c4c065011d4e1e2f486e8a5eb07ac0f980db245e4bd40ae919697cb0c4c5f253858b6610629c1c6f50dfe1a829c0c6670dd14bfe97f8f9ca4ab05f48b28f9722c249529bfc6690dd14df61b282a8a6f7199c5ba53798b26163c35a511ba23644749bbc8090f49435e0088d3682ab1c7486b836a829f0554002814ea6eb15cc1f48598a6df16a4809517b8e3645ea4e5c34513952e461c1936e965729944e7834314dd27de4fb8b2b068e2d32596c9cd14fa0d1c5314a27868a289a4f8c9f116592d6e38d871716b52e2e5c58b9109be288a9b9cab109be27629b8cb7116760d245034d098a923422821c26f208539062a98e40a55b1a1495652938d0a4a4a8e9c03723a548e635e9238a4d71adc86352518d1a49aa8b0c57f24a13dde1c18f76870b0e148b0512d86c644b23d6c16d0f594cbe997927ea67b188499e536f8aee14f29b6cec71b9610d475745c38b863e841c54191842606429b5c017003e02429b4c56f0ab216629b3c9d114ce0d0c53852bda57a3e5a78bcf171df20f4c7825365803200840484f17879a0f6478b53639c6e378473793291e6918362b7860ca6c30ec48b2476f832a1dbc1b4535f80c64d1a9aec1f1099d20b6274882d0fb14d6e2128ddc9ac335843ea40c3837e054c00680c2a6b301040218deca6af15e412a4b2382de2c8a30bc617264d4d562568b50a1331c6c84c861aa6974d2c99346158e3618542855353807a407a9a8ca6f172a2a1a9a7c97114e20c4c52c509f94e22e545494617a13e185a9a6d0af2697427c9915237814648da89bcc150aa6010c89b4a8f951e12b44b8534990961f6c4864e418a9615147204f118a8e15342a98f10a68f15e47f253459c7a109c71953438ad248c29a0c037203d4cfe3198656a67b15bc99dc5550b311d2e02b874aa65b0d0c996516f8e3645ba99cc6031fb24b9a945d28b1b094cde6c98eeb07ba3b5299ac057266715347de4fe788ba3f9a979c23725e54cc6020901ea5a318c432851fb813647ea728c05900ae3942512ca2525a14cbe38d8c0498031c7460090b0a65b067460d52d1a5be4b42995c7070aee4a7496648ad842222b2994c54724b94c9e38e8370a64b154c8d953238e3a186a84bd0970c31445e88b907ea6430584173509b8e36426a98fc1f1016d) (ReplayFast.packedGroup 6 0xa0a60dc8910f92218c38c819d046a51ac6528c1aa31f11dca2e512f91de08dc11a83390352243c89788cd069222ba897c90f046e08d419c81a906761aa4a5188cd11c222bc10584df288e3294882490f8546243a47cc8dd11f142360738fed843a44ba487c2a5201a23d41958235113623ac47782170bea243c4648fed115e08748438baf194a4262843c4d709c2238446c81ab28a13fb63568235068e13940ce90871fda32962dd8ca4921f225c1958237045208d40118171221222ba47ac8f511bb08dc18e94da917f0c4411b866905bd202e33386a28ecb1c6c2f9908d22710cae45f832b053a226a17bc359046e08cc11a8e811cca0bdc726432b865622fc14d88cc86570cac10b88bf299a1c7ca6a876521f242a448788dc8ecb22fc9c880f3273622fc19594d506860d142f988ef115e49ac22c880b10021d9441b8865231e44e484094cb086e23628c7c233046a463c0739480a4d70fdc93588e107f2236407385e90899535614f88eaa7374e6c45f5391a99a2372487c7cd10d21f3c40487630be651149c9939121e640145c9861d086e01cc1d0858307e6243a9cdd39b11910caea6a88e485ef0ca417ac32b05ea0bdc42354dd8e524ed2a6dc66f05bd53661ca83ec97a3085438e8bd0a9af085499354d58a1e08d411988bf0df2534e14c81eb0a214e6e11b823506720cec0f987012735534610a9390a99f16ec14154cd8212182c9cd54cb8be64c8aa64c1612555531e0d5942ea863039c2f09430a98b1adc42054c389c643e2a60c31b046e08cc18483070dee52fe0f48fdea94706d4a5154bd8c0a0a628c5d2230d461a0c18f4835906a462aa5dc66702c20c6442086b305c952e630592c88567092c28f82b2a96f006c33386ff274e2dd2a5ac5f32245418600d87290b2e4182a59cb71140e137c5b654ab8ad2151c2c44bf18cfe1602047c049011d0dae38c8bf106d54b5e96b94a9a95652a41e68d9ca963006c35e86c1277d52be79886371d2d52b66d283d51e2952ae6cc94a987aa0f6c77c54a7868e2bc2a52cdd11dd206fc6fa54a3846e08d43618340a943139436c549f8c9a1a72891c71d224552762aa85ea97a32f44993549b8a9e0e42911c72924454c6e390931aa9331cb45b448359ec620d2612c355033e3092a4bc6b910814f4e341830c9f2b1c5c0788f94a53709ec8bb50e38dfe1b920c9c2130325417625d84ee91ef085c84148f385720b722fdc5fb21c522a615c82e08da70d1c82e438783ce0cfa1c0c0e703ad00ae36988388037006c94d8381005642f447b438187020e1c24488f3095a19bc45448f3870e0e04244866f11e512de1a49446856f18dc15b4473896e1254097863727a611caa4ac25d0505514e38e861ca2fb083430ac5f30c29412e0f481f122f923de47b81610cde412a3d8c7b105f1235605f8bae8f771a0c35041c78416067c0e347ab8076514a29ac7bb21910a86150808e8a5b07dc38843838d060c2215bc12f06460adc3d59022804706a419c401ba92a0e041c18803292a0f2c46a80230a5a14d400d8d1b011d51ce3a987e119a52b86a398ae0a92b525489b8e36a92b0e0478042af806a1534157823ca893167421385c691ab0e041c192d711a92cce15c8309060e1bfca2448d596662352920c28524814c663909318a61f15b4987445b89aa116aa49c0f12923085c089548f8b2e0fb2a46c21722e745cc285548b8bea4262a44cf61107a142aa43c217213143d625690f4a90b085c84d5483843a0ddaa40cf4d053151fe2138f22805700ac1c0801b070e122c244866f02c951f618e8792a19b1ab4866547b8be6426aa3cc2b905bd4a6e340929aa3630d1c8d84d51817e3542a3bc60108c511ae084846aa8570ae4a1553e18b2e4f82a3ac5c1213151ce1a489e095c32b844f05471a3ca3aba946c319251951be52689690962290a978c1b125e151b610684d920b151ae1a291b0a19b139410690cca6ab0f6466d52c78b4e16a438850e9a58e43a295ec3b70d1a4af25abc5e70bae14f259acf391bfe3c8471b8c711cdd289e7748ed5086637424fec6dd092527ce4fe8a2713e60d2459a4a278686289a4d2c9a526aa2d5aa34d28902823e5a971c4271d793c460bb945c9c831a049714e2d8e0e1be4352441582061052715cf111c8238b42a08e2a8ccb196c332853ca8871cb4a215467837a3782644c7271911519639c9422a8c715ec34083c8a86f50dc6f25461813a031291bc383076e447c29e4b3186462cc41334415882a1e5a3a1d2370e86220aa2fd0c10115517634084a6a8b709a414c44bf833e12faa2cc20d09b2142a944c68d25111e7e3cf91e8a8af0634156545580ae486a9e6d3cd0fcd514e3188644a15742ac08850b1868642c289fc313269507260ce834703911dd626f8774897f083426c901d227e12faa28c0e703a9513e04e81c3085a0322879c7cf101217cc07990f301e61f3c3e6876310d2044c9d580b90b761132a26c64305a5076e29585ea822f0a547f241118222076c08b544b86b205b43bd544983e20cf2a23c719033e137c60d544581e646da260c50b227e1302198c3432162067419850778d7a41da84bd09721014ffe39693fea8870c6ca20c6830d4950fe258850ca87b17d4602c71b180a4622a1dc5310a720b4495742b5825e0ad2a1cc547047542268448e32a86f)))) (q (q (q (ReplayFast.packedGroup 6 0x3e123aac4e311a916fe2df85f5042e26bc07887cf0f8e20fc3b18ff3231204540899021051a00c41ef809b0ad21d526dec6f520f532960d58ca49b2f01b46cb4cb98b2a164429e4ca988fa1222652c21b20e531662cb918a9837041c0164bf9a96e21025eec4d715092f2607080d1116d2d6e8cd937b0cce404c46f8b848983067c10684c096af085c84246858946459434282ce95c30a7c91d45378a6e15d42b9807100592b2e2c994b10d7606da4d7c4e128e916362ba82331165162e2c685150b15247e0198bf88ccb15dc9ce401b8036199248bc01b16ad245600d93049227006ca04491180364f5a35dc01b0d75105e00d84169217006c9f641af803606ba484c01b2851241e00d93b29207006c898490180364bd247fc01b274d23f600d937891f7006c9d748f9803632e247ac01b21c923c600d93be91df006c87048eb80364bca472c01b1791238600d915291bf006c76948dd8036465a15dc01b0575069600d81a491b3006c78e48cd8036453a464c01b1fc1231e00d90548dd7006c37548c38036405a45fc01b1fa91ad600d86b4917b006c7bd48b980363d7245bc01b1ebd00b600d802c8a7b006c29e48b582de1c7c87a48b380363e2c2da940891631b2c2e448af8a423eda456c63119de2b2c7d748a5807e4732450c60129b9227e27290a08edf08443b7489d807a0e3244dc5970d023572296c1f50a590cbe295832e913308541b848978bea514a44ac36515c11f26109943e8f5b0864a064173895605ca143c67d050d1df618c942a8ec31c7c983475f8a8e4692392c219123d1bb605594148db710fca0b40858cfa021236cc71f16b5105630184148d5f04d4a1045fb80360a141959064818700e40614369841a4162197c533257d08c611887ac865b00ec8fd4329a6724fba17bc4ab0bf50a1e299929e84bf17cc939422981fe1e5a0d1c2290346036c11a82830b760a9c151832b11d623342fa88c304be4d2c10888a484bf22fc36c41a38db20cac1ad823504be22b444d80f1050e085417b84f70346177c14180b90efa229411b823302da05bc463928911bd0bde36c825f0e4644844704287850e233217ac2150ebe3d847f987cd111e1bb41b84287854a097e12f88dd118508a636c93f50451097e1958285055109163928fdc84530a1c47a8229050e097c47c422991e21c6c19585f50f920a1c1b282290db216ec2f4909905ea091445a81c320650bd63e4832b0bea16ec84c84e3115d0a1e4668229115e0d0c456425f845208dc11a86d920ae22644578343119108a61b488c7046e08d436c905704522322122c9070546227a114c2331c9a1d84195825f11ca1f2427a86d90d8e0d6c11b822905120a1c12282f51c260bdc466871f21521f1c19488fd033a0cb421185e9112a211474386770a9a3ec2194d0a90f8e1ee419582450db20cbc35783290bd22362194c71f046e384c36c86c7045208d41418e87017215344578897265a138c7d842f78f9213d415288eb0e360bda17ac32b050e0a2427a835b06520bd438f86db11330a9446647c98432085c10688b30546226236dc71f0e3623e44854369846a1b6419594c10f92242445d820b0db6228415389170bea1c741b480b9050616ec98b85830d064dea1b4c369122208dc11a86d920ae240c99684dd298a245236dc7c92982242445d8369122208dc11a86d920ae240c3b0832b0466043405f92fb1b7a0a0c14485df122e1b6c8584369846e08cc944891309f2082c11a86d920ae240c0ce832b0bd20a0c06f88a101e222743e788bd06d1227636c832b06b608dc11988ee8f93530411b82350db2415c3e4819911f623f42f482830172037c85487cf0ec622744588899034644e445c90bb116d22760cc8237046a1b6482b819d033e22744809139217623fa47ec237046a1b6482b89af11fa067445a48fb91f6067445949af935e067445749af846e08d436c90571162530c47d47c984660cac3b087c9050e39323e4d4c10f9123c69c086d88f931b6446688f1054e1f2446c48f1919a4b7c27a86d906560d6c142823704660aa485485df0f9e23be0f28167224e0c3a3b0c8ef054a23bc36c832b115e239447582a30bea1c6c44d90210f4a3fcc41f886528b2186c47085bb0d6e1d82477c8cd115a23bc1a188ae91df239447788f111b1243e01d91cc91b322bca6188d891e31f2436c48ef846a383436c86c70c1e0a9c2ef82831cce4bec2a684230b92316443048bd86220e0a456c237046a1b6482b88c88f9317a465446db8f9a21a43e78763065608d49918ca522211b6636d86d92182243c19582850552144c45746d9a25e1b643e488ef068a2322444c1ab28091b6636c87c9921e233236cc8ef121e1b6c38c88890f92218c36c832b050a22bc47284e1210e236410d9431055122261b790a911591b6638c86db225e0cac11a88890db216ec14180b921f2240c45d80db17b9222635690f912051b6e89786db033a232236dc90f225e06e445e88ef24d61b6c3e7888911222424478877110724422478c23511f624243568717230a3294a5046db907e243c89781b9117a23bc93586db2212242236dc773046e08d444887c910c6306c48184e5230a26bc05c8145050616ec36d864d05ca23c260dcc1b09ca23925eecbdd114149ae487872f06560a1486082a899530cac14282351952) (ReplayFast.packedGroup 6 0x8cc4cc8703073616645ed82d509062e6432585ce93eb15d42cc49bf96e22dac4d946578cae05145ed4657937e31144cc84230cae2f348f28c168caf2dec4df8c451332108c38184fd03ee13fc16d816105aa258419e89f5170e2fdc1e5831d1436357c6748ca12692195a50dc4fd0a0227c42568a1b06862d4a5fbcc4506fe26642118393180e479467483d517692e1e4df8b8696f726fc6228999084633245ed82db05aa334464685510cae21e43ee927916f632fa5edc66f0a0213fc96e82e4979b2dec6114b99a06634725b6c2430d32435a5b3d1d108410dfe1bf8c448f5f140428183c0892f337c1e88bc086ff0dfc5ed8d3686ff2fdc1bf8d2b07a60f7c5e0921d1a010dfe1bf87af17322fdc27e850109fe2f3424b8b6d16ce12b46954497890205144cc81ef03ee199c1c981d10882125a5e6cbf712dd1ebe5cc87af17ee151c4cc8423205a30225cccbf706fe307c2438b991aca30241ee83d920ca2f32604cd650a02140c6748cd507be422c5da4b9986fe160c60f8487173200423d7c7af20b12fde1bf8bdb1a6e1ebc6328999072a0f2c2118b99187215141c5884f0fad2e6669b87af1332108c2a394ab10aa21443ee885b121a32fc5fb8cf320b22e625fbc99908461b447c0941f187d2fbe26b89d697d70a641544bdf8082054c7ac838c97b71a641bf48ab872a0fba43ac4951f811fe624a8d60872713f427f94b31156136426b8a0886ff1fe41bf9101072615544cc80df1ff214cc3168d1b07962f6c61c8bdf007a21d25edd13719ee2fac4d6c03b0c8921d662d901f18711fe61c991010aaa2f6c1bf89ad0ff221d41d08ff907de14cc2cc47f9933213fc28180470ff2022a5edc3930c4a44024d6c49306ff26641c9843f072a3e7c43a850109fe26b42418c451a5634945fb8c651a2a125425d803b013a0174586837f05aa326a4d6cc451a860e4c2a8848d237e26641ca8f9f17ee307c64d81bf1a2d21d68808875283a340243ac875187a26642118927a3ca335243ac3932202266427f85030ae640543fcc01d050250ba3bfc9990dc3108c8f2464f9332108c62d8cf717b646cc6af4393a20226641c9864f1a1e50743fc464f87261dfc49391011332108c2a886e1135a507460c8d0b09061b2c68186310c9e21c443a87e1101a216c5f78cfb0976100c006847497df471c7878c7919de2fba4d6c9990ff23352370c393220226641c486e10d96342c3fccfb121411b864cc84230efe154493c87db10960e241c989272202195c2448999237e325460990a10ff23d9422846578aa24cfa1c9c77f0dc230244d6837b1ff218b432b856d18da317c02183928caf15441158999084630b493c8cf30cae21c43c0859d0b3e30fe66b91c718e930b62a8906a935b1dfc370837b045626642118c6f1ad633dc2b6900724f21f547fc862d135930263bf86e106f608ac4cc84231ff218b460490070d9631bc67b856d24f21f544d6c7810b3a167c4d64c09999a35aa370cd3d0df61c0c3708d430d962e1e6958b7b93320e5427e850116f62e0e5c48b6b13792dee4cc839509fa2dec7db84ad13652dee27e850309560e8c5c1477f924e1bec38186e12202140427f8c5b1856315c606854920e608b43658c2d181230fc85d837d0efe1f748508c3d216230e42418c4916f6313424a8b86a1632664211838b079a3132850d0b11331302662d8c570d9641cc2a489990846302461e941d1f6311447fc8f658a723d92604cc2d045a3ec2493d1011332108c0a28c0918b630ac62b8549045a1b2c6168927214230fc8708c3d1f630dec7d850e193324aac8d750a198b6249c1168c5707ee42ec85049278c6218cc4938c48a17726642b68c3d2163507422350a186fa30b462d90958a921e04656c8711f5d30b62ce859f187e471c6164c09981215342a88d6a9813425485091bf195a04a401f89990846479411e8cf70f160e543b48d5f02a2054c0c481bf17b6302406f8092a143051424650959a7a1b2c32c803f2391421e11d87890f0e212c42d90858cae14847d950738c5a18c43fc8c48924f46fc6184923924e248c26b8924a0db15140208fa89f6315b47d84b6b895a12c45b55065a43a341265bccb7179a061c6115059807e48c282acc9d092a3252819c6cb199b1b3c666499993321c0c4204999a06607bc0fb89bf230226624dfc7030df626fa5bdcc3f09763122508c161281d283e54b84d7152126de0b781928ef31de44db4999933213f427f8a0d16fe2dec26f8a0e941b2df450884d714192df626c84e516f940ce4cc84fd09fe40965808b069ff3506c24949999ff2266468a842d20493fe67fc8999a12a2662812c28117ed405e30e8b1c9ff334f42158d14933313fc2818ff91a7a10dc5fb495989c22e524abc71721ed17664cc8957068a25622e7c5cf0bb214f22f1c5e926fd174e27f92ed0cd21c8435b86e10e22174c2f188fa9fc300548124fdd808a452a336c66d0cbe14f27ead16122c93ede1ca8b709ef71694a39944e9ebf18cc2a486cd0b3e195c43887990f522cc27aec55320d90e4e2a784310d9641ac1c94f1d9f220b4a342c68502ee1292580cb011606136c58a461d93d6137c58a45bf8f9a21a438a85f521aa46ec2df861c9da7138487c4e878e2a17048dd4e678ea647b2709c6810d41383638d861c96af03c45ab48d583d6)) (q (ReplayFast.packedGroup 6 0x19c1014bbb83e63fdc7a7860308d12ee60a0864918e52ed602387ae9753107420d85b3099d1a36346817d24aa51a401688dd0362080a5d2c54d04752a6e54d84d71541001e0038d969747001c8a54b99800e3f722c6c0070b191996003866496b7001c5ad48b3800e22ca5c3c00723952dee00390e896e3001c9634b6d800e49da59cc00728992c3e00394069613001c9374ad1800e321a320c0070c8118e600386389443001c9b74a1b800e4f02506c0071a19266600391188c87001c321498b800e3dda4c0c00722f104ee003813a919b001c4664927800e4532486c0072259230e003903c917b001c81f46eb800e1baa43ac0072025205e00388c2900b001c7c547e9800e3f2a3e9c00711791ebe0038f828eff001c7a44711800e1c42101c00704050db6105834306da417a065c0070c82032a3b5c8fb0d411d260228ca68e8f2a0453f8a2f150e299422d8a848e7b001c0e58f828e13288450647038c6240ea37dc0632195195e86e869c8c9f06f4060461da0fa00ec8fc452b8a6614ac2cc45dd931612b45844007800e34c22e7c6311eb9140e3c2873918ed14060cf946c89ff0a3c14144fd806a1912279c31d097b2ce4256899c87f70f2c89b438da18a123a1bfc03523ed09d670786cd1f4508061ea825e83fb0f4c12f401180262012003c00700220fea0fbc7e1101a324a0f7c0352831054630e84e509ae27a2003c0111332108c0fe85010e12140c10083cb072a13f400381ef03ee419c67a8151061a014c13a837f090a0e3425e84f3008624343ea87a909fe2f1c5d482b5174913fe90d85ce89e733a45da818d006a020225ec7490ea21ea43ef890d0e7a324467182b585d60ad21bfc1f70402140c67a800709fa26641ca83cb06fe0e364cc8423189a30e46308ba3031a467a1bfc1f702a2266410083950a06014c67a84fd0796193c3bf8ce9188e2ed213ac50109fe0dfa0fbc007133208041ca8cd50796108c9928c3c83df001c27e899904020e541e584230a0213fc07a8125003e054466a8c1904ea34120a8c5010a060a82003c4fd133208041ca801103fa140438484ff000e46fc18581f701ea007c0a881ef182e32440c5838d05d618ec62f41ef82a214044cc8201072a13fc0fb80f5024a13f41e5842303de09d4606438d8bba260213ac18b008230bc3e941ef933208041e5842326490546280899904020e5427f81f701ea007c092801700220f2c2118ce9184601045ef838d037e1f7c5ff876b02a2329c0f741f7800e1c2400886fb090a1a82003c99904020e541e58423000e3134674890d0fbe1e346748c151899001e1008999072a122c24484fd000e004427981fd0e1212f41858c7b026a0e841f7857504661c0c0fb8063008e00b47f28275067d12f61008999072a122c24484fd000e13cc1e584231ea6424432b8c49187230c45d184bd006e204c8ea46579332108c32b932519c5195e32b8c91176a12f40c68059006a2eec40b46579332108c021890d0faa1f7c4068751097a515c5d444f393320e541e58011084607f4384830d18ce30ac62f8f53121a13cc62e400793320e54244848b07420f2c008842303fa1c24121830d1ea6001c7e0865710ea415467182eb261e1e543ee890d1891195e4cc839509161224008870903fa090c1868f530796108c6748ca105d6195c1c587d50f1e4c3a32bc999072a33a42a98c4c800f1224245899908461cd43ea800719d2243462640078e6a1f543f3881300221c240fe8243061a3d4c1d089990846195c82a8c91193a0e2c1c68519000d195e3f4874705d64c3a27ec01119690dfe8628f5309110a862b983c884bf125443a923323ad08060088cb50f5e0a84100825f00221c240fe830d0df61a848cd866f090a121c7a9837f09fa13fc57b425f8402097c0c58c1e84bf1c24008919b0df61a8433791c484030a843d78d0518d2080432b8c4d124e356c312858300221bec27e87090a061a8433791c5149a291c12f8a4e924f308c01f850109fe153494b87830f1e4c3c1758ca1218a351c0958caf0382332232bc0110e12466a100c0110e121bec62682010d41177600886fb0e120e4a2e7c20118990e4e33786a08403121c100437f86fe30f41e68c3886ff004438481fd061a266421189270a020f3462f8c9119c60bac24a8ad08403266421191e519d107be10081fd03de07dc65b42a18aea173c2cc87af06fe0a8432b8d00854300440fe85010e1213fc0319041219e0c2c15090c50092011c245437f8e1200448cd839303de26640fb80e311260dfa2e7c5570b9d0dfe00887af1a02195c37d84fd0e1213fc350919b0cde2bda008c37f04862ee41bf8b6d0021125e023816480230dfc4cc85010a06419c008839507de2664008839506fe4aac7fc853320a20a74867401186fe1bec3848b6d0d3a0dfc5b68011180e125c27e84ff0aea173c2cc85dd15ee195e5e083d51a55173e29585591ff1004624b80111a6e173c1bf8575133213f428084ff0736166434c86570bba2bdc8e284af09622c3a2eec9990e061bec2ee4657988a12348df8d5f18462294650401186fe090c37d87090b06004434e45cf8d32124a24bc5010a060dfc83389990df61c24337869d06324244455837f0df619bc384869d0632424432b86c70b9e124c0b084970725173e1bf86fb0cde1c2434e85750cae) (ReplayFast.packedGroup 6 0x3cdc6d483db1e0d32966c683db1d5d27e647d869c932f13944fc497f932e26844bf8173133d328609d847e868306b41018139068132762fe89132569317600e8c5c9937001c1e34c9780d6094a64ac5470295324e63487108cdb4a1c716866d063d32463908a1a925b24b448c4c8d93a21ef4533492d862624b2643c31314c131be45e82588d0b07643424b5998de2d6263cc5a918eb1af429e4c7389ca279a637c9a7095a2d4a48ec213123931b633283c498d31a2c343853c98cf0a1419586090c0a3196489928698c316cc388419183221f2262fc6910d2e1c4262ec02502fd316e3218f56897b12f459d40ad815a042a62bccdb175a0f746654c4d9b2631347754c5191f61a7a626c3d71db931265ff86ff2635311e35c8bfe985f02cc6554c2d8d061a7a611c3190d452ffe33493a497cf1bfc37a869e97bf0afc0164b8982fe080a164c2c90a792e0e76e8d9307a23b525a8c8fb102d2d2e95888de967b3574351855b11f52c3609a802c9597047c08c82028937017c24d4ac3958636ec2a08db89587151c2a68dea828707cc0fc8142915b03dc166817527a5219e0598202902b06bc26747ef91f64bb440b47ed84e216e2265c6bb09951dde09c817e8eb3485411c47538da21b3c7a24703837e15348b646d98f861d62322cfb91161143601d8d490a19174e45b84a48a1b00eca3044f3a7a212ca264c6812539131e489876a881b16743f743e387c612bc255896313860d244d143e393aa29d41a48b8286f712ac256896e85ef04ac0de803919e2031a15ac333050506d632182ce81f308ac1168e0a8197131c15380f9185a131c09080cb11860d7c1b08363023a15641f5801f003a43742cc85310a6609e416981b5280a178c15a8bf31a5a0d7c0e18d3f192e31f436791f0856b0b9461a8ccf17ce120c01d837a841b1bf438586a0836b131c0908c2d0196230c1b0835d01f21bf4385831f0d4103e667a8c2d00c2020c26381210196230c37e909d06be0d8c1ae811d07d6121c337866703a20a9c0da8cc28197131c08e8121185a15641f582e300c233d40fa80cb090e020c34c866f100a1a5433380f903ae37d4a528ee71d42062c4aa40f9a182075c7ef80f9053a271c5ef820d163a0d24576420d8db208341a48b6b132906d64f989f1112a278438d820c81f3007c010801d0b1e2b2a065c4c7023a0484616810d00c2017c67a90dd08460fac2ac858300920e2403980cb0906020c860840d0b3214cc15a843f099219140b085d305460a7451282f726e227c40da80f909f62a7217bcc2d07d60a8c512829d00c2160c1c4807309e61b644f981b50efa143441d88430fa20bdc3f6907f14ae0f8c2588c2e85ef2b0c5a58b5105ee2cf2286c50d0a1625842588acd16d5174e0fa801f004200742e944f38b0616ec30c886f0fa221b441f88670fda1c6c08e90dd087e0fac1c48073054609f4512850d0a161d4c1b887770e0613ca3bbcdcb1d7a398475f8e1b00763dea3a9c55907d616642b88c2d00c6160c024838900e60c447e98a570e071f24617464583ea1ebc0dc898103561fd43228e331c5e38d471c87031c6d19163228f311e3e377c2a8809d018119163228de31bc237746ed8703892a12ec5864645818e1d4c3ad878b27ca3cfc74b8f29025e07da264c4c7023a032c24184c88ba7525c2e981b68993388c23acee51ba21eac77744219dea374c712890f1d090dee8e686450c623a0a15ac55907d610342cc85710ac614cc29884c7019633d4616848303ea04741718063003e008400e90dd084601242268bff084212e48ce81ab0992266443a8b5b0e5a3f4c16982b51dba3c6c78c8e6b1ebe3a3215ad0c106f622b44f88e5f056a1ddc3818e611cde39c452b81c30da212c44b242b59e5e3d147638e5b1d2a0ad4097881508e91c0e2cf87031e7e3a5ca5781c3190a3142381cf5f0a921b343818e8e915b3bb47728dd11dde3ba44568e648eef378c6ef8de91b82167c611452d899214b2206c2a7098d0f862578b888197131c08e855907d60b8c6168061003e008467a90dd019615c42cc80830cfa23ec312844d091a103423f42e38c464aca065c1f5098e30b40318061003e33d41f590dd0ab2160c024838900e6032c37a86290b32020c86088750e5a1c84299848d1fa611fc65281b505a60b8c3bb83e11c45032e2638121019514b62d9842087c30f848da40cb83ea30b4030805f19ea020c065848c898f0fac04940cb8196131c2964c458da2172261fce3d1c721b447114767813a06fc01c80c90ece053a61ec6bb09a130e635d80ca98630d7ca588710985f0f8c25589748c3b027430e4c2d809230ae1f58090984718c484a4c1f9fde187c8624ae7881e02da106caed15d22b8c5738ab7041a0bda3bbcc1f0eee3a0477788a51be91dde3bb91b4983f3a446ff88a51e712b3627284d714091fae0d881ad00590f8644a8777159a2b9c1f08ae88eef27c444a84ab15d119e62ac83eb27ee012460443e1874619e43f583e081f3276453c8a3712f22a745518aa906aa12bc0b780f90746067c1f087ed0eed306628f8584982f02cc20f4c139d5e062c6fc48039e2e200a606c4b1276130269f7938e97ff048405a90ff0122230c0da829d04f12fde485929497bf519c6ff4bdba08e16b42254bcd8aa649e25e3c8d9178317ec14c406b80d6))) (q (q (ReplayFast.packedGroup 6 0x1a0c34e5159837e401a8a9d0e11225453e58d8993095a2c428a6c24f17e1452e18781b101ed44fe5b88c60a2632be44c384ad15e933464d48cd08af3156c2f588bf0af23892897ce2923ce36da896c555267a4dd49f750478d4632d48235127917e1a8a890c6db220a2dd2630c667280116be2d78c6098cb16bc3038c648917130c2455119a2e250ba43bd2c910ed441633386daa203375c2168efca1ff51c470d4829a94a20a287bc21b20e122d65248a4d12d222d45204c6f9a3a19e25a4ca1b18dd291e4e38a47149e45f4526499f933e12b45a449a993522d8287ac137092d1a363468237251143a66f68e3f266238a2547ca8f15254396925831ea1c316d42d88c5ea1af4a1c39586a3208a286c18f50bb86c21a0c5b84bb18a4e2ec27e0c6971f8142c66f08f21085a3cca850ce6b293942563779104a1231c8462850898e421b92649c361192541ce7748de3037a3802042c085122941960d784d090ef21dc388505f8bca3892596cb2d14f9416e1998c37986e0b4a15dc6830575416629885290a722f6a82aca6714e20d1454b502da61a40b2735c5310a5216624dcc9a91cd626e2823c3e927dd411637f86f50d3940ce819923aa083328c9fe923aa07f0844a5a503d9bfe37840de8ee6a07711a438387010c962392819d3fd21fd40b60db84cb88fa132a52dc97314b60c4c5395015868a29a2809c96b068a25f252cca3114e22a544b8822f14b1401e2a3916c9ff70b542494ff9a7a64d3a6f5c1a3011637ac29e4ca99952245a712c7211c493fde11a8141240a09bc0164fdd9e024c9471b4fd591ca11a24fbc5f313ed3f362ae843f23fd076e29c81da9f97005c8224aff95ca2bfc58188b513113f063488b7112253b5e24782e502823c7423f4c3185720cea50fc505143d30662a18c18984b1ca461849b7895a26da260c4d909812d2e1058c24845f084411746218c422d2a5bec4e316f90cbe29c832e8d7b1af476b46798cf2032a0a6c63f02990cde32383369c830fa49fd417782ee390245ec24311791cde11687369f6f00dc8ac4c2589ee3092117c5f5227d028611780a09f634af48b24fa389c645ea510c5a7144123860d188e085774a9415d4f8b8ad24162463c5db034623bc46385809f07138c27089dc9f033fec79b4f7ba5c63b1a164c1ad05913dde3258cca9ecb3e448624f5da40a09c494c4ccb8346332a7acd205091d3d3e8f28f00991b32345494cf799ee38da7a4d24b133929d658e8aed069227aa1d1ca75074629ca185c30b254a22e2667cccf04660c1a214cf231bc610a478149e3837a278a47ad2a511e93c7e7638eaf08623b0a78bcb5100360832164c1a305920cfa787c13d04053bd66ad8a8720b629ba76bc2c1067532366468a969d2f3abc1e68eb89d1f1c246984c87939e2a2c1a48a6e94db1ca434f49cb94da272a596cc8712f929b65968349068629b24e5c9dd13962732742c2bf06713a0e163833a8dab1c6436a8886969f268c2578b4e92c7258c2578a189cd712bc5bb42c984e20b2419e4ad7a94e2b5a6b4c8b7094d332e4638cca8c3b10bc30e4cd791fa335a5ebc0b104f12d76245813b01e92c8e4f28ae306922bf24bfcbd723a635a2015c7170056142a0b9c50502e625fc38b929125062c8a4dacda51e060f7479d49a9935212ac25889b493532d744d44e5f91f64dea729ce151c6a38cc70882b71c45389647d89f90dba1c4206bc0cd01ae00b2707ce2523ca3b5a0abc15702ba00b26f5c06317e103768d480dd1aad36ee7768dd1086a3b52346c3610d1936e66c98ee707aa3b726cbc62b0bfa17fc4894d6b8cde27e2336c5fd0bfe19b23bbc1f10eee2db41724d65a3fa08f245ec25b1179358639486230d2630c26afcfd52511327637a87010c552dbe3158acd8bfe3272163c2c1058e0c7a504d4b3159a282426c8b6e9ab72a2c54384e5139d088e11181229a93068c0ea81d7008e240a695c1af09992d4e0f880b711712d360598b88964b240c5b649d789aa138c4eb4ac589c234aa19bc337027a0b4a4cec361117200b4101813d061d05ce59f8b4d164a2d4c0b98ac492ff26744bf89a281f7037410d8ff12626355c0918a0d01f5351e6ab922e8edf05b43b74d4392f229e41898a5c9993332453c4d3d954e25f42568ab09713230c5c44d3789ba13645b04d31955213744ec4d2b89ce276222dca45147e291c5268a2908b6292a692c4331a59347602493de9a2f42246db4d158aba47fa391c95312fa25b425b89768dcf1c8c31587010dcd343e37e870f0c55338637b8ce09a1b1dfc09d848e9a1738bc71b83d51af9341622090c29a070ee40164d019c9e109c72945c38a961b2c2e14b5d895a2d7267dc44d1f8d33de9238e2899e7068c0164cf18c6638fa677ca7115262a347e68a3099d329bc9d88a8699c702c40164a3d949228f45148a4d02e6291a541ca8712de12b4541482992a6273441489d899bf2d845b28a0109ca2d8487c8b3692cb17644b24cd78e461b8a66ac6390c860b92668cb3727622d82667cc69061525d62d486c486f725e41bd8974999b248403c89ce999716e429e4cc992da12b453a4cbf8d821af465c4cb794d21ab45584c39900a124a5c7cc390e2103ee07d81a4943f2e3c27284d7143d32d638386f90d4131d62b993b88fd30d7c38887e918e932be0ad802c994f) (ReplayFast.packedGroup 6 0x4749b5924d26ca0c445c4849305aa058419d81b7195233446558d16865f1af40db4173990205ca181c30308420cbc15381a30d321a4434b83ed0092157c04580630af218ac830866d0c7e492a2bcc65d118d123e76f8e230c3a3742181c48f0112021c090811b023a108419790c10d321a4434b83ed0abe2bfc2bc823504ba4384470866f063e338c5a68203060622e424080b504de4b9c3e98bf10e02134c33394d913963ba47478c8c8af3123c08e828308420cbc34c83ed0d2e1a442478089010e048408d811d16e244140d1866f063e2d4c2bc8d49133915e6a6c857895ff0a74247c421065e0aa434c869107da01242af808b091e197c31f90e4891f022c0318fcb0bf61a640d188d918be0a642da8dea8843123c62c8aff091e0c7c34184211f960aa47c585110e56435c0f483eb0b2a16447ac826905260a3c568830e9f170cbc247831f22ca47227acc2831f9601143a48cbd0bf6492ca5e929909112bfe2478c5915fe10840d1859107d60cbc15491751fc23d646558ca9273d3d6657f8a2103461a6c1f582811d2b1124a4e88ff0dc92bfe210827d05523a547e58afe9ad7011465e8bc0891f123c2108fcb1fc2068c19783190d02502c9f0929501060aa40238049008a46042ca85910d363d641418d6b05c93d6651092ba9e8f18ac80892c8885310a48e2910094cf0d145334e95865e0fb2247d3a1091d23be316867d264a38fc9a98db68cfb375c78489ad1c51123e24785970e52068c566886b0c56488c33e88ee891f068c2478b8f8e4252dc372448f88420aa474a8fcb03460cbc247867900920e5c6339045011617ec031829917e209b4172853d11f64bda247c42105523a542478fcb1fc2068c19783ed0b2a164434d86931d220b9402385fb02c2122486d822705060a4c5c74e9583463a543948597159a21ac315864311dd3cbe2fd94bc9d2b0b5418c842105521234902907521893a465b8949c9c2b388c7c58e4c891f4e841ca8ffb091d35ae8d782930c852bfe024808b0bf64a1c0318298891f0cbc247842105ca0cbc57f917d261933c678193251c712dbe01d934295ff0aa4827805f1f963f840d18227119a0e5424483bb07da165434d8693171e1c0446c888d256d123e1ca948e83fb3cbc72d8f411d2a07f478c4421891e0c7c04481a30242046c04384210d06338c57f8b4d83e20c3c1478fbf219d2bfe08d8121091e0c7c860831100e6080c0be88b48eef33c470a448f8242046c2108089010e0cbc0d1848f005a02c410183190eee502c0d1802d04e63fdc1729293090632e41f6442188421a3608e828288430474470827d084119067958e6f1e420adc74844218346022408d811d054e0cbc320867908421a04041929522424c7a210c641072a0cbc33c9287208a15740d18089010e048408d82a708420c7c5da8683192244842f590650a72328424644218236021c19786410cf20e5414e855d03460224090811d0632123c34692b9005a4bc47a392872182068c08e82a7237a2fc404285eb0a720b4c4e58421151e3a3c774468d83460c642478b4d0059190614e832f03460fb41538a210b2a19042f588ff1081190619783ed0346288465c869b0112021c090811b1a1a00b42058621081f1904244432f95fe0cbc032808b008a413c0eb432f80ca2bfc0458045209e3f2c19786970d22103c1f48d1d16de1a3418f8283051e09b4134829301ee317c31c830f03d21444228937b0d8a35ac2458fda9ad709746464b6f83461a5c5b782a893cf2b944f38349160d2bfe14e91610d1a046c090831f2182022408e832f081e3474032831103460a0c8d2825d21c202d42258fdb12260ecc677468d8cde0cba260c6ab09810cbe1f4832f21ae1a342078ce5063e0c441f48d1d0ac20aa4032808b008a0a0c147826d1f6235aa346c29d22c20484197831f00ca0224346811b023a0fa486b840f1a3a0c4403981a30506469405a844b1fb62bfa197c40f00ca0c647ac904f07d23394032808b008a0aa47e58d1d05060b94134832f05a53d66090811b023a347420783e9208a022418c856100ca068c141848f005a09cc05888fb1712080c1db84a10a7a192c73fc2d5065d123e3bf813905c9103e68e80650346123c08d8121011239fc18f86831eb20a748b0868d234a3524090811b023a019413e840e9a9300948a58202881f0a9c34b868303462d4c6a487af081d417e04285771c49103e89f840f16b93d6668e8493091e39fc090811b023a23845da4e7f8cde068c1f492871cfe3b6e2ea905e9cff123c1f480890632048408d8d1d00ca3d6416a83e9208a0f2c044827d0676019468e811d023604847ac81611396388c89b8e7f1db6243c6e64f59a08a068c1728139005a410c7ac448fa7423474032904f091e068c18884931f820edc6b551c9862235ae03988b4891f09f4032904f07d2347418c879b1ad60aa43378c6705ca41142478299240a07cc19f4d6b83461ca42e885db1ad5345e68b913713963b52649c6df0dba324a8e3cca308cd338e17f813919c6080a8e2c43326b546fe1d984090a7946d618f8cb4a35f32e413882d2a34b1a0c4ce519fa1c209e28cbc66f0925462e8bb82d2a30b19bca644f0f85a24ac4568413982723c3a8c0c4a107d945f602281cb039a2e8a45fc5ff0b0122f636e88bd117d45ee3959440a2f3)) (q (ReplayFast.packedGroup 6 0x44da2c9d01312d9104e1c18ad880d31cbc0344409831606346bb43ad85be0eb41734393815609cc2dc41fb80de23d2034c2a7053e0a942cb84090b1e164c31186290346131c0348f891f8e07ec1bd8d271d820e4c209853b0b6616bc50d865715b1104e5498a71126a28c44b88079106907ee34086a10902517494e81f903f620a2034c1a3053e0a942cb85930b1e18a426385390c4616dc6938ec1072630e496b83c1078e007c03487970b66104c402847f091116de14f82a50b2e18a42db837b18731a04a1686a117e319bc56c439394ae0e4c52145b78346165c20485930b1e18a42638ca506f629fc3408965196216ba204c5b70846165c3118629054a068c2c9858f098e166c204804f090e30e49c18bf114360dec3078c5914ae342c6018f3698bf258c50344098346164c2c78629098e16dc21185970c460a942048bf125ae0dec5938d27088e295c34185ae88131a043508485088e102494e4c599b1e3b3470f8ecf1d9600d4322c54d0c8a08f232bc68f05cd16de2c785b70ab2165c3118629054a0a7c0d1839d098e30e462c865706f62b646938683255e3094568890f004a23d232bcec10b2e163c0d185b70ab218a4263839d1872195c62cc66f05cd30e634086a109024a7420a8d6897e30f1c1e0806908121e5a4d3c59f055d266e9c583c08b6f068c2c9858f0c52131c31184470b6e16cc14180b913be30e24b2cf7b1d5d1fa674d93251c2d1bfe0d1835f0fd21bfc6658643067517662ec8965134e0d0c4cd4bb5885e3af25c8cd8d031237ca362c5b50d891f1654587c515092dd612c8298969b3c5424a8f2c916708d44594b3b8ae6326a59bccb50aae4aca593ce1f264a3aca57fca1b1ee92a0e634830c8d17182c34543938d060e4a52cc681078d26e66bf83d71c611a2e0848298895f49440fc8ffd0d160c321bdca8306f612c42578aa284ef09dc79749b1803a06dc03545ada55e3dd21c3c5ad0e5a3f7c85d8387167126a665c85b10b6a20124ced16107dd1966902848c8ca7196428c8652931b4eac7f48b929303058c657494d91ca08a2487d0cb003e50ea463c79b24b2020a45ac4df129920a62d787968afb3e5c3cd84a3094a15f492c47d3895612c44c646978bea426a33cc5730b31195e32b91308ce304f419f4657949a12c44b4461d9f223f62110c2210e5a3f7a248c61d1351123e472846287c7328424843bd95ba0d1458e4303813a39b2042c08506c20c7c337808503f61c3c37e830307c604742478283247a08a469391c1213a032c67a8cdb1fb6020c30e83bc891f021418183e30dfa1c2c32b811d054e123c042461d879626e2247ccdb0b76123c6928bf2891f0d841b18a5887c71c2c1b1809324460aa2181c0850e1e1bf43858363060604741f18283247a4c4411480cb0d390f8e04283630e1e0c0c15384230bce349c8e093750cf2336c1f183cd19f90f8e66d83bda64a3102181c09305521784a6e41fd8cd241145ff417d976a531c466417396ca2cdc1a48a0081eb2a2c537834514c9021618180930242046c08e936b249a4d9404281730d2205f407a804705b6301c7a4831e81eb0c0c9b58093023a046c090808502e605f4348829d249a19bc18f80f5233e0a0a07ad24b01220124049829d1abe4dac9fe80f482fb0b5c0a680f705fe0ad41014173810a0c0c049829d0242046c08e936b249a4d940b9831f0d0607f40238bb5180e22e44c0817d1e9107f60b9831f0d0602141818093053a048408e936b249a4d942498049005a230c92582b502fb0b4429c912482e702141818093053a048408e936b249a4d94188831921820ef40be804705aa2334016828303e20194041861d0d2e19e41cf8483250e14a46048bd727fa05cc3388b7482e7024c08e8283053a40cc12e91bd021a05cc677853b07c6123c0fe417380e62a0c0b946979ee233444dc86968c3b49349b2936b008e00b40328093023a0a0c14e861d0cf20e6c67d9287181240ca34bce3723ca3c34745890f1bb105f6181924d26d6024c08e8121053a021418c9365232e0124016817d11851876049811d08a10ef60b083bd050505f60be8282877b073c0bed05b05c902161818093023a0a9c9b5924d26ca021434c86910d2e156c5b8861d00ca347482f80912802011c337865d1f820c7c5c8817d0452101c1de80f482fb422c0be91188c3b0214348869716e2156c18180930242046c08e82a7249a4d94337865d18c23f5430e8487176a2224a17461d810a19bc18f91650606024c15386910d2e2dc463084230cce430434c827d023a043418890530c3a20a41f193628c3b0c44181809321821872042c303010a019404880471a3a124a3b7c3d91c7519b635986e4810b09f41818093024204749b5924d26ca0c4403980850cf2012468a855d005a224c21f90c100c2230c0419045250e2fc448b8e83205a22d230eca8319d115e68dc8afc82e728240b98b27167626c49b8876e810b0c0c04990c1010a459418c91c8810b0c0c9269365010a4cf434988750af24a5402384928af3024c153912d0a5639ac090811b26d649345c4852d0af2527424486b708fd15e6049811d089110867a78e36810b0c0c049829d237a0c7c13e924d26ca4304822928727de2fc404284210d02502c94a8083008e07c4172833f24091086401831f0606024c13e81210236) (q (ReplayFast.packedGroup 6 0x124a480ccdb226e310247cc8f9026d19f699e88748c3f271c5268a51219a28fa207c6ef21310f662fa8abe8787271405f8a3082bb0574592421f843e45a21b6c1d5205e2f5a197c71906d9095e9dd896284ab272c4ec89dd0c3e2d3a128c0d101c200b2099c04b254e34640998338839f2ec47e041a5930a26dc574414d88ca118c0839346826f07cc0f581ce8203271c05f892a800f4e8400340f5a5aa03d41ec83df1b3103d678283db1b4d001e0a680f5000e0f2c0804007829a0a0462580f5144204dc4778699000e0c745218423034903d6003831d029a03d496a83f528dd03d60a6800707ea0c745214007829a001c1e580f502033a5496b40f5800e0f2c140814d026e09f464580f502020aa499b83cb03464b54a37890115ad04063458c67053207e4080810525860f0ca319119176103d664583cb0f360c64a3792d4800f0a040a68c4b026e068c13e80f50d3215544778a2104aa337c00393131aae03ec1288e950a560b8c2cc8b2301fa020c43a83191dae3d5c0ad8163067223740168ae7109109462118699034b068c65c862d1eca19f48f293411c7d001e66f81a3029a0a0462580f504aa04dc47785550d3209f415480071d2a14ac171859910ea0a6412881f303d607e40808083034a2c8c18c8ed71eae3d6c4e540078552068c0a68281189603d412a8a21026e23bc2aa869904fa16441f78cb91952001c8c2831f1e9a12247a886492215001e0d18cb90c5a1a2c349869904ae39fc11382e502b6058c5e087010cc64bac325801d065e001a12bc68b084635c418f80111f620a8212aca210d36155434c89f507de32e412b840e81eb04dc0a681a304fa0a041888cdf04aa03d40d183f519fa33a4480946e81eb0aa41fa8c6719fa0a640f5890720e203d212accdf0b760a0413e814d026e312c0d1831107ea3d6414e93131aae45840418f7b063e325c12a93570cde240410285330cfe4fbc822869d26e23b5c19f8713028a27cc4fb89b29ef70c6417e83390af13d660a68cdf0502312c0d182a918ce3d643378fc1063e15fc8a64f59829a0fd409b827d050241147ac831f0f363dec98689ca9ef71af419d833f05aa07c40418ed69ecb35f489b8d989eb30c6417e833b0af1258e7758d931c4648fc76e495f92c612c4255895e95af19bc82289cb1ff60cea4fbc9f709ca256c4db8a0293ef2e544fb909893c32e545204895912a2b5c4f04deb949a29244b484ad1bd514de19c81f10a6d3d3e3679418983725f44bb84d712f1040e0818c1a9e93473c32949fd863a0aa209bcbf90bca199c0a68281189604dc9898f2f0a560b8c2cc8c7510ea27f435b90f109113cbe0d185d50bca397a09bc281029a312c5fc81a30baa179447d86670bd209f4797937b1d2a14ac17192d710ea27f435b8489026e11fc04181f91faa0a649c282a908520c745794f2f97f2068c2ea85e511f627d49bd4bf983462fe2786ce29086636da678d20719e134c67b28fee93af275c6984ef58df2160276cc6f721c53b3e2fa85f314653b36a4d854f20d53a562aa867892034c4c7f88d57043624041014b73816e22da59fc5510e7e08f2594d1671eae191e323917695ab2bb456a8abf132208bc58d4ac991720c3a4d9cb3f15922dcc594822f13653a3e6ba82a89d173bcc6ca8e2724323b624c1c983132a0d144c243bd877a2bb2741cab1202a29e2718cb0116392f1e0d584cc857f0afc5e34b878d722e1a6f5ca4f149a24ac51485f52909044605f81109bb340340424d9ba56233520a6c14d122b0c6c042414d829a0f2c6cb476f8ede38a2332c6610dba199448a4d97a12602120a6c14d1b1f0a8c042432f865e11fa0a6c14d124f0c740424755949e29344958a290eaa271a477ca2129390536049808506ea0dcc1ae8fcb03460a040a683bb11de125c827892700ca2eec1f68a211d2923be042835d06ea053424983bb8d2244fa0a6c08501260d740d182810846053482783bb1f8223bc48b43b7807a36da0a6c1a30bae108c042829b237a024c1ba837306ba3f847e5827d1b1e244c34c814d0cba0eec1f6808b07660edc332802f258a4ae410194110a5a11fc72993251e0a4d0c7274d8f8346108c140886b122e18b46b84add963a27ac1a38adc982f16ac60b4d7fa2ea1e6c3454d758d161e6c2354adf93da2c7c1a38ade9ae343a4992867c99bf3b5489b8e2282e705cc66f4c318d8230c22d9c5b31fc5328665085c69abf35d46cd84371ae1352651f89c706862902692c3452639134e35d84d29053015c2b488289a2f273405f893099fb321c77a4c1192ca29fa29bcc11067207cc29b4c9ba4921722568c5c91f722e921e3c13515a106de1e38c9b003a06da67dc63f070533be0f48ff894b319fc52c4ce38346365a657c079042e420c3e446c5927a24c41a2892e866b0cd43624c258e52068c6128ad0925b24b4498417b82f632ba668c07912d9332e76a8edf084e3bb2657c107260132964988921069224f2650cfa1071d299e5388a9722ee299a5a9c1f916a532360f5890703a13206057820298d345dc7c8938498b305640e58007005930e607390ac97df3abc9928e1a969f13945f7406980d2068c4d0c6250ba22cf225ec4bd169e12c425589a097bf410c5ef833a906b0a7c8b04829a072161a397ccf9254d01a603486578e5238b431545b787ba) (ReplayFast.packedGroup 6 0xb9c0b0828104fa17ac257848327ce4e843d584c789961c244ec44af88ce19bc1738163196a056c5e0905102c24e0c50585910796068c1f78475077210a45ef8bef1fba337c7b2818d0bb10ade2d58f17240506960d282b70bce175c0d1872d04ef23ec3528591098d050e14c8143178106960d281a3056e179c2eb88fb0bc20aa42f4828104fa19744898cb911b240a413b81d7072a0f2c2bf82990b0207cc257833f15b2225433e8e168aff15fca6c4277872a278a0d2c1a3056e179c2eb88fb2332068c15b85e70bae23ec2f085e908460a0413e85bb0d464e0c35085830b2232e438983951952124c24484790c920cec0d28b0b112a3a2c7078961202e12b413b41a5828a0e5421183cb1ea2333c56c8b271236453c30c886f0fa2535c0d242b78346268433882b68eab189459e42b7856e199c3aa8a23850222360eb8abd138d1d5615b855b26120aa41b194010b52201424389e2856f0adc31385db0ba218940d18c50815f02bc7ea42b7856e19c6396879316d20a6c3aa8a44856f068c15b861f8baa1794390876a856f0a0413e81a303b61a8c9c185951972480c15b848d0926075c1f28aeb0ce2459460f42b78346076c3518cb9196a2ec4154827d056e1cac85e8f85217600440f58b74856f1a8c2ca92032706076c154828104fa16ec15b8a23111a225430f4a2387961fd468c8f91073210a467842b78d4616549019383196a076c5d881a31e9a05640af8bdb218e0a6451187f5118e2b6423f82b697b72c148bb855517cd28fe51f8a51068a290203ec1d71de6374c7788ee100fa37da162c2c51eb12f462a38bec96a72d4c9e94b7d9e2a369471c923f1e752ca629c8b288e7b07d439e45c38d9a170a488d21f122123e60d188f889972df42654bb99efe31a25c7c0b120b50aee18c82ba96e7041c8a34b3581b643da296c0b30a592c3611b8b0c915b18fc456419189620642594c53117b51cf60f3873c8b871524843448f8862170a161c48f08ca0b0c0814b0b98b24aaa541cb5315052c1663c917695e30ed46074ae983e207e45b942bf85820afa572c395000d0ade7308ebd1d423afc15b8e7a8607026c181475980761d6256dc0e726192b5e76a93251c45240e48181d495a700546764acf82be05640164671859e19c41664abd9ae241ca323c135248a191c165405181ca014255dd1c70d1506960d28aec94eb305c640943494472d4c55e910d00591bae121825b0dd5270626a89c094072c1c572834515b527ee2fa94868f5738e479f8de30f563cb24f1c3ed07ea0194827495f9c7e44dc784492589c63542420ce17226e3a6a359cc79067d19f689b8eb71b8e2dbc72346638bf60aa2320d2710945132e9658ad6845f26245678ae5157608bc58241b7836e37fa23acffd20ce0a620dbcf2b025606da1decdf51dce364c0c48a02836f38dc6f08ae91e6905569d08281036e075c003828102aa06dc18786db04fa4c340d1804f090605647a88f4d1b2e2af4016945d0996394c23a8023077a15e2265cb2905fa0aa4038846726562f021dec0230c821f4c1de430f8aba17a412bcfc703ad06de12b81b7000e055413e828106220c3c36d895f112a29d47c884cb1ae24b6a265ce011bc62e544f1430f800e055413e81a30aba17a42ea839f002e0c3c72f88410a563a5435b82a908fe132c0fc8082861f06dc246429587ae3c5212bc00704ae1b6c0db82e502aa09f4140831106320aa47478285166a123467e81410c9235c478e8961141212c450a8a23124a2f444fd4257800e05542ae85e9073e005c8ff85d5036e0b9414081a30632397c62586b30cf906de0db8007009e346412b427782a22c4a12bc0070aba05547e385d703460a0402781b711f633a41548c4b044e059418f87af02620a5418741b7800e15740aa8fc70bd210fc027827d03460b540ad8d97044e06dc15485fb0996319c13b82571781132e4fa933d053109de822833b139506de7c581030a661af4265879708ca1c3c33181b682ab0a040aa81d7000e15744f4839504fa0554984839915a61b6c14081a302b23d3455e802d05520c7c1268bc082ab001c2ae89e9072a17ac1cc8ad304fa05542468aeb1fde05045dc827705512bae7be889515d50556003827d13d22b4c1ca83990aba17ac36d85bb09064f9c68c83111efa225415484671dd22c040aa4aeb9bea3a0477788a51c452b4e00389e904fa157418c892705520d8c1ca8399261217ac5d888ef07e61e6ca5e8bc102ee3ff255ec1a7016d27964f292069407388c6c98eef19f239324f4c1a3171d279626a84e313d1263e58b8aeb15a6263c1178abc82ab2c7c57881551615257e6e894a51dd23b9c76f8df513d62794258876692b7257c62f8a03095a256a047c063011d0536233916102993e2e0818f7b91ca1e5a7accf4b005939fe73f8ed7807200fc6db4e7f9bda00ec6d74767885a1d9a6b8c9f3294933f67918e391ce23cfc6388e0099f315441bf4ce9802245aa64bc01724d1316687a8488981f040c2344bd79bc638e41968e70971b0d7c1654b7fa3ca388a39fc6330e7d2c9671181c31b6d1cfe39f823a95d3151c6074911834633e448846658dbe1992099c133112901ee01a807a928712244d9847e9237251448d89b712852b9e0e68c5895af2dfc26e8b8c93ef32fc19e49f38382070c6d749b3a5fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x485c7d641b38366097a15ec4b10ec1078e2e08618832f0fdc86841818e2e255c0c0819683bb20f40f090a2830307840ee81e303010a8638a85c12755097e1d8868911aa11a20e7d34b0f9e1d8c4049235022506ce1d886f90e0e498a0bec1cf07e902de1e5809100ca200a013c02707d233d472083bf0122011c15393750aae31bc249402782fa02dc6378027124e3b0474b8bee804f05f40138a4482fb02dc0be8c6f023a363c9b6417d82fa31bc0d18555054e001c2ea8a5a82fb04840138555054e09f405b8c6f02360474297949d03b6428490193090b5202240438007053a176437d8b5302fa32c4402417d841a34340168b890366250a05bc25f0346047414e86fb054615540138c6f054e02dc0be868f0d2a0a843348e912406336ca198bf285431a54347855506220a9c2098ad90c7e0d8485d88df19263a420bec121053a1bec12f82a3004e0a9c13e8311023632d4106938302fa104c56c81390d064f4c64881f1293a0cfca1d417d854e0c4412f8555196a4fbc013812102360b7c1738135054230bc901872102f90a8608e8c6f085102de090825f0346047414e86fb0546009c2aa82a704fa0c4408d934f148a0b641b08b090d064f4c173931903e202dc466425f84be009c15e868305410af614e86fb0622102c013825f0d421cb49a78a450242068c106811b16124f4c0f8806106120af434682e7008e233404882731971102e013825f05b319bc52242a185464d3a12fcc6f023a3dc20d7d2a5061218fc29e417d996a4e0c1068e1314362e22058c8ff274900a62cf8266804f05f4058802918de04742248451004e068c14e86210926122c4024027805202c40be81af023a31bc22884490b5650bc013924d252632e20d7cc6f0242046c5ae417d86ba02140ae835d010a0d842b740b182fa02c41ae808502bb19bc10640b1854602c2059c0b323ca33dc70f8e191b62382470e87f9113902ce7598e791c8e3ab47588e9704bd02c6090811d053a021408d877f02fa00a463782a7081605745c480b1079649342958ac508a211249cf852d0166467440283ac82bb068c08e829d0df60214637804727a60e0c34188b9057a0b647e98cb9196a4e0c2ca84111652175c2dc40b18816068c090811b0efe05f40238029023a160c1538b890a2211e452b8087005a05740d780b10506178c2dd82a1165911e6042842318de2fba205c1a3023a011c637840b050615542eb8bf71216493425184791971102e13e845082fb00a46378121023604740d1840b02fa0d741b091c30adf2b64658417d8efe05f2205c11d249a23845694029823611a4205856f0c062bdc04480871b1e411c6798029122514d65588a6913b214d44484af79b2e046c23482a7166d2bd698a8896954f10c4a3f49d593aa27645588aa308ee26724eac9d509ca13645538477155927564ea89dd08ee2d3a56ac0352341263e2ef80068cdb19b41724987841202fc0e24509930e2be457e8af70a122bd22e5c2a70b9608bc56a84d5131d2c2e0278b02960f068c5674b038ab20e7a580c721170a2e1c9d249e59f3e001a4d2c55d000d15de2bb8fe682ff36ac7a183d71e3501b6036817e930b0f5c6ed45cb854e27941538ad5172a261455b82132915105e1cc84168a470a9c4d243358c860cd4388451b8a46146c2e54aeb8ad2092a574d3451c512b969478c1080df08cc037802c8d67068c3594ac5965e4aca35ac1a30d6a42224f5c0f523b24b5a1ddcac5077627aa562cb0718e62c0a52dc8fb233528f6a5b93a493ff2e9c5ec91cd173d13166b182990d164b3209fc13f016702cc2628b668aff15fc54349ef8aa23ef24f5c9ef09c62c724f2caef172a2c6a26ec9e509ba481a4dcca3d148526c60d19077206245445d8853c929326e41ef83d31af513c60df84f08f8b080c09c8b8e8e4b2a0454489cf0f8a29fa2bfca8509b2273a26ec57f09ba2c5233ec7250cf921be392886f041e25224d1caaf1526170455849a1926a24ec2e0893c933b137c2728aa8932f290487c8a4c923b1bec4ce491b9f920c049fe486f8e4a19f44d14713932e27fa384c2a5010a46aa35ecee91e7e3cf47498f5f1ce11a760b090da88f7009423d8d688d0b4594342467d842e24720dacb8d036919c65d484cc8217029408546278026007c5784615962612b458e40b7a40602da257c4af1c61176657480828037006c47d8b0e8aff27944f544e78cbe32e2265c6f71de912be8128b0109aa2c621c3cac5070e27721ddc4e109ce27aa1c3c4e3156105660ac86ea854328946a18a5b24ae2d3c30a41cf85420fba0d2c1a5039e0ade2f08ae4839f06940e782a506ea0adc1ae83ba856f06940e782a5000e15741ba829b0b76068c18e82b70baa27e465c83e5201a4a4c6f542b7834a073c152831d06ea0a6c1ae85bb11de1a74340900d1bd5073e0d28281056e073c312808507ea121c337888c839f0adc33382b7034a0aa41b181a3039d0ade0d281550ba2176c0d186270c4a27e20dbc1b71dcd06960d2827d034619bc50585950b220b9c16f8625196a08340b0816302b60adc2eb8395122e23ec13b8ca90d7a0af48cc872d044e0aa45e089b10c750ade0d181a5141616542c8866f196a083425782e702b64e0c31282df0bd60e1c15b44af8baa2d4215bc1a51416189415481a30b2a16443378cb5056e) (ReplayFast.packedGroup 6 0x2e3a4d2c0270125243e2ed89a4857f243c7ba4237846e0afa161c2370585267e0258ae69337152c650498580262bc239fc5510e7d252e0d189f6929315cc4cd441f9792400220cc319285902be20f80af083124264a48e3a920301f41fa48b59452271c4b48a4f149a17d4103909a91271a245284867846a467491d8d2a8e4f29fc39387ef9e5e021e34c80868e4f202c53f86e58cce021a1bbc5910fdd025615282a3129616ec5b18893116a0a043c98b6110ce025450094831fda2d9426b8b5e812b1e4c5b084e51a6e2d945af872706ee1adc0f380950dc922d63c98b610e36085c80e883d10d246ec14d8ac69127001c4d28f9f1f8e219e0eb8abd14011fae08a902b1c191de633585950d45113622684c68e1700d401f8d768e0b14441bd46f787be367a089c21721d6044a371c6e31c76151471446e38a8e154c78246b58d6a1c7438c8b808d6b2d1438a8b468d4f0f446908bc31109137e1ee85450d4d1036217809d20fa10342ce842f04be137c85c4669831a2b5232fcd73130a3792315c4dd1e6513166b1868b272e1312308c70120323e62306c4af0d79148e50f8b8a89b7139445a4307a0ce0c22100c77909c227020aecea51cee362c7228ea304023a7205bc0b70e0a1bf40ae80db05021b8c1af835d1396330a0aecc6302ba0a0405b87050e1609ec1838559041a1abc2cb858f0d1a120c7bb43078dfa0a0405b8d270e1602e466d8b2118824024350804321de0d740428d3f23a627fa0aec6fd0e1e0a0431540b7860e148c0ae80b6860f148c183815d82ba148c26d870b2636043412d835f06ba036c4e5811d090e30d462b8bad0c221e820aec4db0a460d841ae8ad91976121c693935502b9148e16d91c289b71a6426d8027021a349c12d80db090e336c6208043182a1e2c3a785e50a462eaa2f2c55307b61e82291c25b06be0d841ae8ad90f3a19a44e58bac89b70d8c1ae869909b601a415444db8d3202da183c25b04861c3c0ff835d00d214b20aec487120102de059815d20f102ce059811d016d02ce0598093034a0a0c0e681cb17321bf438793b518c502ce13e827b2932121c02380b701160194049948f090e3dc42288f51016e414414182a904d231ec183934f008e022c0328485016502de7a88487008e009c03e821b016e024444981d5205e11447b8806518f62eec18382a3269e2b9205bc55b1ea2011c03e8893043640bc63d830703aa07d404880651e9a121c0d182a309b63f5405b865f15b1136e7a8804700fa224c10d902f18f60c1c0ea81ab03ea4934243942f273e10a49a780b7a17a02dc252c07d034902de7a88047028a02440498065141a009c05b81ab090a129498686670a11135638a871d06990c1618c831b148225a4495868303460d841888305226629346068a4309aa293c3d684ad149252dc88f8b5a89ab25a41888c0d1486165c9bd4305a17a0c645288319149a24ac4b4831b1482068c1888305181a135c5258a4322b61bdc5248a4f095a1eb2182cb9514990b1601e8d06846708cc55884db152508ce26a8a0e82470a4c30640b5854e02d44b640878baa15540d18cb90a661ad203ecd8f010e01f408e80270796386c7248dcb16de3b12090c23302720c14433802c82371fac81840899d8e2ed46e54087853a0224043945f046601f408e8121004e4584351880b29b240a41f684870902242440a84c71d8503de5058a5080fb0a8c0d1807c816b29ec53c8a73042651ea03ec311004e282c18880270d4638b481480f70242047414e8089010e517c08d8ad9161250b46488a1b005a048c2408d1d102a11a42438909144a0a0c7a580b5112a1134263807d149a43e42918b59133e0e542f989af1489048e7b88451148903de1888027141617942f385d70346048c18881210236021c044841315b22c2407b82c504ed03de01380f70d45179613e81230622009c2f28acd0ab61a8a566c1a301120c4408e8027054e480c5a98a0b15b117960d183110baa179439082768247068c14e8311004e0a9c86785270a622b3409185ea959b0a748b0802729b11bde1538acd034a5372180c6f7060206d2481c1a3043a057c56780d112051eee396831b0f752a0e33480b11891263e05c949492af200c91280f49287002c03a814a921704347de45cd821a23240298fbc866f173456582fd1eea0cdc14b887491ab07040a748cd8aa200d411e48bd8ae60f942cc489d804e0fa49c447f98c4a3a523cec3db28a9140e0d2933a87af151c62783d70a051dfe3118c0e8d4f1a9c0048fb68ec3178400342ad98ee40dc156468d88823e22344c9c706922902310c06b0c7518663ce85d98f860d422e5d0ab29ad006e00d93808b73429c810401b803616e492685e901262224a1a827d053a0a042ef830f000e520c2ea85e50b76068c8999053008e224c541816115b2172a091c721117a424200dc5df02460c3c23c8007290617542f281a30e42424436e801b0551048e10d80db1e9a048a187d381061e16e60d2856f81b62382089c113292221ba23dd29508f6340a296c27b17d502c60d180b088f311e433386e91db2263c8cd448b834623fc5ff447988f2036c07390c3034a4e0223cc55903ae121c02793870dd20e7c47081a4861f3e7c187446b80f224d2224c54d1ac91046262846a881715644fa41a783aa069c583425f8076)) (q (ReplayFast.packedGroup 6 0x10268b8847726b910060329226866b02dc11a89a886670aac326814505c90c0610790fa85ff45849a393ee839f08542f980f3039e535a163d13520d228b212bc40925a5075607a867925ad05362898625054e0694049814d03aa095c0a682a7034a177c2f082a5058e2a2c5378a7f150e05ec76983450622295c4798a64858f0a9c049862501e9095e0a682a7034a18940b082a70126075607a8a4282f74d445458a7f09c22a1a0a6c281054e06942ed85e104ad04f67f0930a826704d416a83010e761a6c11a827b0e1e12a419a85b1024604cc9b4804f1972118416381e906da0592099c0b7026a0b54180873b066a048c229827d0d322e1434d870f095209ec099813d02f6079c0f4837307960aa418f810d17fa427468c8011194e4b5c4f5802f029a11748ad81d5089a10047714133826a0b54180873b066a048c34d870f095208d4099852b08c20b1c0f4813c858f02dc2d882c70c821f12163c0b705aa079c1b982a9058e2ff45698278826702dc211827d0d320cd45c2813505aa0c0439d81230d361c3c13d87f51eae0ccc17f87bb05522ff40998dba82f702dc13e8335026a0b54180873b024616c434d870f046a04f40f381e906e60aa45fe8d1915a64b641638cb902f62bca09ec13505aa0c0439d833502461a6c38784a9027a117422f83ef0c8214ac7ab4335816e1a6c16a8875078e1ae419a464185fe0bf493a870c866b02dc16a813506021abc1e3891b066904f605b82d50d361c3c254827b026a0c0439d82350b62048c80582a9063607647ab813d0a562dcc230864116d9075616a813506021a646ea81d50e7702dc3118c2483ab374c34d8db30aa20b5409a870f095235bc01a823d0f161f748e98dcd07c6013c6e783d500b23ef4086816505524ffc1b9813d03a91c3e05b826905260f1a254c0b7004e0214827891506e604f4461446188c2040c02783ee883f0fc425484a30906107a37ec1a51f3d1a9e8df8f7a8c3b1efc3e187990f1208ec11c85170006099a306c03f0f8110965538f27084a3cf21d5c3ab23e516de1e892e487c7156445e437d8a9e1a9a1b1c29721950d86337932082f7013c0258450829b15dc7ed844b13cd04ce300860b0552009c05b86f90e0e1804748860b0c061c0444a81a3055203fc1b0827b01b2033c08f8f9106be0cec09988eb029a0d8c0bd8b73256614ac2ab83e286c302dc305860105521be43838e910e02279c44a81a31aae0cf41b18fdb0aee0d821b1c55911ca0b1c31f8cb486c34b5c1f78b2286bf1874141435d8ce21832121c89502b907fe3658652816f07fc05b91dc83ff02dc91541f5806a0f7c9a140b783fe090c7f880b683db15446a940b7988207fc1b08559016e0d8c1ae837d0552183c5f9907d0f0e216c0f684871f8e34fc21188b11a5907b61218bbd03fe00d45f9907d0f161d6c0f681f51a5a07449148437081a2744688842306be0d8c91d8cc118f90df669c862518c5096e1be809d0e75090e637836083ff31042db836103fe1c3c05b8d050f2e032c86184231f3e096c121835d177a34e4688859d0a5a183c15745b786c202dc06f90c2816f31041b080b707d62ef437e85b7050234e237ec0b70796096c99a810d0b2e318a05bc6fd1a1e16dc05b83cb10322e6c12d8c63021a4d0c6b3933517a5206637e8d0f10311bf614085b686ff15341bf45b78b6e01cc37e8c4a92ff153433446fd8b6e01cc7f8870f0dfa06949da45b786c22ef403e83eb0b6e206603e8c628b6f0694687436186c234cc40c8cdb0b6e310240ccbbd19b60d8440c897f186632ec9098d2690330d8418891dc8ff30a9c034859701250d86620836113be2fca1b0c7f90d322c8466d8361182a1e2c3ee855323262f3a1b0c9df06be0d841b1835d16321894141923b1fb6112c9a78cb08ff3277c66d835f06c20d8c3fc8b27004e2c64312828324763f6c22593250796206464b8c3705be2912593cb2119b62f6460a878b0fba4fc45e747f99642336c4bf87f91a4d25fe1ae80848ff32f649f2878b226e47943ee83cb079a10d45db87f912fd2c8666d92191a4d2c661b1835d004e0aa24efc0b9016e277a58ac0e708a116b62ba85ac9627018c603807d209d1a163428d30961f040c2324b03810a0dcc5d1491f87be247a57ec2a712f52bde1ed8ee6885f10bc7d54acb886a2b2a578c4b11b452b9e6eb81bd1da92b2e36685492109296e26386bc8117014c0454a3d825200e40de91eb22ba054a385c07d011514de0d685368db31b3c0e191f50db20d42336c7990f5218cc598462b8cce28f2019c70b1bda00cc6be40cd819a072c45c8aca89bb17d4146420d834617542aa8a5b050217a42ea8c61041a2c0c00b85551f8e345423c87f90d261c8417185990a561c4424686b708fe31d48b281e90cda3e1452184dd295a18aa106c5e91a2a0d741068ff102a92b967e382e695ab159c1e98588959b212c7e14ac79bca10dc79d4a1f8a9a354a507cf2508563cea506c12b1f8a3422500cf111f2e0b3a4ffc6cd0ca527de9ec8f928d5f1abc62d411b8346046a206c54d0819048e2d881229383152ca24479d806e1e72208c10908210d061af83408d0f1a1c97c498580422612455c07d11551cf60f9873c90df01f487e47278bd21c9a180c7070601045e0338116835b06b4742467d90de141433e413d827a) (ReplayFast.packedGroup 6 0x3072051cc1d05d60f6c62191830faa20343f082c50146155c13f818d0366012c04584fb09ee13e40d18d2319fe32cc238846f025e15cc16d800d0a4218b464c873d080a14f463d93b71a25028e0518d3485d7028c69a8bbf01460de40458cff07d20baa1bccbbf004e34d2175cbbf011645ac0328cfe84ff028c0d9804b011609fc1e583db1a6a33fc5df8065004e023213fcc43034313e427a8ff52305028e9098c4281170e84051827f01160bac1c58c8b03421cd43ea83a7178a0de46a643a789320e2c17584e9011609fc1d08c8b03421cd43ea83910a8a356461384f117a90e2e04580a3058a0e2c1d38d4d090a309a1d3c2eb074e0f344f687e7104213e427a84b2874f0e2c05182c51a8a1214610438b85d6022c1c583cf1ab10e2e175808b079e314c17583cf079a022c0d991830faa1cd41d78cbd18d50bae13f8cdc81170bac1d3842304fe06cc27d84f919ba34a469d854b079a0f44022802707161f5439a808b07510e9e211827f036613ec27b84f9088633746948d13079a0ffc28b851507fa3dcc1d343ff89f613dc27c87e50fe20ea400483fe85d70b1417584270c7a34ec31284eb89d613cc0d188de89d714bc5d884ea89e71b7423044eb91be155c294853c884f0bac05184ea85d7028c69183d1004e09fc0d98cdd1a520f341758d13122242f42138a7487a30f4413f8cdd177e152c4f387350faa2214213c4311a5d0f4613f83d119ce0f545d943d187a20f345e542eb89f613e42a5842705d61f943f083a90faa496a275c1b30502353a216c733058909fe1628733014734a42168cdd058a157c27584f3101e1f8c40887f3036630742788bbf0146110434690dd0796483c69a40a3836634bc27d8d130146484463f827f1a7513ce216863689d710b49e38637183910b627d84f709f234a41e684eb08e211bc002842c89d713ec27c880f10261f8c3ed83a707521454641442d8016146460583a88367331469781b3071228845fa84f709ea070c27984ea83672fd41628cdd090e06cc2118c1d058a13dc27a84811a5e4f2c69141b3836633742168d29058a157c1e591ff177e0f7c69a442d99ba2fd421682c5105a0b142438c1d1a5e34ec0df843709ee13d427582c5103e20aa416c43f0b561894630442d99ba2fd41628487183a344c2168d2e882f3e3490441b38c6e2fd416284f709ea337460e81d71a5e06fc0d98a07280628120d9cbf51a5e06fc16284fb09ee105c0d99403142506ce5fa8d2f037e0b1427b84f90366500c50b4417837e0b142af84fb09ee13e427a8a151176287450c83b1082d207640e8bbe903f20349e38732903b4f54399c4811a4518de162848719b9068690781a117a9126624282c4825f18dc0978f9a879f0f3c50784988a5316a423044f189f213d40c483d5279a068627d84f9034113a601b804117390b166a082c51a7634bc2788cdd086213a4279c82f0fb62f3462144f19a5e0b1469d8d4109e22fd44168c1d0e661b2c27b881d0a4e14a42ac83971a6a310c427842b13ee344c6918fd908ee34a4279881f19fe48345df484f8d9613a441888790ca51cce21184410e6520767c4881d1a6a213c1f38d2909e633fa427cbbf1a6a1b2c40f8d28903b0f2c27d84f909ea43741f28d29177e33fc0c4881c905b34bc1628d3b1a82120c691863127b6203465647338e66344a40fc4f909ea0f7c2598821103e214c4398f6e89e335041628d3b154e348c69786cb105a337442786cb086e13d4278882f10ba20c443c88af1f5d2a9e697843717f529d627b84f909ea4fcc5bb43af89f613e41d7442d813a13ec27b842d278a29d2279c4f909ea0f4c279920e8fe313ec27c87f10fc21f8c3ea8c83075129d627b84f5085a4f22416c4f709ea4fc4219882c909f120c60e47d78a9e526c80f87d70a3e213a510cbf51a5e10cc66e4a0f9f6a483a162cd41141e0a0451082c489db15446a542c584fa06941408d4109da2fd463f8c43198a34bc66e809b0aa20b12276c2811a8213dc27a855d073e3f1c0178cc5157a34bc36784ed188621f43c688329443108c13e8bf518fe310c662803b27ca1e2c3ad91f51a5d283e6a0828104fa04345fa8c7f1886331404d85510182070c69742c58866070c16249ed879e483a4f3c4fb09f201641e883a885d7109c9e742b385d60aca4efca0f1e81246e7b8891b085126a610a8f8e832b01e4107883b107a1db47b0819503c20c022b2c56505f5222e38a888a9327153485b823c928f36fc21a8e5a819b2c6c58b8b1113da2b044a38b1f132605bc1ad8f94816f02dc0664377816e0dda4cfc0b71605048605b8120866f02dc19b4621816e18824ccc0b71601262e05b9152923702dc53a4915816e267a332c0b70cc923ce05b8d9a91df02dc47748eb816e3b6a1e3c0b7078d230e05b8b3a916702dc4594139816e04e245ec0b71e1d21de05b88768b5f02dc2d74875816e2d2240cc0b71f81205e05b8e24900b02dc66a47f5816e31b2035c0b700d51f1605b8ba28f8302dc5cc458d816e16323d7c0b70f5d1c4605b8b7a8e1f02dc5b8470d816e2ce231cc0b70c711abe05b8a208cf302dc4cc4643816e190a320c0b7131504ee05b813a8bb702dc46144a9816e21d224bc0b7102d118605b880488bf02dc3884203816e080a22ec1a50505114e24b907900fa4daa226c3df24bd))) (q (q (ReplayFast.packedGroup 6 0x39fc017808d0c02182c30186070552244c65a8fcb1fc2249c4cf81650352145a046c1a30c4e14a2010c02f011a009c07f8091004201942324091805e0242046c4a5020e0232252d38903462694232449ba50e180c303891288bf2af44e843eb88be40a445986a087cf1a0c15c8b3325820a742d6902884bf1a0c47a41958962065493240d7983601e45438bdd1515032e6e88e231dd64ca4732408f81ae363c049808f090e032c0eb825f072a3bb428c8dd11dd210dc4e840cb823a032c1ca80928197035c024813d217a0c3c4cf81ab02163ba2047c0d70092023c1f580cb010a365c82783730f8a0e540e5921e8197023c1f593dd16260f9c0658e4d1dce388c7758edd1ba20f4c5b743eb9b1e035a047c0d71b1e34741f380cb07d6023c6fa8ee71dd63b741e9853687d70f2c6fa83e701960fac65e853687d70f2c06b825f050637d41f380cb0092388c7778eed114a14dc50f8e8100c63b9417e8ff681af0f9c06586a32742121c6fa8667090240a402481a31dce3a84774818b07d601949ee881501ae25821f5c3e701961a8c2438df51dba3bac77383d30a790f9e24d83e700fa0fac02481a308ca07ac0f987c488cb119463284688937012424d81a318de34746328c088937012424d425f809212947e6825f0937126c048425f8196129468a84231f9a3e7c13e8eeb1dbe388c73285470b4a37447748fad04be1e0c55e87e10906334c772453d9dd6388c76e803f24f514de70a8eea8a5f474c3ef87510f3914a6385809084af4b4c12b8b908a33121c55e44438dba110a28bc29b04f2117228acda507be3cea27bc1a5050213dc3b0839509ef01f46ab82a304fa0a9c5d8852f000e157436d8c3d0d664304a0284c713963ba2278d3d315b113ae55d828f1afd13a60b8918889572324989448b912a210223ed26117dd11ae53f846b12e10c0657c8945157e2c7458d899101e23da48158300884f25045778ab7287a2bb219bc8490cf10ca656c8242858726f425589c2852b061c0c48eca846f04743e042338d962de2116cda5052a3cea085c2331522042c55641ef807e30ea09cc22d206903f6395909d0349029e2638ee8809b029c06d81a3046e0e54026827b014e043416183eb07ca0f2c2ac80cf05460a7414081390906260486086e900a607bc07e947906520cdc6c98e2326663bb219bd3671f0627c2194c10d1b4a38e49998f3c81fb1ba40868f7501fa07c433884c70652109c59643299c963b4471093351b2107be11b85910ab2013411b83eb03460e5413d83e50586029c067829d02720b5414086e9218226046aa86930d3603f443b81f1187a296a09cc1a30232047c15382e505ce0cdc09c802d1bfa03f40f885910d3623cc29e911505a5029e11b8597014e1bf42458236814f08dc1ca81a527420fac194869d02c2120c05580a7099a131c79e8e391b4a3cfc7748f2d0d9a07ba194c329063a0b9a194c329046e0e540b081a504f6034411b859109d20b0c1f5855905520b9c01982850d261a6c43b847d0a9213ac32986cb19f913ae438887b0f321e3411e8e331106384223ece3d1e4e39d46388e04865308dc1ca81a52742068c02685590dda03a405480a70b2230f42638f3f1dd23cf47388f230d9a194c438924105510b0e1948559046e0f941618329046e0f948ba847d28ee27f223ec04d046e0f94194847d0dda05841728141091911f60d191750efe27f2161c04d05ce0b7c161844101561a72194c23707ca156497393ef08820ca437c87070d42068c380870711ca11f432582d5091908de11b84639a0a01342ac93f708c61e5c4a481a309ed08de2788f9f019613ac11b8ee91dda388c6c986cb006a13d67a49296846f3e7c37480cb0ab23e24682804d0436037c13d82370c520a944e5858f0dfd08de2ac840b0b3215c411b831d0e5a13d211bc9cb055208dc29b44fb9dda13e63658ee889ef05dc08144f5a3be0b9a278c55905c5118e9fb846289d73e7c6828f291e8a3cfc71f84eb1b5600d491086d11ddd13ae02680cb093630aa274c2811e8a381c7778e3f0a9a00fc11e878b0ed231bc6d58f390312235479f44db83e6323225ac97d12f617044b844b3842e1faa24cc7a7034111c6275866103b511be14b935e88871b7c22f442da3c6213456a408b8d1e16bc045403d807a00dc0218d6c860f3e741e4857b060d109e77484059e7a1b3479f421b81ce430a034c2a70b2e024c1888068834f068c3128cd681af086c89481a301ae069c0eb43ff854e069445043fd8b060fca181c96b0626294a062c10d060603120fdc01d03f5042e2708aa880cf019c08543db886238e21e8cdab0d9636a21e7c92309b6253c26c8950875f38848f28eb48753153c7d443a78aae19e42cc43919ec64622089c0f102250e2e142832b11b10106020884686f3010489542eb8082512a162c04122bd079602081e484ff01043a241b380821dea0d0c0410de504be020884481471a7c5f386832315022e2ab86390a790106694812f0146010404583db09f213d40c484b510421f6c1c8854b034206cc1408c54811706840458ba08343022c5df80a3025e0f6c0c481a08117022c03287490365022e0458cfe825f022c67f8cdd01460b1409783cb07ce2072097c2c5036634bc2af84fb1f3e1a342168d3b1a263dac90840a3983a18dc16280a3090a) (ReplayFast.packedGroup 6 0x4b6404876312f219bc3948a7906aa0854473823507fe165c249886b091a4f8454e922322f20e5c61e846d154603cc33a8a5d07ee12740f2811508b2458c8c390d9223a15ac1d28099025a01dc39b4235950e25e403c90e7191e0dea10dc66f0e520c446a180691859080e0e780f709c229320e9ca4d155e108c4d1893902c219bc0e98a79042a4e649a58e83062222a46a141d3955e17d451b81d320ea3a0a0e9caaf0bea28dc33781d320ea29a20e9c93914f22abc38c93950f8e1ee40b0930d05ca02e415591b703be46420e7d0bd020503de08190bd0206108c085817f01ed056e10e81ab1fda008c0e940f781ee06ac5088a5081ef24f45588a7d039e2acc0ad80f7040625f45588d3d0962456c545831f113503de558816101ee34f423b866f0919056e1888069165a056c52840f784360c4403480f6843724f4101c2170e3e445a0e7c97d156229f449e81cf0f5a0c441b08a50839f29f45588d3d096211dc8ad868115162cb495481cf154105fe21190c102162224081c10327420e1a081d3f5298a275a069c891104a42fa05bc88f22ae0a2a054c6830cde0c648cc40679322255427289948047068c0e581cd00960584894802300ce036c18f806d0cc61a1c10140a589f63bba046c17f1a16499c2e18c4c80db1ca41408ce319c9019e01181610d260c7c02581cd2252068c0e580b701a2056445c8ac904061cec48382a8804707340b090bd0346072c11b8023014a245403383f312d2293452184b125c101ae9ff808c80cf068c02581cd2252008c4838103014a24540b081f900ce072c11b90bd27fe020c046806b00da120c14086e904360e5413d835c80db52a41f7913080d7192c24183ef1371008e0e681cb0406019c11b9129217a4ffc3968023090601ac9d4806d07e60dec325408d8266191a035d3ff039a072c1018023090642f40b0806705021ba410d83e5281631741ca8559034609ec32386bd207619c425740238e5a4ffc0e681cb0406019c11b912902c242f40d1804b0912076403580d3015602a462e80232752128423b862107de2c3c046857b08b501ae0d1891500d50236311829b158901ae0e681cb046e4b5c1f781611485019e0e681cb046e44a485e81a30096121c242806704064ffc39686670cba19ac34c86911ea60fd42518acf122a01ac13d86990346119407a83f50d22008c11a808d0b02001c3808c670c22111c33042358346244ca5e82348947068c00e80ab015231745e38f8b0046128c26488490fe91a1e06888b880cf07340e58237090e068c052891525ae0fbc025912911ba241c0818067090a42f49ff872d0d321a447a982350b0209ec380802301ce198680c8746846b1a4433581a31032244c11a85af09a6008c22387468c9738dc7738da31e663ce4795842b806a3d3a201c42b08050e361c682e485f71cdc17d463d8366210a31bc6c10fd918b62a68fa68c4f068c315457b802a15ea07fc6c101fd182e2cb89a483f7004c0fd41238c46048a2edc01f130916d6025873c86ef16541bb45b18796255a209c311082516b61e589ea8b4b068c58242778ef209da11ac235131514c655e891b13a1140648c80bf12a5117e84a934c861f1c5c977430b92f624ec03c8a8885c34ef452142c1907e4422139c5db0a5108ce0d482b91eb508be85e89d082b71a0c3378a6c80e3029c187822f148a19bc02690dd07324e8454185910b2e0f9416082e1091a502c0b0815b00e23b047618ec71d723afc1198ec880e30514a0581a327062a0c03886b5269e2a4c341827305721eac9b3895d1b260634773427393a20c24957830b049a410c40a9367098e117c28040718a724e0c541872d0f760a6c7ef914503ce07a40f5807122a2133c01682d3098e09cc35e42e1845e2914337804d09060962160c30f045e2914337804d03464e0c2ac8cb904ee23ec39682c10906192417042c18c5a1234325868702c20b049a793671c2e37144d68eaa89a714c42d784d284671254119445f9e6643e45a68b76878b437412b430f845e1564187866f15c90c3e11790dd1616095c4c4422f85b21a8a053c0a7054e0694117425983ae117a117c55d1f123f1c053814d08bd029e13e855d0b760a0405381a51f8e0e7c009822f176217ac36d85a9061e0aa423383c504b224d454a8a71151a534482a8c3114890f16a5e81f3026e24d454a8a71151a0cfc9b394d0861f029c0d285bb053602548068935152a28c454982170d2e12c44b8422f861e274405381a50aba3f1c1408abc814f0a040d1827d0aba0434151829d014e47fc7e38d57245e08bc818820d26ce032a117c55d073e004c8ff90a126122ec436d82290d6630f41e29367189a1c92053c3cb0e4e157436d807d1aae2ec461e85eb0b521acc0ed9309262604342dd80fd0b4a1abc230822f0d060c3415f836126ce029a117c3ad045d169682a80ca8af700940548bc08ae315442a68f448a9f1704445413d823a04f229ece4f261e3be229bc1712101146612e94ce8a032d0c2808b408a2f3dc49018428894b2b8c57d8af515710ede2d885b509510c0e32e833484e30c0c531410784d20a0a07fc271067500f601e80430076375a048c9271415023633f858f117d00f61db8e28804300f43fb803d004235f201ec021006a00ec6b9402f807a30a46bc80311b690086010807d0346)) (q (ReplayFast.packedGroup 6 0x175c2ae80b500ce03ec00c81a306220aa41ba836513fa27e452684870e362af44a9819512410d960eb830f890e27e2106c0fb0b762a1c4998a2f0bd217d4545948709ae0aa46ad908d150905ee543893315021c6c4c6414d9e7608b463b8f1481bb27744a9892113b21b240ca40b5921e00640338311034a024c0a6828104fa17842ef80b5014e3f1c55e80f7012636946f18ccd0a0102d615280cb016a3e4426389b502f5032e7118ed5144e4cdc99240b5854a272a033c6250032069434c8155063a4cf4254800718de2794357806706421ae4a4e842304fa0b846b98da51b2635f46d58d8500761b62033c019034a1a640aa831d0d36001c6378e950a061abc05a949d066e423452182e11b72368c6d28add0962019a05ac019034a083400340198032021c1518085054e001c4f28d57235217a421f8423218209f408680b50196224c4e5833917ae0b544f98254816b021c15190c100320214153800713ca355c8d48a25053a4c4c21f890f062216ec2c18e951a364ee497380fb1d9e0dec30b80b48033021c1538007003208348504019810e243c1538007073e00641b282a7010e279448780071f8e0a8c042839f003203746a38d57053a004c13e8bb11fca2064359830e81bb021c48782a7000e0e7c00c801307c629649bd80dc861f272c62683bc86171c84405933b267a19fc27986a08053170430c802885b301f48054259a1aa2742117c3d11b4908766c98eeb03df0f7c77341678e5a059a0b7c72d0ed5041e312847081c3494c44240b181c2011405880271fc242f407440e1804e3f840b789a507d202c48068027055245d4083806308de14a4070841d08361afc395887481c3096486e8fdb01c1041e12c80b121ba07bc7ed8107045d07be4d283e90162403401382a922ea52e47bf94d2820f06e40b780b1201a009c154825921ba3f6c0838ea1201a33bc2884107820e4d9a0b7cdd9016309640b780450162437416c889d027a087411b8bbb03962ba45aa8ccb084a3c0c77e81ef1e0d0b66013816f055209ec0d18fcb010a0b060e98d6a82df05bc12cc027034a4374003825882df43747b880b185b205bc2948061004e024c44e81a5010602c45478f371e723b9c3668a96857703cc2f984b284b339aca4e933b08e21c8433f86a081c3009c04983cb12e2011c86e90ff01c2304c0c593251bd9038601380e1012505be023804504b103861e58c6f1fb9034607080d1057503ee0b78a7b01f60e944ed40fb872e2acc9d08aaf221220f47b0816f14f61cb407d893b042e23b447481a3149e17e418e829b14d63f7c51c81e701e2454408a82770615065e05c819682df05bc16089db01ce0dda160c39715664e8486a8aae83a7181465a8609122505be1cb8ab301f624ec9d08aaf042e2a54187883d10863d843e8816f13b602fc0e9889114f5074e07d893b0536524c51c416f874a29ec07d893b27422abc10b839715662a54187883d1ec20e348888a39034625ec1608a4f02c20f9c555816f03a62f240bb8083077209421f3c66f02c20b9483a930d232e12340268c2324090e3605c8377a61a293a160d3a101f62a24557837712f5074e25c80fb12764e845578217072e2acc54a830f106e20045278161200225ec0b793f903a6020a0b7c66f01f624ec9d08aaf042e0e5c5598a95061e20ec3d98aa5071a05bc16083c514150e969d68a4e872f0e5c2f49380872f2a5407b80fb17f2024c1858da486ef024c1858af086cb175472f41d38742074c54f40fb872e430457e8aaf06ca03ec76084ad154a1a048cd837686cb0d9457e831124ae293c341931906ef0ddc5594397854629ea1bbc377010e0e5c07b84e5152a30e44ed439786ca43e45ca834524ae293c1f38a6a86ef0d9454484b11d82495c52783e71a4a29aa160c311063219bc52f82e50cf6443a07dc37706224304557907f0f9e0e5c8608aaf010e0d9404281a301f618ac4ed82c115650e5e5578a95070f03dc5ca4377a1822a2457e8aaf09620c449d88aae86bb082c26c8c9e86ab41f46278f40865f3fcc4c7828a856f2a2c53289cf065e29ba00ec013003a093447a4235810e069206ec2a703b62ec4043855d0db60e7c4a69280810f021c43780dc82ff0eb416640dd856e01f41538235090e0a046a381a3014e021c1f98665280205fc06e8ee8846b021c11a86a2856f021c48042358fde13da06ec2810546355c8a889ca810f037404380dd054e0adc47740dd81ba068c37c85a704ed086e2788bee81bb03742eb85ab045215bc10d86e50b7603f42c182a70776291a06ec1a301ba164448940dd80fa1b94153949d01be355c06e829d0546086c2aa83cb04fa4aac008823521960e5419c84130915086e10d85d503460dda10dc2810346086c2eb84e70436175c2aa82df046b0e5445584890ae64a6210dc07d01fa238414e8d570aaa09f415385eb2612480c0ed89b10b52134423084c705ce0b7c1d68135083211fc3d5420983124b3a101c6a71fa90446a44811083a70fe422b41cf9c7a4c94783416791f61a92081c209017e153a07bc103003604b48068103025a03dc2708423021606ac5088a4c825b03dc270817f0346040c21181cf021624e40d581d30406058410d812d1d064c34361929a825b25e40b38a790e32085444387cb0f9e206c3d9812c82cf059c0b7918f1545) (ReplayFast.packedGroup 6 0x25841e78523136e1d9454c408b8d2a1a3c34c80890346164413b85af0cce08d47ef81e70f2652642ab808b187a440c263408b81aa042434c80890546068ca4c87930d2a3f7c0f38591046a0c0c33382770d1e16bc8a891ef011602bc73e8ed11cc60c8c51e8adf156a2ebc49f40af8d323a82045c6990aae2b747538c3d202d022606a82a902121a3c34a86990aae022405790c101160b8c2cc83a70a5615cc35480e50b76110c4ba8889144a1934337917f15b222540aa8ec081cb155c06a810905520224057808b0b3215cc34a80271eea1a640728107066e22243378481115a0ca2083c68f0d32466a072c0af01aa0aa406f84508117037c0d180270d2a164411a839508960fbc2bb808a815f02240d180d50552009c0848f750d3202bc07288ff020e0f94337848123de2b642b78242820f035415480e5015e068c34a85910e02022c47f808902123dd45f88235004e043434c8ec11b1a19bc4b2812281cb1a3c34c919b0d320354154802701ca363476080af046a0f2c04481091eea19bc08384871be606244c18e451d520dfc70b410781aa04247ba82a9011202bc072866f0d32009c6c68ec1046a043408381239406391474d85e51c2d041e23080270d320fbc2bb896481cb04245f840af82122fc434a83a70212035415480890aae16640578f750cde009c2b986991b1a050c76086b7020e1a3c4568579218245fc0ae8ea9092212042618be2815f1a3c34a869923360cda044c1a301aa0aa401381090d1e1a5434c855702460b8c2cc83a71cd614ac7e485730d521ae43378ad91b1a039408381430112068c057896515e5022608386990aae430c03880af0111050e34c8ec107aa3ae2072cec1021a108c06f80e524c20f5424384811d76372474e82f71be5039686080df1d82050c041940b03e207a424281d11646120407241438c9a037425e8143166a2824591836a8287051428441238346035415481090aae164465f82c908c2048c33792e882470cec19e827b0246079c16c410981aa1a3c34a86990aae4a9408483cb0b224abc31f833519721c3c2d7866f02b20aa401390c1129a05d465f915122ee3e440f893d31fca0a0c02980df0cce224c263814282eb22f415f81750619056634786990d2a0564a5f830c82b31a3c34a8699057e3f7c0f3915082870dd46ca41098d1e1a642ab89f5061a05d40bc81e9134a1a5495280d51fbe12ac15440e59706290a06ac68f0d32155c0a1810901aa27d41c1830d03f20a64134837681ab155c34c814302121184347801d050a0cac2c88365035e1d2414d80d504aa1aec0728487274219bc12b89831dd2080452640e58aae1a640a180e502130e2c14b8cfa81cb050c0d786990d1e0074142832b0b220564072866f08c21a6412a874925fe05f2072c1090f2d035634c868f003a0a6c14e8591050a0cac34a80e501ce035447a802d022e2c242878226835f050c3478699046a06bc18482970b1a0a0a0d7c2350c7e0cd41414159850a0cac34786950d32155c04585af052e06ba0a1c28506561a6415b8143197e074c2304143856e16442ab814326ea45d40ac868f0d2a1a6409183ea82b31a6414e8fcb050a0cac160845c8287155c347828506560adc2c88365053a1a5414d8143052e163431d88c708c218e400f86bb05a611fc31d879b0d320f2c3378ad91d8236340ac8df30312260c7518e9d08e639da0acc01102b211720a1c2b70d3208d414d85570d1e0a14195859106ca1a5433783031226074c56c91ef0d1652f42d78ec11b1a07e41cb8475074a050c4838242828708d414d8df3028606241cc805112e2260c74f43a589020fba1cbc68f0d32020c25383e5090a2594223825712e10ade34c829b0aae16644fa82e3056e09a414c81eb03f231d45f887051d810ade34c855713ea0adc1bbc66f11590ade34c89a50536155c34a89f50d1e0ddc8cd8699134a363414d85570b3215cc14e82b705ba0b8215bc145090e49841cb907b13961fa407b82b6872f11f41c6c0f726a10dde2ab869914ae104c16e848703a90dd67538ef31dee25fc71343658cb60e2c24b430f854a0212034c0691e3d0b167aa8da8858736640c38df8834f188c0d381a311fa118212accbf205108b61899194822b03c441f87632312063408a41dd89c652320c8c2170f9207740c8420d8e2e13848b941b7858a1f1a0d2c21309624cba0aac4bd0daa03764df82c316d60f8205acf051c9e331c6cc40679bda36bc70193291be1001e9d08006803335cc0e18da4800f001c00c81a51b2d001e06e8155016a019c00c81a513ca001c24380a709022af40eb80f7036e14544e7415581ba02d407d80190b76001c053815501ee0a6c4fe8a4d145227ec495417b924224e4272893c81bb02d407d8019062216ec11a837701ba2a1c499820d1502085c2f9829b269629ba06ec06702f61d84222865f045a175c2f4855d0032068c1888c4d038609541ba836501b909562f4843f016a00640aa8255090e0e020bdc3a1046a02d400c85bb01f60ddc0bd85bb003202d403380fb0742175c2f48761088a15740d1838d074a0aa41ba8365072e0c3c55e43a58bd2111405a80fb074200642dd829b02aa121c55e81d7072f2774490871513190e361bb8019126e2a7405a80fb0e360c440ca897286ef08d43b08445087e02d400c8467041a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a7400d80060a0478340039c52167c00b802d001a366476a8519023a027c78480891e0a50e430e87830f32099c00180971e061b444c98351084606e4985409f8b3e1534366809f0f32099c0018097047a1e243c387c310b60d447d981b90846436a04fc6cd0f7e215c1a88fb30372108c09e400f8c6632143369112801b3b547148017006a15340988eaf047a1e0c3cc90230286167c13185f504ce027c04b800f00121e243e187a90f1e1cd4016814b1bae012c66c84d5001a3a2409a813302a6147c1258e4f26ee0a340378ff307563be20a9ce29006a153411e878910961e0c3c7804b04561e040a98f0501123f0c784415395d6159c727806f1df104ce1748f5302650036133809f001a00241318b3105620acc176863509320a32099ce29006a153411e8789109604cc78441319c5200d4016859f0a9a3b5409882d505b608f47448f090cda1e0a098c02d1c5200d400b859f0a9a054c78480891e0a313c3c187990f1e098c14281311c9e1e441748f531d122fa42428efe82a700b40a58dd71daa008c0258e29006a167c43e87830cda3464744414b9c5200d400b91e90f321e0c6278f05011221f478441439c5200d42cf844902833b543688f02805b005c2cf8e290a9a37e401f802d02823abc161823d0f061e64133800d23c105066fc81411e0a00b46cc8e29189e1e2c3a780170b3e1e0c3cc82670012247c78041418622005c2cf8e290a9a160c0448f0910fe1e0c3c487870f321f0c42d82631daa1b349e1860d069a17d40dd9122805b38a46fc803f002e167c2a6802d06223b5411e87830f161e243c387990ed21f0c42d826704c6003414281410b06022437d8f091c9e1b349e1924302a60a241a682072245050600b8e29007e153411e87830f3247a46eb80450282019429441419c5200fc084402d9c5237e401f80170b3e1534757823d0f061e648f482671bae00240068097005a02247828ed51bf205547148df9007e08f43c487c30f061e3c0a5834b02860c4c5758e4e805b068c0228e291bf200fc11e87830f521e3c784815924023bfc7448141005a0194031853d05d20b9c0ec41599c523c240f68df882a3018c29441338d9a194c78440179c52005c7848ba50f0e216c2cf8ed51f66007e07b8f02802f04cc1908e290a9a022463d863f1e0a37e401f81511d5e0b5c83182d1059a393c00b801f05d208f43c1878f0f2214a46cc415182660c8463d8df91daa05440aac1c11e050546099832118f637e40448f051c521d7c3c587690622053e0a78c131e01050e65e82c282673a241918ed482633c240448f051c52458491f8ef88053026c014879e8247026c8aa91da822b24c46688a6e82133be4782880324f5041e8528807210103760cc92a1056902b658d83d9060100be01780890042124a017c089005e0c7416f8135015a09ec3dd831d054a022416f80dd0a561cb47ef81e705a603e69c1833e81bb1cb47ef81e7034609dc29c91510f760b4a056c089005e0c74152872d1fbe079c16f8135044251f401081a30f764e0c65a8e130e1a19e432191510a0632e404980ad06f6368c7c0846a815b0224017831d0e5a3f7c0f382df026a32d43dd870d22a2068c3218cb928fa00842118e1306f61082035cd931afa36ac2e18da8805f00bca4c879305460084152829b20f202b406e806a815b16ec28182350ae6290ca5488b480d700bc3968fdf03d25264008829b21964f4c15182a51c261e4c01081a3050601ac08480f9015a266407d88c5145224ac52683bb0a6d01ae83c801120b209dc2d68a42805f0084003806b0536041c141802f162a04268208fdb148900be00382a300d60084806829b020e0a0c1db8ad320f209e401793fd191211442638e931c72473479f4107804603764d992a6815b459c1e3836327a501ae09a806b254e001c099828280430a9401080070159008614d80ad06363dd434c86e9063a40340108c6f0546160c07d8969145229345288107250a17d4258916f0ea60ef2066c2e704ae25a2056c021011202b4152872d0ab2068c3b58e6b072a0f144b440ad81120b9c010c04f054602b418e80210b6a008c00881650e5e04c41ca846305360dcc38840ada01a1cb42ac81a31fbe0a940f381eb01120a6c1f18cb50f764e0c3b585391cd6454423483ad0906133c1ca845a804340340278c6f0546160c0038699063a1ba41418483076e04cc152829b06e60db41f187af0022502c0f98291015a219c4a5802101ba041c06640dd8dd2037417081511b0236248e68dac820f28a4495943d149903960f287a509b903562e084e1212d02be1358bc08113022434c87f8811703c444c89a9065e1f1a044c08b01121a643c9866f1499022e2c1855701aa1a6404487930d2a3f7c10281eb011614ac2cc857303d231d40d180fb06f64cbc7ea8ece811702bc045869501121a647ef81eb040a1e4c06a94990546068c3478583020e09dc2d780e501f604540c68108822b3b3c706916f10da05ec08a82bb14650426767932e81cb180c3cb40af8cde25a2045c66f0d320224151808b134a0b846c6408b8d323b0434a80891fbe07ac0f481e70f260354a4c82a3034604247ba868f0aae160c2c882350606197433382770b5e45448f7808b1be641e4243848500220a0c4b284d3094e02e439782030792057456e83af0a0e) (ReplayFast.packedGroup 6 0x7c0bc878b0e9e01fc00080570312395a00fc07d053a002c8b08143054e0f8c0ba80eb00660f2c6d393431b05002e0ba807d01d600cc14e8087021a002c6d48d7320fa1e2c3ad8f871b49002e04383cb021a007c2b8823d1f7a2f843c1800b00a6016472881870f523ae478d825305fa0ba44d58e8c803f01f400f4179847a0d54561417581d6021c0868e3d1b6e37b40ba874d0eae3e1c71c417580fa35f41e5810d0002052e0c48e36828701f40758033010e0f2c08680030296050c1c787df0eba05946db8ded018e06f4711416587f6000a0a1c003010e0f2c0b240eb810e0f2c07580030286059689b912e8287050c04380eb029600f400183cb071e073c99287db0fb236dc71f884b10b62b2c711414380fa03ac04483f481d701f40438389011a0a0c010825d090e0e24046810914a20e24084808d0546355c8d389cb01d60b5415c8483165a050a075cd57234e277415380fb053a28ec2fa82a314fa1c744be821105be4ff41888aad06e21f3c3e3883f1fe60d741458ab101d6088a0aec3892012152c2a280891e8105660448de882ab103c0154153965a0d14138415189724dcc5a784d913b9052e80480891c5505068bd868301124662099c079032104264f4804e804308d4010408f8a823de422440218c4e008477583cb011e364c71180351dda48c428e899301ee3ba2010ceed1c4615340478d930796160c1f2859700423b9c76e8059121629f407d893d055219a48ba913d154102360278003046a0234243814f09f23bba046ceed090e053a027c003000b121c046800508462c2c3514005800a121c027810902663ba46e886cb1f3e3bb2099c14f0d9e3e7c6f14109809e001424380b902121b3c24187aa8213121c04784830265013e00284871dde3cfc0a78f9f014e37a421f81c31e5202743ac8e3e800b121c02781090aba3e7c1cf8483084610fc0a08eef1e7e37a47988f29038612ec277882b106607dc3ae8005289d050604684870d460424027855d073e10fc21184831f3e31bc329887910f620c43c68141119a4f946b941419c6a38e47198b2520b9042624386e90212052c7734109890e02340a8810918de120c0a04151890e1ba40a5d3a10295042624386a2811b4e840038487011a269424193810212192c7778eed1dd21b2c0a5408da742001c0468487208a4e94084808f1b26388c7738eeb03ea3932084c1090296053e3a9840482972ac454584b112f9042679c8e371e6e053c799408d8212120c2be8d63000e121c3748b130296102c4b18b7d0ea603dc0468a8a829f03dc2e1414b854e0424003848719ca163c14f8f751fca355418280108287363470d8ec91d7e10ac76141419e723ccc7958da3085638da099cd931c463bbc772863109f9042624386a3196a4e0c205829f0e522bfa05ac5411c79027e30a899480b708bc329401f81120fca00bc06d050500260248150800702d40068f07002e1b8c78280031cd238a413d8ed51bae41f43c1878b0f121e3c3ad87c3003e0a14147809f01f6393c03986130ad2092412380090016014c02d802d1bf22b9ca13864f192a17041168352805b011c294401f803e000c734827b001a114471480031cd209ec6eb8ed5002e3c14084802d200d04260018e6902123bf491d8321194600347838e2904f6375c83e878710b63b5411581330b92146c0a081c3152e28c4122853715250506086800d1e0e38a40018e6904f6375c83e87890f863b5405a937d069d04ce00681411e0d04260068f071c52000c734827b1bae1034781409f802e000c04f8e68816b38a400b8f05016a366430786e3000639a462783d70f0a3be439c93eb1c9e03d4a1140b58c1e000c734810915c209ec05a41098c1e000c734827b016a09bc00680170212000c734827b007a38a400b8f05047e1e1439c860f1bae00341538f070dc6509428e813199d6161a084c4230e523d1a05ac00d1e0e3bf42ce8e291bae3f6ca12409f850a0a3c05a401781123c2471480031cd209f413d8ed51e0e375c01e86cd167e14847b890b8801b000c13e8e6880073b54714800d1e12005c36380031e0a3d24a1c4003802e00340018f071e0600bc84486b901ee11e42f49366802f000c78380170502375a00bce29001a3c242a880031e0e001c7578cd90076026c9f287830f161e243c287990eb6212c3db8739013e3c2c81182610a3a14842d085a3002e3c1432885850e2a1b3c1bc861b10da21943ff8ff3087203244408349111e0bc418a40179c52003478493e50f061e6404f8f0b0b36005c3c5875b0076000c78381312939027e00b80fb06463a241938321002e38a40068f0927ca1e243db884b0f061e6404d855100063c1c0038eaf19b2027c0ed817f05d20c5408485f50bde0992084c367068a0de43178650813f38a40068f0927ca1e24425878b0eb6026c01d842301920d1c32940179c52003478493e50f0a1ce401d855100063c1c30786251e0a04242c28569106a393a006ce2901123c1437194390f061e143cc8739001a375c00b8f0b0a3a027c3078584813f000c7838e29001a375c00b809f01123c14a1c87830f323c2c2cd803d0f161d6c2ad85eb0263108c8fa8f02813f38a40448f0528721e243e186c706a200b60e18f02802f003471480891e0a50e43c5876906420c8c7448c7b1bf22b9c6fc80031e0e)) (q (ReplayFast.packedGroup 6 0x22400082a7000600d47b880f71d2a400c07540358012002c7b68003001e022408680351b6e38e471f83a90fbe1d7459280c6801f0024039800b053a0a8c00082a7021a003c00186e30072379471d8f3b086645b40e180ca80731b8c00183dd01f629bc517871d007236dc71c8f0d09bd00e600183dd25461e8499280551ee216ec3d14035a3ca000a00cc3df1c6d003e004800b07120004027810d001e001c00c80351bc638e4700835524da1e2c78a874f27d2396402b891f1e6500d6000800900e6002c1c4800f009e001c00c80f71a8e4c4c08690c1006a38dc6f091591bfd00d61bd83df0106517424f91710afd006679d8f4101ee011a007c009001600041c4804f00e6351c55e825712a5002e007807f0015003e06f800900e60004086800f00323bac93685471dba4fa4726821d0f410066861800324323b9a007c1a301be036c00480010546046408f827b0502003c62785470f12212c00c8b2b190e173435c834080330f741ef8003235a3ce44ff8f36801f0a9c07d829d01b6000400789cf138a254c2fa81a521822762007c2a701f60a0413d82a3053a002401a80df0002003c2f685f50bde3b3c5168229068628ac11c835f0f0639ac3cc82631ce5003e14082a3053a003c5168349068628ec5158c471451003e15380fb00163e8c151800f218229e2007c2a701f6002c07b828104f60a8c0048035019e036c06c810d0692225c105823910da448c3c587730e9e068c007889313962cb445c877c801f003c08d90572062014c06e818700f5003e9bf8d488017037c06d8001054e274414e82a3050228c407d8a7f14e217d4005936706922a5c6238a448017037c06d89d1001207bc60040098002002c001800f00123e7c06f91ad003201aa004c00f00160004027810d001235dc6b980391afa401c02ec1bd1b2500e600582a7001203ec6b98001009e35dc14e82a3001e000c0868da7081602241f185591a364da46c18dab1b3a158c9f7805d1d9e35f4013c0390aa22e5c286925d22da446c0de8c0114e50026007800b0002013c001810d004e0064004800704fa10fc033806300c237941968e7280c300040058003009e003c0048019000e10fc013810d04fa019c0318e7f00c208fa031cdb71c7238cc70d8e3703161d9a030c00b004e003c000804f0006002413e8019087e001c73f87830f161f843ad80c51bc637746e0920b0976377c24086a28013009c005800f0002013c08680091bce38f47a08e05200e06fc79e4009804e002c0078001009e043402380091bc6019471c40098002002c00180270092018c1518d97001214a40308e1a80c70004005804f001e009c023810d00c636bc032cabd200d018e000800b009e003c01380470002013c0018e7f047e1e2c3ad810d1f0e009c02482a31b2e00242948dcb00c3018450584f0808f04346f28e3b1e761c0c7014019801e002c00180011b2e01c2007c00b0002013c0018423001e39fc00c90dd1a2a47fc29f855f00b608f43c4878510961ce403180651e763cfc023865480cb10dc0ff8de880c7000400184231a2a03dc79e405b9b6e38f421b8e3880b3347471740478ca6170460c401981ee3692007c00b00060004211804f1f3e3e248d6853f023a00cc6be8dab047a1e24425805a8017002c007811d071210a4000924d1b2e0a742118019008e16ac65593650846009c153912708460a9c2938607102e2ec2023c389225e251c60a87850e720e24013943723463e0200cc0631fca0bfc91640118ede38da007c00b001e009c0008d970d45003e00580011b2e0a8c0138389001e011c29480b300ca00444018673190e2b5a007c11d004e04345bf91e51b6e38ec6f681bd018e1d743ef906c8017002c6be80891b4e484c6d1400b80160e240078fd723ca35f2007c00b1ae635f42a9810d04fa36146c9809b00320302005c2811afa36a46d5822f008613d2000c07d001600046d383f327d2360c2b48d7d07962f42000c07d010e002c6d4800104f636142cf8d7d0a9a364c0d180cf01b202246d5800f1b0e01641f2804d0d0a368c2e98d9d149212546d0405980fa002c0b28d7c8017000406780d900160a7408c811f04f6068c02c813b1192068c043800302ba00dc03e83cb021a0fbc1fa891d074219041da83b9011204fc08487a1003e34049924109800638f47118e3f15d209d202cc0870016000c0ae829d00fa0fbc1fa891d074202240848e3d1c6a38dc7118e0b1c7e28342978ded00b2386a084c087079604343d0801f1caa393472e86cd0b9d03ae0868e390b6e3c5202cc00b000600dc00080db01b2021c1e58119023e1ebc16d82d512be44dc71e8e230eee1b34766400b853a000406780d9001601646f683890002037c243808d02122a5c03fc0f71c71016600080d9019e002c02c814b054e03ec00080df01b6021c4b88967096a03dc2fa82a3228628944bc916f0b0607f44b44059810e38f2005c3cb021a002c7dd807d010e0f2c086805300b2015c03f801f0412395a005c38900fa021c1e5810d00161e847de805300fe37bc5868487011a390c39f8e5c80ff458486583f2803f3c648b08e5a801715c42a684871c09000603e80870796043414e80eb02ea00047028d770a9a1e847de8def00b245846fd400182ea050c03e80eb00660a7404383cb054e043400583e322c2) (ReplayFast.packedGroup 6 0x9ec030803d007608f43c3885b00323c9491d83210f121f0c775804f1c0606f41a886d11e7500ce0a780a4803f02e4a464019809200447a0860f07ee277c7d54011853e00cc01e801f003210dc02c8da5006600f4008804900c63eb43c287390c1e00fc1ef803700b601f201bc58300b200da01fc0110066160c035801e80330044019803d0092018c00c8fad0f0a1ce43c3885b00b2007c30794251f4e14746c2858707be39ba019c0190022007c307803f0066108c02180451be2269c6bb4045808600cc21185830032004400f860f00a60e2403640438066108c02180110b060a9c0298389008a4c92029c011003e183c0468ad0808700cc211803f0032004400f860f1be2167c6014033807e160c152804900323274019813d22ee010c6fa86e720aa04b47004043839a072c11b4033803200fc02185830092004400f80630c1e00cc0328389182a01b43c284310e72508c0298e588067004402480630c1e00cc6bb823d07ae1e146fd8739106a508c6f74065800601242438ce4808700441e580650086013c01940658022007c307806500f6000a032c011003e160c024860f071201b41ee82c4807f160c032803f01ea00fc00191370021014e8b0814c807f01240318011007e08f43c287390c1e007c0328019054a1e1c42d80530846162c03dc583079646b410e800b1b560f7c79c40538b0601243738011003e018c64e82a70c1e014c31686ed0882299c73240658092018c008803f047a1e1439c82a70c1e01ec68e8065026101ee2c18011054e000c89b8045808a0f2c9c4880280db30543c3885b264a18b494540539f5618b4736401984f6004400f80490b06018c307803d00b23eb43c3878510b61ce421780190b0e14742b185c70846014c036806b1b3d01b67bf8601106a045c2344053803e004401e80490b06018c7d6860f0f0a1ce402c942300d6360a00cc011007a0184024858300c6007c7d687850e721e243e180590c1e0f2c027801915c20c8410e8037106a014c1ef8d8300b715a42c24053a07a0d443688f32806f014c97040198022183c0248063003e00f47d6878710b610bc02c86f71e41004602c8d7d0032012414f80630c1e00dc428885b187e0044024801f0c1e016c2e4403798ee508c71791611c1500462c1803700da0044484406d80da000c68e80191af901b61e585830712347c200927c806f160c01b8d7d054a0124670807f010a386a01bce37006e37b4039803303120124031860f00f6382c41a82ad1c5d00de00f858304f638442cf82a500920a7c05c806319c20a9c307803707121b9c0468a7d127a28ec2e2911100fe2164a3282f4806f007c13d8e110b3e183c001803707b6266a00fc0491c7a151c024860f1e6e01b401e829f00b200ec6d483df047e0f5c00f878480430234010406d8b0601b203fc5830622357203dc3df031220a2035c03d0c1e41f43c287390a9a161c28e94250f161d3c030807b011a00ec035807f259e020405f894280ff183c63b9423053e0624789807da2c2395a033c067007901ee01e907d0f0a1ce43c3885b0076023c56385c880d700f483e87850e72153402c829f0c1e35dc70183d7284637ec8b08dee80cf0124670860f27c61ca42ff85fd20fa1e1439c858b0346527c4898f42803f519400f406187120164024803d226e479421a8ca680b3182c1878060802338dc00883d300b101962b190cf1209018e2a380b480c3012432b4057926243e449c403d9b6e015c01e80631bc100f60ac80610092379c3078057071200f46db8dd10017090400587890a422b32030c06100ae37846db92191ae501866f08db700ae0184031d2131bc901866db80570dc202c202bcdd71bc201946d780571bd236dc2a8887f0f0a1ce4031818b0312372c6b98c6f00c2379456a8dda80c7018c6f380651b5e015c6f48db710fe1e2442586530d96378a031c0651b5e015c6f48db710fe13b46ef878b0ed2490c0948dc30c9204943c487b7000e372c18b82e905ce0b3a02bcdb700ca36bc02b806280cb375c2438de9011a375c02782351bce15246db823b0f12212c96884831bbd015e02b8dd680c7375c76b806300ca35cc6f0818b1b961a640308de51bb60f4c93d406580c606246f04063a3c2151c0448de480c3363c9ee4057825612046ef40558356463c1c281e901c5010607881a100821e9c177888e80a711346ce83d31b4d01262e8800703461d52023c1a30c3d00e611a80359f3e001c16e888c804b27845264015804a0054057402782d205ac3a0400f833a0792005c6cd08910026024827280030434000800900e6002c98982a3001e160c04482a701f600d41f1840b0ab24da49f7829d1d9e00e468d85630712013c6a38e51008e01540138db700a637b202acde91c0e014e0df89cd12a608440c39122804f0434005800900e60a8c007858301120a9c07d8001006a102c1c4804f07c639449b493ef0ab2346c2b1829d1d9e4c4c01c80471ece154411e878b0ed21d3c3ad807b00a6009c0618dbe80a70434000800900e6002c98982a3001e160c04482a701f600d41f1840b26d24fbc14e8ecf00720e240278daf157a45b2013c0fb0b0606240138de0808f378c71c8f3f1cb2009c70040399ca20e2402780f71c723c5479f8e591c02020c2a889ef0e96061c0c29123074500d6004800b001e))) (q (q (ReplayFast.packedGroup 6 0xdc11a80110072179c140827d00060124003808913ea01ec928803d0a6631d40bf81f101f100f611a8081255a00f41434003800600da025c3912921000e001800d000e175c2f3809480070124001806c8073058c0254003846a0044142800d0846012401c866f007615541e089f5009e000c8f28e2f1c1635f41be8e3e809f19bc0038389009e0b9a01cd1751ac600e204ac66f01b901ee00382df006d00f60f890b500f500e613e868a806f08d401b809f001a00e404a8555009227d40088423007a001c65a827d1cd60374036829903f2075410d40398712013c01c409f812a00f4024800701fa466433f933a812b029c01ec007007a156c04a800d0112175c06f403d807a17a49fa800c807b022413e8007205200dc11a80110676290c51f821c806f00dc01e82cf0a664ba4024800701821a8a04ac225012900f609a8a22806f08d401e8036812b001c3988fde807b001c0a0403785020254008800d0092001c13e85e70bd202ac2c189f527a649440f881e903f2230c65a93830f76243419f80b5007a02b401b80cf013e1f4c8dc84a4819f01240038ec11c6e3ce46d18e571e263b9c06785511ca215b45f2898281570254053c0070d4502560068049000e022431f827d205238b450d94430102011c92884cb098a01b2023c24f00d900d647b9188801b0124003800d006a08d485086a2806b00340038046801b012411a80890ab6001c71682810156076c901800d0cde3f1c05380350902075c55e90b11402256a006c55b009202240038e2d046a02ac9018bb1050209f4006866f021a03d44018517012a05ca07ac66f007a38b4814938d0d021a9439680f502e62c8c8a040f5a71a16c407a8797077e07cc0f581f922761344298410d8092480c2f58bb1000e38b4a4c85a5021a200c2d8938d0f2e10541df8b07026d04362bc8cde82133f440ef948c813b01cc07d836f21f24c743e787cd0ec6202443481090be6532c04e8e0d0b76036c059858307be01641ca80e7089e11541f8410981ee2a6c4e98a8d12e612b402a8a98813b43e407b939322724294a6580b900620fdc2dd809d1516434454b409d813a135c20b8402820300bc03640eb86b603c40d940178112124a000c001002d01560d1805481d3000408a40e3834611ea056c00101590386000941281bf068c0b340dd834605ba06dc00102f503660d1849a819f000421340cd8346136a065c1a304a103260008112818f068c20f40c58346055a061c0010a5903060008502816b000433e40b380022682057c00113c502ae0d188ea814b000468b4097800224b2049c0011949023e000846a811700047e54087834632e2042c1a3246d02060d1891680ff068c489407d80024a1203dc1a3116d01b600082a880d700041134069800224a2033c00112690196000892a80c700044904061800224c202dc001125d0166000893280af000449c405380022462028c0011279012e1ce8050808b05445568b4f1551010e337804c807f254c10f8592801f0d5c00740218712008201dc0071415009620380d31551008e0b68677025e18d417c4019950e29bc6ad8c8721f1005e362805680230004049400b802e0044024800b003200fc152829f0112188c314802300760c440218283009641ec0228024808702e4026804280970064153803d020201241418023002200ec314862300160116402804a80470044044800b053e0064152803f0346008c05c804305ce01140298d611395014e00c84230046011409e800319be2bdc6c94045802e3ba428980110112002c00c803f054a0a7c01180b900860b9c0d18d61002202240058049003200fc152829f004602e402182e7010a0c4400b82a71d062e543848a7d022a08ba021c2a714522904528892b01e2085438c820d21b2293485e8892807f069c0084019801600440248019007e010c3118629008a013440282830097068c1db88f0808b0a9414f80430622006401f8011009231bc00b82a70c1e29144958a2914822e5452693870a262944449822f0e32388c776808b0bee0aba021c019007700fc0088c6f0016033200cc00323ca012471e80110112000c005860f1c7e388c366803a8017006401e8059006e004404480170092183c7748e391e7a002c79f40238092000c030912e80330064001804b002e0044024860f1c723cf47998c150f0e216c4e08f230156008c99291b3079a369444e8f148047012c02482a7084603a40118068803300441c48597009d005e00880890032005c0018011009200cc374804d14a100fe0448010802f005c07b91e4802f03dc024860f1c7a30fc00b803ba6b2326a00bc01904f6006402580f70c1e012471e8e23188a217c3ee838900223844044859f1c7e005c247889d19ed006607b803d00b200dc0248011011200cc30780191c7e2b447a24037807600c46be40198092004404480330c1e00dc00c875d0eb621843c588b1047238f201bc03d0092183c0e18b250c8a3bb200cc04905060a7c01e92090192025c01b8321007e388c2ec8018807f004404480490c1e15c411e878915a21f0c1a88eec806f01243078ae104f238cc793859b0891006601e80490c1e1e2442e93e51f4a38f200bc0491c7a152c1c480e11af900460088049002d004602480111e8238ec13d80190796019a00cc049053e00447a08e3b0a9a) (ReplayFast.packedGroup 6 0x1a046338023002a004c0714023807605dc63380cb002a2c1c0eb401b8076459488f94690772032c066930d01ca3ffc0438c670045002600f82190a0a15f423b80090b0611e42ba88c726c200f4085901d22de20f42f98869151a078c550400980961a0400d88c70f36412406381f103d200241f6401b803615f423b803b052e1414001801f22ca011c126807502162e5418880a70ef2282c97f9299177218da02ac0cf00aa014c258805880ab007c030809f0622535c3e5876d172a1414001871f0432004402a85cb232a02e40f0930d063e3e5c0eb81450906063c04c8d5f12e1015600f8311172a14141c3808f00aa006c06b409f86c2009a04dc971096229fa030c50506f501164dd8b93008a4012014c2170159008ea2d803a803f033c0248a7d005229c42e0801f01d20044011401f80c225b410780cf005229c407b809b14f2407441b8823009229f42e0909702aa150c3268583003e298c52089af0be217bc08189cd1196233c1e585250c621ac40b08a0b14ee0b94822831903564814267409b819e012453e8061003e298c0148a71020642f44e6409980061142014c02900eb2b6c0134029819e018446788cb12da007c531804914fa27344e58099033a1c542728028803f028400f8a76804703d46d4401f8132033c030802314e625b4079871b195e29bc28280030be6083ca4b8a7d09ae26bc00f8a70804701844b6820f019e01d453880f7013629e480e883d10d2008c4e6949714fa1704743909702aa28b42c1864d208a441a011c06112da083c06780f7203a20e43b8871b033e249407e8987030e07840c480231d81026e03080cf00ea29c407b896d041e4fd485e8a7d139a029438a85c1058e1dd43448269015235d41fb843b0ffa42fa03ac07501334e8453c4075804e178c53e8adb01ba2732025c3b1007345d401d402381d20184109871b0a0a012c0118cc900725244a468f6101ee20f40248a7114fa46342728a7700aa273201cc5051992018407880f30071008e0138061231220f4434883b0f6620dc188871b032603a4109831914aa008c09281470252273417c918529761bc404f404b80c20c4438d80750096064a03ac061021e03a4109871b0a0a3324340807501324d848ad916514e629dc1d08feb209a160c26b937b14f9026628280e9199201d40bb8061021e02e4109831f14aa0d6404c8a73013652ec8c2809f94fa26bc538409b8cde01840878505000627340528a71072a178c927900914fa1c4c53b86ab260645bc21684be81331a0410b871b2552403c23b8a77209627340cf863d28b101d666485f50be600e601c8a2c809706248c48843021e085c025812705d6009c18c8a54809706248c4883d10d220ec3d9883700460c640134039a74629ca011c07500ee232c4678217062229541ac8039021e09fc04c87410f2a2154011943d013e3012011c35900ea01dc7f9871b032a085c02585f501361a5c26e80230b3e150409c404b813e02ba01cc07500ee1c6c0ca8217009600e407687410f2a215404f932f015f186c2a08cc70aca162204fc6f10be20bea04dc5b923110246337802681170b7c013408185ce009a03fc187021101ee1ca802f0e5a43f4a6c80d9288602bc04583b3012206d424980ff00fd01ce18e802680db442441c88630ee220dc3dc84e50d5a0d1c86486d3204e0ccc0134065820a032c47c404580e6026a013d3a100ca011401d804914a201145148a4d042e033c38d85f501e226bc01388c5118229144b480e7070232bc01a84ad1ea2240c5218a490772020a013c9c7149a085c06785f501e20d6c272910901f22ebc5ab9487106e210c05e80bb0b7a3fcc46288c1013e223c0138968805300a40a38368808b0a6c0248045149a01b452584d714a101b60368045149a01ec52884e1148901ee83a8a3f148201540678a4d042e4c7485787d30f9e290c40480cf149a000c859808107ee42942ee406d949a01b45284045949a033c14d8a4120de420442187d10092535c1888a3f20ea00c48838044806340a404493828053420441c8771042e01ec0a486d2801b407441b8ff3108617d484c916f0e362ebc5ab9021111e00c40148325064e03ac0068183062e1ed43c840fd817e077200fc0f30e36007a07dc68100aa45c423b840901f63d4495485b281f711dc8c781f1099901060cb80d2801b17d4078835b001a010207cc5f5113d03d69d0800281cb09b4a5e40df836e42ba06ec0cf0e2a00ec859846714ee0fdc260406d948243544e3400b801601b2023c00b008d0276005809c8163002c05840cf801603ea064c00b0969030e00580c28183002c4d140b3801602ca055c00b0201011602280aa816f0e3453f40ad89c60442055c893132d01ae0358120814f0c1c3cd406d80da0a3c07382828143002c83a806c81370e841fe40358bea03c41ad821724fe00d434b943d009620dc421807500ee3fcc810888f0b3e026c01380a1013e399a013c2eb04fe1e440138794813f03c40ce819b016d007e08383f7003e4342040c0e721a101ee27290811072218c3b888370f72210c38b8357236243240ce81c90d5a1ef405d86d70c6608c4075827f01de048a024cbf90cce1ba400380490615013e1e18068807b08d461c403b801601b201cc505019100de03c8180801b0d6c17882f301c9000e01b803b001a)) (q (ReplayFast.packedGroup 6 0xe00480cf0e2a004c4ec800b001e01e4000872d00060044526829b005e364c7ef8007068e079c89a8a6922a200345494013801e0004005801b195d003e000800b00fa000c0048049019e014402b8063096201b402d829b000e00bc34b80b300e6009c3968fdf03ce4544006c66f00520252004c01500034e84024800b0002002401380131562007c4ec88910f8e3fcc3e787730692238c02b8211019e005c52e816d001e00347c8899d155212dc06981c716963bec05e814701de03cc12d400f956222443e78057019e32dc5348331001e097407880f3000e35fc54e401780262ac400f89d911221f1c7f9834900ae108c10880cf0d060c6400b8535196e29a4155819d06623e7406f825d01e203cc00280070e862a740128410802f003400e4013803e0844067801706220c4c01380190126004c7e790ae8033007c10880cf0e3a0064285906f106e272c7f9800d003a298486a89c8803b0ae43be81f1067100660678003003e1c743378005003212c4099931d03821d4c4ee4017803e084406793270f9e20fc15e80130f5a420400c84ad13aa02448694013803e033c108871d01b6142a004c02715b6000600f8049004e004c0008a97001243549a789d1002e415498e90f9151e026c07d810a802f002c119928d151e005a000c013004e000c005801f0422033c38e804901ee407441b8ff300420c4c87c80011396024c006803b050a007401189dd139217044d78155057217bc80d8e98804702fc03f8924803b03dc7384005800a282a006c25d04d2408400340018016007c1088013037203dc024802121f2033c000800d000e009c18883130056008c341801d01a2000c016828f04d64f4c0629000805b1a0c00e80d1050500ae07b80cf247206a41198269220e3d6c53081ad0d521bd42e080d50056160c32680a28003002c00f80490422004c01080f7004e000404b82330075008606780f7203a210c3e89327003d004e013800b003e084402480cf01822a4c558805701ee41a401d845f13b23a0c0d4823304d20ce46a18a5d05564d2ca6b816d0de21ec2004c01f0092002c0678067152e2a4c84f87ad181a00b454780b70012004a00bca9311b6005a00dc0f10536001a005c00b019e014c01889790042229c451804912fa006c4a9910900da25ac019c29b02e2001a00dc0150017006c00f803112f2000c02988a71146033c024897d21aa254c02a9189263a20f42c9896910d213a4003907504d208cc88381ad0e02019414c800b12e213ac15089728037007c0188979009225f44b490d512a6461400d801f009225a42c9803112f2033c4be90d512a648e40d49151010e00844b880c901ee25640aa8311007619345f39106803701240188979019e014c00f90f901ee25c4854800312fa306c2df80072166006c4b94031a01a033c9fa897d0e2a014c00f8215006208d40198035272a42f44a9803712ee01043914037819e4fd44be871500a6452487989728067007c9fa897d00a6033c4b8803320d2164c01d89531b7a441a018d3f5003e00dc4be80cf00a625c48348030806f033c029896f003e4fd44be8035272625cc8a4803b12ee119c85e83f701a6254a01ac01f27ea25f41a4803e8067014c10a897d019e03244b880f708bd00c685e8952805b138412c402987361582010c2170426014a00dd0a9288a1f3c05c880921be4342003c03b000e403451b400780760084003949912ce056c00d40078076012451d8021079601a410b80cf0e362714272910910721fec4b380071462013c01489af0b8210f403b86ef212e1f5c015402180d2033c38d8a2f004227144b3801121da01e402e81328043012451d8a2f00d252644b38311006d006e01d8a35019e1c6c034820f009228ec8c684d710721dc400a89c5000e067c518804f038a009c014831d052900569d68026800f01a4067820f138a43542729109003e20dc41e806d10023d84515804500f628ca002c007000a0fbc044808b004200bc01d8031220e022465a801b046a04d40168015006a0b2c3418032806b00840b0801a805b1bac27f4021804e006c0168135011232d4017803b0b22165400281630bf60084037829904be3d7424440218036058c0168089196a00c4017803b0b22165411a826b002a0a0c01088c707260212019c13506c22c1c0fd82ca805b02240454023803e350c9a781531da62cb2010c005000e0fbc01d8089196a16447fe84750f2e0a646bf85db028201aa00dc0890101001e04480050162001c24982351872114a003c007011202c465a8235000a2c4c016805f005e030c228400781120b9a002c089000a001c024823507ca4e0c00d80ab22ea441c413907503ce07c40d8851101060e5403880e1083614ec0198d3c803700bc00283e5007231bc0028007005e160c9d080b5003e01241c4801b04ae023401089cb02c2294200dc0cf0e3a014c4b9897912fa404c84790d50139001e0178699000a08d41f283890b061a6c01d801f22ea006c013804d000e0a0a00dc049019e0c4401382e5011a25f481f8aa0800f0edc1498643010d001604480050102009c0178005009a0c6400382e5050600ec1348658802b005401d4017819e235c03380351461004e00980230026006c1cc815f002d006e34080e3002600ec00d8089236a0052011c161232e010c98640138076) (q (ReplayFast.packedGroup 1 0x2c03e80090002012400180cf150e016454589cf11a2234c884806d00662992001c049019e000c558871b0025000e00080cf0e2a004c001831d1499) (ReplayFast.packedGroup 0 0xc0008027063a0012001c001201a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30190 : (runProg 6 (evenMask 217) (s30190,get4 s30190 0) p30190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z5148,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,(R Z6088 u110 110),Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R (R (R Z7154 u40 40) u104 104) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5269 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2170 106),Z6328,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4494,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5554 u26 26),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6576 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z569,(R (R Z4966 u26 26) u76 76),Z569,Z569⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5815,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R Z6760 u82 82) u110 110),Z2645,Z2645⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z5186,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R Z6151 u108 108),Z1923,Z1923⟩,⟨Z2886,(R (R Z7234 u82 82) u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),(R (R Z5291 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2230,(R Z6432 u108 108),Z2230,Z2230⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4751 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1447,Z5589,Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5006 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R Z5963 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2713 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5224 u20 20) u26 26) u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1957,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1957,Z1957⟩,⟨(R u113 Z2952 113),(R Z7290 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4197 u20 20) u26 26) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1268,(R Z5428 u26 26),Z1268,Z1268⟩,⟨Z2319,(R Z6498 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4815 u26 26),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,Z5720,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7830 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z690,(R Z5050 u76 76),Z690,Z690⟩,⟨Z1812,(R (R Z6004 u40 40) u104 104),Z1812,Z1812⟩,⟨Z2767,(R (R Z6939 u40 40) u104 104),Z2767,Z2767⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),(R (R Z5246 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2022,Z6260,Z2022,Z2022⟩,⟨(R u106 Z2997 106),(R (R Z7427 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4234 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1337 u94 94),(R Z5531 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2362,Z6546,Z2362,Z2362⟩,⟨(R Z3224 u110 110),(R (R Z7707 u94 94) u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4916 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5757,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),(R Z6696 u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3395⟩,⟨⟨(R u15 Z735 15),(R Z5103 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1842,Z6040,Z1842,Z1842⟩,⟨(R u86 Z2795 86),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z5156,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,Z6100,Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R Z7176 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z180,Z3878,Z180,Z180⟩,⟨Z1142,(R (R Z5274 u20 20) u84 84),Z1142,Z1142⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6402,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3061 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4538,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R Z5560 u26 26),Z1389,Z1389⟩,⟨Z2477,Z6590,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z580,(R (R Z4970 u26 26) u76 76),Z580,Z580⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R (R Z2671 u20 20) u60 60),(R Z6814 u110 110),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R (R Z5208 u20 20) u26 26) u84 84),Z811,Z811⟩,⟨Z1931,Z6166,Z1931,Z1931⟩,⟨(R u88 Z2903 88),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4068 u26 26) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5303 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2240 u108 108),Z6442,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z7641 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4769 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,Z5616,Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7802 u40 40) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5012 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1787,Z5980,Z1787,Z1787⟩,⟨(R u113 Z2731 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5229 u20 20) u26 26) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6212 u82 82),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R (R Z7336 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4206 u20 20) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1280,Z5472,Z1280,Z1280⟩,⟨Z2341,(R (R Z6516 u94 94) u108 108),Z2341,Z2341⟩,⟨Z3193,(R (R Z7672 u40 40) u104 104),Z3193,Z3193⟩⟩,⟨⟨Z470,Z4855,Z470,Z470⟩,⟨Z1516,Z5726,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6660 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3351⟩,⟨⟨Z695,(R (R Z5060 u20 20) u84 84),Z695,Z695⟩,⟨Z1817,(R Z6010 u108 108),Z1817,Z1817⟩,⟨(R Z2777 u22 22),Z6973,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),(R (R Z5254 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2028 u104 104),(R Z6276 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3004 124),(R (R Z7446 u40 40) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z295,(R (R Z4241 u20 20) u84 84),Z295,Z295⟩,⟨Z1341,(R Z5536 u26 26),Z1341,Z1341⟩,⟨(R Z2369 u42 42),(R Z6552 u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R (R (R Z7714 u40 40) u94 94) u104 104) u110 110),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R (R Z4923 u20 20) u26 26) u76 76) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1627 u24 24),Z5775,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6710,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3418⟩,⟨⟨(R u79 Z743 79),(R Z5110 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨(R u86 Z2799 86),(R (R Z7021 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z5164,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1907,Z6118,Z1907,Z1907⟩,⟨Z2860,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3885,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5280 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6412,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u124 Z3101 124),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4606,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,(R Z5574 u26 26),Z1394,Z1394⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R Z6602 u40 40) u104 104),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3263 127),Z7766,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z587,(R (R Z4975 u26 26) u76 76),Z587,Z587⟩,⟨(R Z1736 u42 42),Z5870,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2681 124),(R Z6825 u110 110),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3747,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5213 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,(R Z6184 u82 82),Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R (R Z7260 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R (R Z5309 u20 20) u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2260,(R (R Z6466 u40 40) u104 104),Z2260,Z2260⟩,⟨(R u63 Z3140 63),Z7646,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4773 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,Z5701,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R (R Z7822 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5017 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,Z5990,Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R Z6905 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3795,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z962,(R (R (R Z5234 u20 20) u26 26) u84 84),Z962,Z962⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6222 u82 82),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R Z7363 u40 40) u104 104),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4213 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1286,(R Z5515 u26 26),Z1286,Z1286⟩,⟨(R Z2345 u110 110),(R Z6532 u94 94),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,(R Z7683 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4900,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5740,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),Z6668,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3359⟩,⟨⟨(R Z719 u110 110),(R (R Z5064 u20 20) u84 84),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1822,(R Z6016 u110 110),Z1822,Z1822⟩,⟨(R u86 Z2783 86),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3619⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨(R u86 Z1058 86),(R (R Z5259 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),Z6300,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3009,(R (R (R Z7470 u40 40) u104 104) u110 110),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),(R Z4374 u26 26),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1350,(R Z5541 u26 26),Z1350,Z1350⟩,⟨(R Z2374 u42 42),Z6562,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3241 63),(R (R Z7718 u94 94) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1631 u24 24),Z5785,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z6721,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3452⟩,⟨⟨(R u79 Z747 79),Z5134,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),Z6072,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2811 63),(R (R Z7075 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z5179,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,Z6136,Z1918,Z1918⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7229 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3978,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,(R (R Z5286 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2204,(R (R Z6423 u40 40) u104 104),Z2204,Z2204⟩,⟨(R u124 Z3112 124),(R Z7628 u110 110),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u124 Z1424 124),(R Z5580 u26 26),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2511 49),(R Z6616 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R (R Z7780 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R Z4991 u76 76),Z618,Z618⟩,⟨(R u106 Z1753 106),Z5956,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2696 u84 84),(R (R Z6841 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5219 u20 20) u84 84),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1945 u40 40),(R Z6196 u82 82),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4170,Z247,Z247⟩,⟨Z1262,(R Z5421 u26 26),Z1262,Z1262⟩,⟨Z2295,(R Z6476 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4780 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1494 u94 94),Z5711,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z5025 u76 76),Z671,Z671⟩,⟨Z1800,Z5996,Z1800,Z1800⟩,⟨Z2750,(R Z6914 u82 82),Z2750,Z2750⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R (R Z5238 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2001 u40 40),(R Z6230 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z7379 u40 40) u104 104) u110 110),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4218 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1324,(R Z5522 u26 26),Z1324,Z1324⟩,⟨Z2352,(R (R Z6541 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3201,(R (R Z7693 u94 94) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z492 106),(R Z4910 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5749,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6679 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3376⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z5069 u20 20) u84 84),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1832,Z6026,Z1832,Z1832⟩,⟨Z2791,(R Z6996 u108 108),Z2791,Z2791⟩,Z3635⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z1075,(R (R Z5264 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u106 Z2112 106),Z6316,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3036 63),Z7568,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4410 u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z5547 u26 26),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6570,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5806,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6754 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩,⟨⟨(R u79 Z751 79),Z5143,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,Z6078,Z1873,Z1873⟩,⟨(R u63 Z2824 63),(R (R Z7130 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z5151,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,Z6090,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R (R Z7155 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z166 u20 20),Z3868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5271 u20 20) u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2171 106),(R Z6336 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7582 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4498,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R Z5555 u26 26),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6580,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z573,(R (R Z4967 u26 26) u76 76),Z573,Z573⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5834,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z6772 u40 40) u104 104),Z2647,Z2647⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z5187,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,(R Z6152 u108 108),Z1924,Z1924⟩,⟨(R u88 Z2892 88),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5299 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2236 u108 108),(R Z6434 u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7637 u94 94),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4763,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1452,Z5602,Z1452,Z1452⟩,⟨(R u49 Z2519 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7799 u40 40) u104 104) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5008 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R Z5964 u82 82),Z1770,Z1770⟩,⟨(R u49 Z2718 49),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R (R Z5225 u20 20) u26 26) u84 84),Z917,Z917⟩,⟨Z1960,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1960,Z1960⟩,⟨(R u113 Z2953 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z269,(R (R (R Z4198 u20 20) u26 26) u84 84),Z269,Z269⟩,⟨Z1271,Z5461,Z1271,Z1271⟩,⟨Z2338,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R (R (R Z7669 u40 40) u104 104) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4820 u26 26),Z455,Z455⟩,⟨Z1503,Z5721,Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7831 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z691,(R Z5053 u76 76),Z691,Z691⟩,⟨Z1813,Z6006,Z1813,Z1813⟩,⟨Z2774,(R (R Z6964 u40 40) u104 104),Z2774,Z2774⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R (R Z5247 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z6266 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3001 106),(R Z7430 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z291,(R (R Z4237 u20 20) u84 84),Z291,Z291⟩,⟨(R Z1338 u82 82),(R Z5532 u26 26),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2363,Z6548,Z2363,Z2363⟩,⟨(R Z3225 u94 94),(R (R Z7708 u94 94) u110 110),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4917 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5758,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6698 u110 110),Z2594,Z2594⟩,Z3397⟩,⟨⟨(R u15 Z736 15),(R Z5104 u26 26),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1844 u40 40),Z6052,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2796,(R (R (R Z7018 u40 40) u104 104) u110 110),Z2796,Z2796⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z5159,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R Z6102 u82 82),Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3879,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R (R Z5276 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6406 u94 94),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3062 127),(R Z7592 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,Z4542,Z349,Z349⟩,⟨Z1390,(R Z5565 u26 26),Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z6596,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7760 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z581,(R (R Z4971 u26 26) u76 76),Z581,Z581⟩,⟨(R Z1733 u42 42),Z5863,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2672 u20 20) u60 60),(R Z6818 u94 94),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5210 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,(R Z6172 u82 82),Z1932,Z1932⟩,⟨(R Z2906 u104 104),(R Z7254 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4081 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5304 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2247,Z6446,Z2247,Z2247⟩,⟨(R u63 Z3127 63),(R Z7642 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4770 u20 20) u26 26) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,Z5655,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5013 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1788,Z5982,Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5230 u20 20) u26 26) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1973 u104 104),(R (R Z6214 u82 82) u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2961,(R Z7339 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4209 u20 20) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1282,(R Z5509 u26 26),Z1282,Z1282⟩,⟨(R Z2342 u110 110),(R Z6522 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,(R (R Z7678 u108 108) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R Z480 u26 26),Z4859,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5729,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),Z6662,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3352⟩,⟨⟨Z702,(R (R Z5061 u20 20) u84 84),Z702,Z702⟩,⟨Z1818,(R Z6011 u108 108),Z1818,Z1818⟩,⟨(R Z2778 u22 22),(R (R Z6975 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),(R (R Z5255 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,Z6283,Z2029,Z2029⟩,⟨(R u124 (R u106 Z3005 106) 124),(R (R Z7454 u40 40) u104 104),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z300,(R (R Z4242 u20 20) u84 84),Z300,Z300⟩,⟨Z1343,(R Z5537 u26 26),Z1343,Z1343⟩,⟨(R Z2370 u42 42),(R Z6554 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R (R Z7715 u40 40) u94 94) u104 104),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1628 u24 24),Z5778,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2606 49),Z6712,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3420⟩,⟨⟨(R u79 Z744 79),(R Z5111 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨Z2800,Z7034,Z2800,Z2800⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z5167,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,Z6120,Z1911,Z1911⟩,⟨Z2870,(R (R Z7216 u82 82) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3886,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5281 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6414,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u124 Z3106 124),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4678,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z5576 u26 26),Z1400,Z1400⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6603 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3264,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z588,(R (R Z4976 u26 26) u76 76),Z588,Z588⟩,⟨(R Z1737 u42 42),Z5930,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u124 Z2684 124),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3749,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5214 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R Z6186 u82 82),Z1942,Z1942⟩,⟨(R u49 Z2921 49),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1257 u26 26),(R (R Z5311 u20 20) u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z6467 u40 40) u104 104),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u127 Z3151 127),(R Z7647 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4774 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,Z5704,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R (R (R (R Z7823 u40 40) u104 104) u108 108) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z5020 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1797,Z5991,Z1797,Z1797⟩,⟨(R u113 Z2743 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R Z964 u84 84),(R (R Z5235 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z6223 u82 82),Z1977,Z1977⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R Z7370 u40 40) u104 104),(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩⟩,⟨⟨Z282,(R (R Z4215 u20 20) u84 84),Z282,Z282⟩,⟨Z1287,(R Z5516 u26 26),Z1287,Z1287⟩,⟨Z2347,Z6534,Z2347,Z2347⟩,⟨Z3198,(R Z7689 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5742,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),Z6670,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3372⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5065 u20 20) u84 84),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1826,Z6018,Z1826,Z1826⟩,⟨Z2787,(R (R Z6987 u94 94) u108 108),Z2787,Z2787⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3843,Z141,Z141⟩,⟨(R u86 Z1059 86),(R (R Z5260 u20 20) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2107 u42 42),Z6310,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z7471 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4400 u26 26),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1351,(R Z5542 u26 26),Z1351,Z1351⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,⟨(R u63 Z3247 63),(R (R (R Z7723 u94 94) u108 108) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1649 88),Z5787,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2623 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3456⟩,⟨⟨(R u79 Z748 79),Z5135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6074 u40 40) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z7111 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z5182,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,(R (R Z6142 u40 40) u104 104),Z1919,Z1919⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3982 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5287 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2214,(R (R Z6424 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u124 Z3115 124),(R Z7633 u94 94),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4737 u26 26) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u124 Z1427 124),(R Z5581 u26 26),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2512 49),Z6618,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3272 63),(R (R Z7781 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5001 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1755 106),Z5958,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2700,Z6846,Z2700,Z2700⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5221 u20 20) u84 84),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1948 u40 40),(R Z6198 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2943 113),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,Z4174,Z249,Z249⟩,⟨Z1264,(R Z5422 u26 26),Z1264,Z1264⟩,⟨Z2300,Z6482,Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7654,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4781 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u94 94),Z5713,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R (R (R Z7827 u40 40) u104 104) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z5028 u76 76),Z683,Z683⟩,⟨Z1801,Z5998,Z1801,Z1801⟩,⟨Z2753,(R Z6915 u82 82),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z969,(R (R Z5239 u20 20) u84 84),Z969,Z969⟩,⟨(R Z2002 u40 40),(R Z6232 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u124 Z2992 124),(R (R Z7381 u40 40) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4219 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1330,(R Z5523 u26 26),Z1330,Z1330⟩,⟨Z2356,(R (R Z6542 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3203,(R Z7696 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u106 Z495 106),(R Z4911 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5751,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6684 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3378⟩,⟨⟨(R u15 Z728 15),(R (R Z5070 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1833,Z6028,Z1833,Z1833⟩,⟨(R u86 Z2792 86),(R (R Z7002 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3637⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3849,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5265 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2113 106),Z6320,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),(R (R Z7571 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4470,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z5548 u26 26),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6572,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7736 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5807,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6755 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R u79 Z752 79),Z5144,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,Z6080,Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R (R Z7138 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5152,Z758,Z758⟩,⟨Z1897,Z6092,Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R (R Z7156 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z167 u20 20),Z3874,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R (R Z5272 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2172 106),Z6338,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),(R (R Z7583 u94 94) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4510,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R Z5556 u26 26),Z1381,Z1381⟩,⟨Z2454,(R Z6584 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z576,(R (R Z4968 u26 26) u76 76),Z576,Z576⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5853,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R Z6786 u40 40) u104 104),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z5189,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1929,Z6158,Z1929,Z1929⟩,⟨(R u88 Z2898 88),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5300 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2237 u108 108),(R Z6436 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7638 u94 94) u108 108),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z406,Z4764,Z406,Z406⟩,⟨Z1455,Z5607,Z1455,Z1455⟩,⟨(R u49 Z2524 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R (R Z7800 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5009 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,Z5968,Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R (R (R Z5226 u20 20) u26 26) u84 84),Z935,Z935⟩,⟨Z1969,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1969,Z1969⟩,⟨(R u113 Z2955 113),(R Z7332 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4199 u20 20) u26 26) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1273,Z5463,Z1273,Z1273⟩,⟨Z2339,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2339,Z2339⟩,⟨Z3175,(R (R Z7670 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4822 u26 26),Z459,Z459⟩,⟨Z1504,Z5722,Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z6655 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z7832 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z693,(R (R Z5058 u20 20) u84 84),Z693,Z693⟩,⟨Z1814,Z6007,Z1814,Z1814⟩,⟨(R Z2775 u22 22),(R Z6971 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),(R (R Z5248 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z6268 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3002 124),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4238 u20 20) u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5533 u26 26),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2364,(R Z6550 u108 108),Z2364,Z2364⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R (R Z7712 u40 40) u94 94) u104 104),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4920 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1606,Z5760,Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z6700 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3399⟩,⟨⟨(R u15 Z741 15),(R Z5105 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1847,Z6054,Z1847,Z1847⟩,⟨(R u86 Z2797 86),(R (R Z7019 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z5160,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1905,(R Z6104 u82 82),Z1905,Z1905⟩,⟨Z2855,(R (R Z7191 u82 82) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z189 u76 76),Z3880,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1154 u24 24),(R (R Z5277 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6408 u94 94),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3063 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4550,Z353,Z353⟩,⟨Z1392,(R Z5572 u26 26),Z1392,Z1392⟩,⟨(R Z2479 u40 40),Z6598,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7762 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z585,(R (R Z4973 u26 26) u76 76),Z585,Z585⟩,⟨(R Z1734 u42 42),Z5865,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z6822 u40 40) u104 104),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5211 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z6176 u82 82),Z1933,Z1933⟩,⟨Z2912,(R Z7255 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1251,(R (R Z5306 u20 20) u84 84),Z1251,Z1251⟩,⟨Z2249,Z6448,Z2249,Z2249⟩,⟨(R u63 Z3128 63),Z7643,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4771 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1467,Z5659,Z1467,Z1467⟩,⟨(R u113 Z2528 113),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7819 u40 40) u104 104) u110 110),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5015 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1789,(R Z5986 u94 94),Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R Z6880 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,(R (R (R Z5231 u20 20) u26 26) u84 84),Z960,Z960⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6216 u82 82) u108 108),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2965,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z275,(R (R Z4210 u20 20) u84 84),Z275,Z275⟩,⟨Z1283,(R Z5510 u26 26),Z1283,Z1283⟩,⟨(R Z2343 u110 110),(R Z6528 u94 94),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,(R Z7680 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z481 u42 42),Z4894,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5731,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2548 49),Z6663,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3353⟩,⟨⟨Z708,(R (R Z5062 u20 20) u84 84),Z708,Z708⟩,⟨Z1820,(R Z6012 u108 108),Z1820,Z1820⟩,⟨(R Z2779 u22 22),(R Z6982 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),(R (R Z5257 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,Z6288,Z2083,Z2083⟩,⟨(R u124 Z3006 124),(R (R Z7461 u40 40) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4243 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1345,(R Z5538 u26 26),Z1345,Z1345⟩,⟨(R Z2371 u42 42),(R Z6556 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,Z5779,Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z6714 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3434⟩,⟨⟨(R u79 Z745 79),(R Z5112 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6066,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2806,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2806,Z2806⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z5168,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z6130,Z1913,Z1913⟩,⟨(R Z2880 u40 40),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3903,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5282 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,Z6416,Z2191,Z2191⟩,⟨(R u124 Z3108 124),(R (R Z7616 u40 40) u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4694,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u60 60),(R Z5577 u26 26),(R (R (R Z1416 u20 20) u26 26) u60 60),(R (R (R Z1416 u20 20) u26 26) u60 60)⟩,⟨(R u49 Z2509 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7778 u40 40) u104 104) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z590,(R (R Z4978 u26 26) u76 76),Z590,Z590⟩,⟨(R u106 Z1749 106),(R Z5934 u108 108),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2687 124),(R (R Z6835 u94 94) u110 110),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5217 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R (R Z6190 u82 82) u94 94),Z1943,Z1943⟩,⟨(R u49 Z2930 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R Z5419 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2264 u42 42),(R (R Z6468 u40 40) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3152 127),(R Z7648 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4775 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,Z5706,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z5023 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,Z5992,Z1798,Z1798⟩,⟨(R u113 Z2744 113),(R Z6907 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z965 u84 84),(R (R Z5236 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1998 u40 40),(R Z6227 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R Z7377 u40 40) u104 104),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4216 u20 20) u84 84),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1317,(R Z5517 u26 26),Z1317,Z1317⟩,⟨Z2350,Z6536,Z2350,Z2350⟩,⟨Z3199,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4907 u26 26) u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5746,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z6676 u108 108) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3373⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z5067 u20 20) u84 84),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1827,Z6019,Z1827,Z1827⟩,⟨(R u86 Z2788 86),(R Z6991 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3632⟩⟩,⟨⟨⟨Z146,Z3845,Z146,Z146⟩,⟨Z1063,(R (R Z5262 u20 20) u84 84),Z1063,Z1063⟩,⟨(R Z2108 u42 42),Z6312,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,(R (R Z7472 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4406 u26 26),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,(R Z5545 u26 26),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6566,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7726 u94 94) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),Z5802,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2624 113),Z6729,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3458⟩,⟨⟨(R u79 Z749 79),Z5137,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6075 u40 40) u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z5183,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1920,(R (R Z6143 u40 40) u104 104),Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7232 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5288 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2215,Z6428,Z2215,Z2215⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z7634 u94 94),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4740 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u124 Z1433 124),(R Z5583 u26 26),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2514 49),Z6624,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7788 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5002 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1756 106),Z5959,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2706 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5222 u20 20) u26 26) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1950 u40 40),(R Z6200 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2946 113),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z4186,Z258,Z258⟩,⟨Z1265,(R Z5426 u26 26),Z1265,Z1265⟩,⟨Z2317,(R Z6494 u94 94),Z2317,Z2317⟩,⟨(R u127 Z3163 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4783 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),Z5714,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R (R (R Z7828 u40 40) u104 104) u110 110),Z3323,Z3323⟩⟩,⟨⟨Z688,(R Z5046 u76 76),Z688,Z688⟩,⟨Z1808,(R (R Z6002 u40 40) u104 104),Z1808,Z1808⟩,⟨Z2755,(R Z6921 u94 94),Z2755,Z2755⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5243 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2015,Z6244,Z2015,Z2015⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z7382 u40 40) u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z288,(R (R Z4222 u20 20) u84 84),Z288,Z288⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5528 u26 26),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2357,(R (R Z6543 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3208,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z502,(R Z4912 u76 76),Z502,Z502⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5755,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6686 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3380⟩,⟨⟨(R u15 Z731 15),(R (R Z5072 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨Z2793,(R (R Z7009 u40 40) u104 104),Z2793,Z2793⟩,Z3639⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5267 u20 20) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2115 106),(R (R Z6322 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7574 u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4478,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5550 u26 26),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6574 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5810,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩,⟨⟨(R u79 Z753 79),Z5145,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1892,(R Z6082 u108 108),Z1892,Z1892⟩,⟨(R u127 Z2834 127),(R (R Z7145 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z5153,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1899,Z6098,Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R (R Z7157 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z174,Z3875,Z174,Z174⟩,⟨Z1141,(R (R Z5273 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u106 Z2182 106),Z6348,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3057 127),(R Z7586 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4518,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z5558 u26 26),Z1388,Z1388⟩,⟨Z2466,(R Z6588 u110 110),Z2466,Z2466⟩,⟨(R u127 Z3257 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R (R Z4969 u26 26) u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5856,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),(R (R Z6811 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u76 76),Z5191,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1930,Z6159,Z1930,Z1930⟩,⟨(R u88 Z2900 88),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5302 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2238 u108 108),Z6438,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7639 u94 94) u110 110),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u1 Z411 1),Z4767,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1456,Z5613,Z1456,Z1456⟩,⟨(R u113 Z2525 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5011 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1786,Z5978,Z1786,Z1786⟩,⟨(R u113 Z2727 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z939 u20 20),(R (R (R Z5227 u20 20) u26 26) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6210 u82 82),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2956 113),Z7333,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4202 u20 20) u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1274,Z5464,Z1274,Z1274⟩,⟨Z2340,(R Z6512 u94 94),Z2340,Z2340⟩,⟨Z3177,(R (R Z7671 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z460,(R Z4823 u26 26),Z460,Z460⟩,⟨Z1510,Z5724,Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R Z6656 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3328⟩,⟨⟨Z694,(R (R (R Z5059 u20 20) u26 26) u84 84),Z694,Z694⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨(R Z2776 u22 22),Z6972,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R Z5249 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2027 u104 104),Z6272,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z7442 u94 94),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4239 u20 20) u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5534 u26 26),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2368,(R Z6551 u108 108),Z2368,Z2368⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z512,(R (R (R Z4922 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨Z1619,Z5774,Z1619,Z1619⟩,⟨(R u49 Z2597 49),Z6702,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3417⟩,⟨⟨(R u79 Z742 79),(R Z5106 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1848,(R Z6058 u94 94),Z1848,Z1848⟩,⟨(R u86 Z2798 86),(R (R Z7020 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3699,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u15 Z763 15),Z5161,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1906,Z6108,Z1906,Z1906⟩,⟨Z2859,(R Z7194 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z5279 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6410,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u124 Z3099 124),(R (R Z7612 u40 40) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z354,Z4554,Z354,Z354⟩,⟨Z1393,(R Z5573 u26 26),Z1393,Z1393⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6600,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3261 127),(R Z7764 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z586,(R (R Z4974 u26 26) u76 76),Z586,Z586⟩,⟨Z1735,Z5867,Z1735,Z1735⟩,⟨(R u124 Z2678 124),(R Z6824 u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5212 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,(R Z6182 u82 82),Z1934,Z1934⟩,⟨(R u49 Z2914 49),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4122 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5307 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2251,Z6454,Z2251,Z2251⟩,⟨(R u63 Z3137 63),(R (R Z7645 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4772 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z5660,Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R (R Z7821 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5016 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,(R Z5988 u94 94),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R (R Z5232 u20 20) u26 26) u84 84),Z961,Z961⟩,⟨(R Z1975 u110 110),(R (R Z6220 u82 82) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R Z7355 u40 40) u104 104),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4211 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1285,(R Z5512 u26 26),Z1285,Z1285⟩,⟨(R Z2344 u110 110),(R Z6530 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R Z7681 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4897,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1524 u22 22),Z5739,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2549 49),Z6667,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3357⟩,⟨⟨(R Z718 u94 94),(R (R Z5063 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1821,(R Z6014 u110 110),Z1821,Z1821⟩,⟨Z2782,(R Z6983 u94 94),Z2782,Z2782⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),(R (R Z5258 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),Z6292,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4250 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1349,(R Z5539 u26 26),Z1349,Z1349⟩,⟨(R Z2373 u42 42),Z6558,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3238 63),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),Z5782,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6720 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3437⟩,⟨⟨(R u79 Z746 79),(R Z5114 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6068,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2808 63),(R (R Z7061 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z5178,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1917,Z6132,Z1917,Z1917⟩,⟨(R Z2881 u24 24),(R (R Z7227 u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,(R (R Z3907 u20 20) u84 84),Z194,Z194⟩,⟨(R u88 Z1162 88),(R (R Z5284 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2198,(R (R Z6422 u40 40) u104 104),Z2198,Z2198⟩,⟨(R u124 Z3110 124),(R (R Z7617 u40 40) u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4710,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1418 u20 20) u26 26) u60 60),(R Z5578 u26 26),(R (R (R Z1418 u20 20) u26 26) u60 60),(R (R (R Z1418 u20 20) u26 26) u60 60)⟩,⟨(R u49 Z2510 49),(R Z6612 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R (R Z7779 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z591,(R Z4980 u76 76),Z591,Z591⟩,⟨(R u106 Z1752 106),Z5954,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2690 124),Z6839,(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5218 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,(R Z6194 u82 82),Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4158,Z244,Z244⟩,⟨(R Z1260 u26 26),(R Z5420 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6474 u108 108),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u127 Z3153 127),Z7649,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4776 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,Z5708,Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z5024 u76 76),Z669,Z669⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R Z5237 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1999 u40 40),(R Z6228 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7378 u40 40) u104 104) u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z284,(R (R Z4217 u20 20) u84 84),Z284,Z284⟩,⟨Z1318,(R Z5521 u26 26),Z1318,Z1318⟩,⟨Z2351,Z6540,Z2351,Z2351⟩,⟨Z3200,(R (R Z7692 u94 94) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z491,(R Z4909 u76 76),Z491,Z491⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5747,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6678 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3375⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z5068 u20 20) u84 84),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R u86 Z2789 86),(R (R Z6994 u40 40) u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3633⟩⟩,⟨⟨⟨Z152,Z3847,Z152,Z152⟩,⟨Z1064,(R (R Z5263 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u106 Z2110 106),Z6314,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3031 63),(R Z7567 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4408 u26 26),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,(R Z5546 u26 26),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6568,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7728 u94 94) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),Z5803,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2632 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R u79 Z750 79),Z5140,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R (R Z6076 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R (R Z7123 u94 94) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z5184,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1922,(R (R Z6144 u40 40) u104 104),Z1922,Z1922⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7233 u82 82) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z206 1),Z4014,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5289 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2229,(R Z6430 u108 108),Z2229,Z2229⟩,⟨(R u124 Z3119 124),(R Z7635 u94 94),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4747 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5585 u26 26),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z6628,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R (R Z7797 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5004 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1761,(R Z5962 u82 82),Z1761,Z1761⟩,⟨(R u49 Z2707 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5223 u20 20) u26 26) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1956,(R Z6204 u82 82),Z1956,Z1956⟩,⟨(R u113 Z2947 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z262,(R (R Z4194 u20 20) u84 84),Z262,Z262⟩,⟨Z1267,(R Z5427 u26 26),Z1267,Z1267⟩,⟨Z2318,(R Z6496 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4814 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1497 u94 94),Z5716,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2541,(R (R Z6650 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3324,(R (R (R Z7829 u40 40) u104 104) u110 110),Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z5047 u76 76),Z689,Z689⟩,⟨Z1809,(R (R Z6003 u40 40) u104 104),Z1809,Z1809⟩,⟨Z2764,(R (R Z6925 u40 40) u104 104),Z2764,Z2764⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R (R Z5244 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2019,Z6256,Z2019,Z2019⟩,⟨(R u124 Z2995 124),(R (R Z7416 u40 40) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4230 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5529 u26 26),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2358,(R (R Z6544 u40 40) u104 104),Z2358,Z2358⟩,⟨Z3214,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z503 106),(R Z4915 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5756,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6688 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3392⟩,⟨⟨(R u15 Z732 15),(R Z5102 u26 26),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1838,(R Z6036 u82 82),Z1838,Z1838⟩,⟨(R u86 Z2794 86),(R (R Z7016 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u86 Z1112 86),(R (R Z5268 u20 20) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2135,(R (R Z6323 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7578 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4482,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5553 u26 26),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6575 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4955 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5813,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩,⟨⟨(R u79 Z754 79),Z5147,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,(R Z6084 u108 108),Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30190 ok30190)
