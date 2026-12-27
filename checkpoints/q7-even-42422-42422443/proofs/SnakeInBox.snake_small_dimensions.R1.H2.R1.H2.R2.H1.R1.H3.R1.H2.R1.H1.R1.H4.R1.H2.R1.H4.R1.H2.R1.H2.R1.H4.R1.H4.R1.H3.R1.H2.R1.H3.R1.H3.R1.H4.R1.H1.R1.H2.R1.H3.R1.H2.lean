import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s13660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004413780731969604) (lf 57349) (lf 57349)) (lf 8634058123378647646346) (lf 8658034785) (lf 837755300114546716)) (node (node (lf 83417800140907063963435012) (lf 81367887151116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8191327264458147414166) (lf 3375445) (lf 100063074844726)) (node (node (lf 86441664369572614215221262) (lf 118753161871416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 6912794663) (lf 918817891967762448) (lf 981897974907617358)) (node (lf 104466155454618) (lf 16577781943) (lf 900805697581842456) (lf 1004413777510744084))) (node (node (node (lf 4764803079) (lf 122609103372362) (lf 4764803079) (lf 4764803079)) (lf 5302214727) (lf 3260681) (lf 963856088607408156)) (node (node (lf 14429642887) (lf 118754504278028) (lf 14429642887) (lf 14429642887)) (lf 136903762043033) (lf 3440993) (lf 1135009369000771642)) (node (node (lf 4362346525) (lf 118754504278072) (lf 4362346525) (lf 4362346525)) (lf 137454927306954) (lf 102258474123280) (lf 14965587976)) (node (lf 516143) (lf 8389615675) (lf 819738702581776408) (lf 122609103093798))) (node (node (node (lf 5033517067) (lf 16376389740) (lf 5033517067) (lf 5033517067)) (lf 6510190609) (lf 3522847) (lf 102261024309300)) (node (node (lf 118757994471572) (lf 134150351192084) (lf 118757994471572) (lf 118757994471572)) (lf 14698520733) (lf 3342701) (lf 113257214492736)) (node (node (lf 11142328850567594819598) (lf 16375447656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7584194665) (lf 102262098051088) (lf 14966128648)) (node (lf 11953940561512599404548) (lf 1711436586065690684) (lf 1117002668952191000) (lf 122609640030250))) (node (node (node (lf 1204243) (lf 4026990600) (lf 1204243) (lf 1204243)) (lf 5570600981) (lf 3522881) (lf 112156629106740)) (node (node (lf 33537050976269) (lf 108856349261862) (lf 33537050976269) (lf 33537050976269)) (lf 843877) (lf 3441023) (lf 117661166862422)) (node (lf 135252682399922) (lf 16913441010) (lf 112157702848528) (lf 14965768204)) (node (lf 119310502125765) (lf 2105583) (lf 1116976278525575192) (lf 14965768248)))) (node (node (node (node (lf 155655) (lf 107759388057668) (lf 155655) (lf 155655)) (lf 7315497035) (lf 8657838145) (lf 963856087936139292)) (node (node (lf 10470203538) (lf 4026990604) (lf 10470203538) (lf 10470203538)) (lf 1777753) (lf 3359063) (lf 109963377377334)) (node (node (lf 1564833) (lf 972885277557686328) (lf 1564833) (lf 1564833)) (lf 66528037642341) (lf 83569326358544) (lf 1117005965339525198)) (node (lf 35738222026805) (lf 66527500640313) (lf 819738698689445912) (lf 122605479460884))) (node (node (node (lf 108861718642823) (lf 115455969452114) (lf 108861718642823) (lf 108861718642823)) (lf 131405532684431) (lf 3244301) (lf 837769590141796404)) (node (node (lf 48932092846101) (lf 134150351011860) (lf 48932092846101) (lf 48932092846101)) (lf 136354006220952) (lf 3162467) (lf 1135017069743407162)) (node (node (lf 6509830169) (lf 107759119401020) (lf 6509830169) (lf 6509830169)) (lf 110016824881924623630630988) (lf 113254932578320) (lf 122607492284424)) (node (lf 96718788228421268288241696) (lf 16980599019) (lf 9297996766251510611992) (lf 14966128678))) (node (node (node (lf 15944059559941) (lf 81367887151112) (lf 15944059559941) (lf 15944059559941)) (lf 1728595) (lf 3244331) (lf 112155286831156)) (node (node (lf 6107144219) (lf 945837292856688660) (lf 6107144219) (lf 6107144219)) (lf 14631403676) (lf 3424633) (lf 7516979264)) (node (lf 133602945163411) (lf 16577896691) (lf 6442975248) (lf 16375341064)) (node (lf 1630279) (lf 140754468946164) (lf 8043708241229526974488) (lf 12818677802))) (node (node (node (lf 10134659219) (lf 6979780616) (lf 10134659219) (lf 10134659219)) (lf 186922480205844) (lf 3227973) (lf 117654187327540)) (node (node (lf 10478020867438799912972) (lf 118753161838634) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106994141370981130044981282) (lf 13423370256) (lf 136352864600160)) (node (lf 31339772813337) (lf 8121147495) (lf 113257214492688) (lf 14966128652)) (node (lf 1663051) (lf 2056431) (lf 85766202359836) (lf 122609640030264)))) (node (node (node (node (lf 106662426919046) (lf 134153572704324) (lf 106662426919046) (lf 106662426919046)) (lf 59928551710733) (lf 3187075) (lf 1134992876326354972)) (node (node (lf 5838921751) (lf 7248216076) (lf 5838921751) (lf 5838921751)) (lf 66526963769431) (lf 3391835) (lf 981884780768084022)) (node (node (lf 1564827) (lf 108858899480632) (lf 1564827) (lf 1564827)) (lf 1621361844068098148) (lf 85765396856848) (lf 119854284406874)) (node (lf 68723570860085) (lf 13872528070709319761976) (lf 918817891967991832) (lf 14965620774))) (node (node (node (lf 1188959098322862084) (lf 134155385634904) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1071978770998018190) (lf 3326229) (lf 963870381587218484)) (node (node (lf 84628054252200188107210772) (lf 81370840236052) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12765696389844703002650) (lf 3211625) (lf 13422690368)) (node (node (lf 10805813401) (lf 118754504278076) (lf 10805813401) (lf 10805813401)) (lf 13429788191944845590604) (lf 7516618768) (lf 6375833608)) (node (lf 581699) (lf 16846315707) (lf 83569326686232) (lf 16375341094))) (node (node (node (lf 9887797112474236461060) (lf 3758440456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 120410953375891) (lf 3457327) (lf 6442975284)) (node (node (lf 12550643867) (lf 134150351552532) (lf 12550643867) (lf 12550643867)) (lf 794719) (lf 3187075) (lf 138546787516480)) (node (lf 133053390676114) (lf 16577880243) (lf 112163608428560) (lf 14965587980)) (node (lf 127007486189767) (lf 1007735) (lf 9298086838244058185752) (lf 122607492366386))) (node (node (node (lf 12013723795) (lf 7248248840) (lf 12013723795) (lf 12013723795)) (lf 103366625961301253300994070) (lf 3211591) (lf 7516979252)) (node (node (lf 270363) (lf 6979813418) (lf 270363) (lf 270363)) (lf 1990851) (lf 13423370352) (lf 927853679867445324)) (node (lf 66524279136281) (lf 7986667575) (lf 119854284357648) (lf 16375341068)) (node (lf 120410416455883) (lf 2023615) (lf 85769423585308) (lf 16376389688)))) (node (node (node (node (lf 4630618117) (lf 1004418179181199434) (lf 4630618117) (lf 4630618117)) (lf 59928551661581) (lf 3318163) (lf 918820092333621276)) (node (node (lf 14429659287) (lf 972885277557686284) (lf 14429659287) (lf 14429659287)) (lf 6510288921) (lf 3539291) (lf 963872580610555962)) (node (node (lf 1826967) (lf 115455700910136) (lf 1826967) (lf 1826967)) (lf 7315742795) (lf 85768349646864) (lf 12818677855)) (node (lf 68723839311901) (lf 136905708437720) (lf 1116976278525083672) (lf 12818284582))) (node (node (node (lf 1006739467) (lf 16375414879) (lf 1006739467) (lf 1006739467)) (lf 7584096335) (lf 3490077) (lf 1116992771199516724)) (node (node (lf 972865490711134356) (lf 891794094777925652) (lf 972865490711134356) (lf 972865490711134356)) (lf 14698504347) (lf 3178861) (lf 112157702848576)) (node (node (lf 10847144907794593103878) (lf 972885278900027460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16040911055) (lf 109963377033232) (lf 122609103093768)) (node (lf 1630403) (lf 9298289549712696230074) (lf 918844285347528728) (lf 6375800874))) (node (node (node (lf 13892706439) (lf 945853783786012680) (lf 13892706439) (lf 13892706439)) (lf 1089988771729391762) (lf 3375425) (lf 112163608428596)) (node (node (lf 12550627467) (lf 4026990630) (lf 12550627467) (lf 12550627467)) (lf 1827035) (lf 3441021) (lf 1117004871196672076)) (node (lf 33538930286613) (lf 139104933028083) (lf 138551887888400) (lf 12818251788)) (node (lf 118211393151111) (lf 974943) (lf 981868288093667352) (lf 122607492726834))) (node (node (node (lf 1946361877) (lf 134154512121864) (lf 1946361877) (lf 1946361877)) (lf 135804250415303) (lf 3195211) (lf 138546787516468)) (node (node (lf 516123) (lf 134152364851250) (lf 516123) (lf 516123)) (lf 7315693637) (lf 83566373568528) (lf 112157703012428)) (node (lf 66524816023577) (lf 16712130743) (lf 702645108243398680) (lf 122605478952980)) (node (lf 120410416439435) (lf 8658067569) (lf 837755296893321244) (lf 14966128700))))) (node (node (node (node (node (lf 90117) (lf 1004418178778546244) (lf 90117) (lf 90117)) (lf 8634058124478159274122) (lf 8658034753) (lf 9150422815860589019164)) (node (node (lf 86321931657363) (lf 134150350864396) (lf 86321931657363) (lf 86321931657363)) (lf 9076798002144061571222) (lf 3391829) (lf 1116992771199598646)) (node (node (lf 1319067) (lf 6979813432) (lf 1319067) (lf 1319067)) (lf 16040911047) (lf 927825091356721168) (lf 981897975981359182)) (node (lf 137451705688242) (lf 16577650871) (lf 702645111196188696) (lf 1004418175557320724))) (node (node (node (lf 4765048839) (lf 134153975357514) (lf 4765048839) (lf 4765048839)) (lf 131405532717255) (lf 3293449) (lf 85769423945756)) (node (node (lf 14429905047) (lf 16375447564) (lf 14429905047) (lf 14429905047)) (lf 136903761928345) (lf 3490145) (lf 918844287629230138)) (node (node (lf 6509830173) (lf 7248609336) (lf 6509830173) (lf 6509830173)) (lf 68727060930667) (lf 4295393296) (lf 12818137096)) (node (lf 1564859) (lf 8255266907) (lf 9150404799263056248856) (lf 122609640030246))) (node (node (node (lf 13624270987) (lf 3758194696) (lf 13624270987) (lf 13624270987)) (lf 7583932433) (lf 3162407) (lf 102262098051124)) (node (node (lf 1946378259) (lf 882786898073387028) (lf 1946378259) (lf 1946378259)) (lf 16980336797) (lf 3285391) (lf 1117005965339246656)) (node (lf 91277957943849737030778894) (lf 8657969261) (lf 13422297104) (lf 12818677768)) (node (lf 112163609419970) (lf 1711438235534458940) (lf 918817893310365720) (lf 122610042732586))) (node (node (node (lf 3422724115) (lf 107756703383560) (lf 3422724115) (lf 3422724115)) (lf 5973254165) (lf 3547567) (lf 112157702848564)) (node (node (lf 10477894764999764770828) (lf 6979813414) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 876645) (lf 3506559) (lf 1117010368754810966)) (node (lf 1107989974220161174) (lf 16913465589) (lf 963883575726948368) (lf 122608834625548)) (node (lf 13490503876) (lf 2105567) (lf 1134990677303492632) (lf 107764957872184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 122608700719172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 5167996941) (lf 17249050873) (lf 85768349941788)) (node (node (lf 10470228117) (lf 107756703383564) (lf 10470228117) (lf 10470228117)) (lf 6510288983) (lf 3408215) (lf 109963377508406)) (node (node (lf 1826977) (lf 107759119401016) (lf 1826977) (lf 1826977)) (lf 13282196226605860044900) (lf 83570400100368) (lf 981902372954128470)) (node (lf 35738222026781) (lf 13872528070710259417176) (lf 837753097467363352) (lf 81371108990996))) (node (node (node (lf 13745036271623) (lf 122609640243282) (lf 13745036271623) (lf 13745036271623)) (lf 1071978770998051014) (lf 3293453) (lf 100059853537332)) (node (node (lf 31338296188937) (lf 134150351044628) (lf 31338296188937) (lf 31338296188937)) (lf 136354006106264) (lf 3309923) (lf 1135009369001033786)) (node (node (lf 4362346513) (lf 134153572483132) (lf 4362346513) (lf 4362346513)) (lf 13429788193594314408036) (lf 117653515960336) (lf 12818251784)) (node (lf 11806492703664705601568) (lf 16980599003) (lf 109961363849240) (lf 12818677798))) (node (node (node (lf 9887797105876965343236) (lf 134150350864392) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 6107619411) (lf 3309867) (lf 113254932676660)) (node (node (lf 6107389979) (lf 1098993767732101140) (lf 6107389979) (lf 6107389979)) (lf 16913219740) (lf 3449251) (lf 136347495694400)) (node (lf 102266796662930) (lf 16846332147) (lf 7516717072) (lf 16376389640)) (node (lf 12027736546106338197510) (lf 1056891) (lf 927825092565123096) (lf 14966161450))) (node (node (node (lf 10403094675) (lf 7248216072) (lf 10403094675) (lf 10403094675)) (lf 186922882859028) (lf 3293509) (lf 117655261069364)) (node (node (lf 10537361557) (lf 6979780650) (lf 10537361557) (lf 10537361557)) (lf 1925351) (lf 6442876963) (lf 138551887888480)) (node (lf 66524279136309) (lf 8121147479) (lf 1117005965339246608) (lf 12818677772)) (node (lf 99740291233317385855918146) (lf 2056415) (lf 109961632186396) (lf 12818645048)))) (node (node (node (node (lf 872488965) (lf 134155385471044) (lf 872488965) (lf 872488965)) (lf 7315497029) (lf 3219847) (lf 109961632546844)) (node (node (lf 10268893331) (lf 16375021580) (lf 10268893331) (lf 10268893331)) (lf 53332287348761) (lf 3440987) (lf 1116992771199860790)) (node (node (lf 1826971) (lf 134153706717240) (lf 1826971) (lf 1826971)) (lf 1925227) (lf 85766202163216) (lf 1117012562409160794)) (node (lf 68723570860061) (lf 136905775554777) (lf 927825091356950552) (lf 105015306240038))) (node (node (node (lf 1188963496369373188) (lf 12818677864) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 6510207053) (lf 3424537) (lf 981884780365135924)) (node (node (lf 119307280507029) (lf 81371108671508) (lf 119307280507029) (lf 119307280507029)) (lf 12765696389844702937114) (lf 3228009) (lf 136352864600128)) (node (node (lf 319523) (lf 7248609340) (lf 319523) (lf 319523)) (lf 13429788193594314358860) (lf 136347495333904) (lf 14965768200)) (node (lf 614467) (lf 16846250203) (lf 83570400428056) (lf 16376389670))) (node (node (node (lf 3154255887) (lf 4026875912) (lf 3154255887) (lf 3154255887)) (lf 133605361344659) (lf 3227955) (lf 7516717108)) (node (node (lf 14698127515) (lf 134150351585300) (lf 14698127515) (lf 14698127515)) (lf 778331) (lf 3219847) (lf 963882483865796684)) (node (lf 33538930286643) (lf 16846315731) (lf 113263120072720) (lf 12818137100)) (node (lf 113812943986823) (lf 1007727) (lf 963853889584152600) (lf 882810542271004722))) (node (node (node (lf 14161436819) (lf 134153706717192) (lf 14161436819) (lf 14161436819)) (lf 103367511432038939215151126) (lf 3227975) (lf 136347495694388)) (node (node (lf 778273) (lf 134152364425266) (lf 778273) (lf 778273)) (lf 133056612319426) (lf 113262784675918) (lf 927853680941187148)) (node (lf 35737953542169) (lf 16712130803) (lf 7516979216) (lf 16376389644)) (node (lf 129206509478091) (lf 1958079) (lf 1134992876326256668) (lf 107764957872188)))) (node (node (node (node (lf 4630683653) (lf 1004421477716131914) (lf 4630683653) (lf 4630683653)) (lf 13758980293) (lf 3178761) (lf 918820093407363100)) (node (node (lf 12282159251) (lf 107759387836428) (lf 12282159251) (lf 12282159251)) (lf 8120901657) (lf 3318163) (lf 102261024358458)) (node (node (lf 1564815) (lf 115455969345592) (lf 1564815) (lf 1564815)) (lf 7315742763) (lf 85769423388688) (lf 12817891336)) (node (lf 68723570810909) (lf 140754200477912) (lf 819738699360550936) (lf 107764957872166))) (node (node (node (lf 1812045835) (lf 16376389736) (lf 1812045835) (lf 1812045835)) (lf 6510206993) (lf 3522845) (lf 102258876825652)) (node (node (lf 972865490711134356) (lf 972858889278554132) (lf 972865490711134356) (lf 972865490711134356)) (lf 138003407855819) (lf 3195245) (lf 1117004865827602496)) (node (node (lf 10847144912192639614982) (lf 134153572778052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 131407344877774) (lf 100063074762768) (lf 122609640030216)) (node (lf 1663171) (lf 2072701) (lf 963880281621315608) (lf 107764957872170))) (node (node (node (lf 113259295359110) (lf 972875381952888840) (lf 113259295359110) (lf 113259295359110)) (lf 1089990970752647314) (lf 3408193) (lf 13422559284)) (node (node (lf 14698111115) (lf 111055640920102) (lf 14698111115) (lf 14698111115)) (lf 1827031) (lf 3506557) (lf 113263120220238)) (node (lf 31339772796967) (lf 138555110105330) (lf 927853678659469328) (lf 14965735436)) (node (lf 8486466157489772093634) (lf 115457138689183988937637950) (lf 981868289167409176) (lf 105015306715186))) (node (node (node (lf 3556974613) (lf 134154914824200) (lf 3556974613) (lf 3556974613)) (lf 119311441649815) (lf 3244363) (lf 109963377115190)) (node (node (lf 778267) (lf 107756703416376) (lf 778267) (lf 778267)) (lf 1892455) (lf 819738698689216528) (lf 1135019264605814860)) (node (lf 11511056563710617616408) (lf 16577880279) (lf 6715317487938654404632) (lf 81370236256276)) (node (lf 129206509461643) (lf 8658067553) (lf 900822190524940316) (lf 12818677820))))) (node (node (node (node (node (lf 548869) (lf 107759119622212) (lf 548869) (lf 548869)) (lf 1679437) (lf 8657969249) (lf 9297996768450533867548)) (node (node (lf 85772108734610) (lf 3758440460) (lf 85772108734610) (lf 85772108734610)) (lf 9076798002144061472918) (lf 3424597) (lf 918844287360794678)) (node (node (lf 1319063) (lf 7248248888) (lf 1319063) (lf 1319063)) (lf 16577781959) (lf 963853888912556048) (lf 113257214640206)) (node (lf 1126004372998078618) (lf 2039929) (lf 702645112269930520) (lf 105013293416468))) (node (node (node (lf 13355835527) (lf 134155385520202) (lf 13355835527) (lf 13355835527)) (lf 113813078204559) (lf 3326217) (lf 6442876974)) (node (node (lf 1253401) (lf 81367618863124) (lf 1253401) (lf 1253401)) (lf 136354006221000) (lf 3514795) (lf 109963645812794)) (node (node (lf 2214797329) (lf 16375414840) (lf 2214797329) (lf 2214797329)) (lf 68727060930661) (lf 13422198800) (lf 14965620744)) (node (lf 1564855) (lf 8255135803) (lf 9297978751853001097240) (lf 122610042732582))) (node (node (node (lf 13624369291) (lf 4026630152) (lf 13624369291) (lf 13624369291)) (lf 7584096273) (lf 3309863) (lf 1135009369000722484)) (node (node (lf 1946378251) (lf 1098986071150592020) (lf 1946378251) (lf 1946378251)) (lf 16980222109) (lf 3482023) (lf 117654187327552)) (node (lf 1466419) (lf 1990771) (lf 112155286831120) (lf 14966161416)) (node (lf 13423386818) (lf 16980599029) (lf 918817894384107544) (lf 12818645034))) (node (node (node (lf 5570207763) (lf 111055640920072) (lf 5570207763) (lf 5570207763)) (lf 186922882973764) (lf 3178821) (lf 113256140750900)) (node (node (lf 10478020867438799962132) (lf 4026990634) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 876647) (lf 3489947664) (lf 119860189986906)) (node (lf 135252682399894) (lf 2023543) (lf 981897974504865808) (lf 122609640030220)) (node (lf 14497161414) (lf 2105535) (lf 819740897712701468) (lf 122608700391480)))) (node (node (node (node (lf 1204359) (lf 134153572483135) (lf 1204359) (lf 1204359)) (lf 59928551710789) (lf 17249042680) (lf 85769423683612)) (node (node (lf 3691192343) (lf 118753161838604) (lf 3691192343) (lf 3691192343)) (lf 8120901719) (lf 3424599) (lf 1117002670965456950)) (node (node (lf 1269911) (lf 107759387836472) (lf 1269911) (lf 1269911)) (lf 1621357445551800420) (lf 1116976278524854288) (lf 117655261151318)) (node (lf 68723839311931) (lf 13872528070710259286072) (lf 83567179104280) (lf 122605479493652))) (node (node (node (lf 13745036271621) (lf 122610042863704) (lf 13745036271621) (lf 13745036271621)) (lf 999912930287337614) (lf 3326221) (lf 109963377033268)) (node (node (lf 48932092846089) (lf 7969795161945964691476) (lf 48932092846089) (lf 48932092846089)) (lf 12765696389844703002698) (lf 3342691) (lf 112163608428608)) (node (node (lf 6509830161) (lf 134154512121916) (lf 6509830161) (lf 6509830161)) (lf 13429734148749317144652) (lf 119852807651344) (lf 14965735432)) (node (lf 11806492703664705568800) (lf 16980598971) (lf 918817891968090136) (lf 14966161446))) (node (node (node (lf 9887797112474236461066) (lf 3758407688) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 63228026216531) (lf 3359023) (lf 117653516058676)) (node (node (lf 10537361555) (lf 972858890620960788) (lf 10537361555) (lf 10537361555)) (lf 16913105052) (lf 3506553) (lf 138546787385408)) (node (lf 133053390700723) (lf 16443662547) (lf 136347495432208) (lf 122605478772748)) (node (lf 12027736550504384708614) (lf 1056887) (lf 927825093638864920) (lf 16376389674))) (node (node (node (lf 12013707411) (lf 16375021576) (lf 12013707411) (lf 12013707411)) (lf 1761367) (lf 3342661) (lf 119853210615860)) (node (node (lf 10805813397) (lf 7248216106) (lf 10805813397) (lf 10805813397)) (lf 1990887) (lf 6442999860) (lf 136352864600176)) (node (lf 35737953558553) (lf 8121147447) (lf 117654187327504) (lf 14966161420)) (node (lf 99740291179273090748661770) (lf 2023663) (lf 963856087936040988) (lf 12818677816)))) (node (node (node (node (lf 1409359877) (lf 1004418178912763974) (lf 1409359877) (lf 1409359877)) (lf 5167947789) (lf 3227907) (lf 109961632677916)) (node (node (lf 10268893319) (lf 6979813388) (lf 10268893319) (lf 10268893319)) (lf 66526426882073) (lf 3473755) (lf 1116992771199991862)) (node (node (lf 1237135) (lf 972888576092618808) (lf 1237135) (lf 1237135)) (lf 7449976939) (lf 918820090991050768) (lf 136347495825504)) (node (lf 35738221977629) (lf 141303956283609) (lf 83569326587928) (lf 12818251814))) (node (node (node (lf 1188963496839159814) (lf 14966161512) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 7583948877) (lf 3490073) (lf 100062001020980)) (node (node (lf 119307817394325) (lf 134150351159316) (lf 119307817394325) (lf 119307817394325)) (lf 14698569931) (lf 3309929) (lf 138551887888448)) (node (node (lf 352291) (lf 909834884116725828) (lf 352291) (lf 352291)) (lf 7584210991) (lf 138546787024912) (lf 122608700391432)) (node (lf 680003) (lf 16846250171) (lf 1116976278525181976) (lf 122607492284458))) (node (node (node (lf 3154239499) (lf 891810587452260360) (lf 3154239499) (lf 3154239499)) (lf 1089990970954113218) (lf 3277113) (lf 136347495432244)) (node (node (lf 12550627475) (lf 3758440486) (lf 12550627475) (lf 12550627475)) (lf 778327) (lf 3391869) (lf 112163608592460)) (node (lf 31339638579221) (lf 16846315699) (lf 13422559248) (lf 105015306240012)) (node (lf 127008023060679) (lf 1007711) (lf 963853890657894424) (lf 1004410480989077554))) (node (node (node (lf 7748434236364146507923) (lf 134153975185416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103367511432038939215052822) (lf 3293511) (lf 138546787385396)) (node (node (lf 221207) (lf 134152364458034) (lf 221207) (lf 221207)) (lf 7315726437) (lf 113257214492707) (lf 963882476886474828)) (node (lf 66524816023605) (lf 16712130791) (lf 136347495694352) (lf 105013292875796)) (node (lf 113813212455051) (lf 9445859000902036996286) (lf 6863008536317934354460) (lf 122608700391484)))) (node (node (node (node (lf 1105927) (lf 122609103339594) (lf 1105927) (lf 1105927)) (lf 13758972100) (lf 3211529) (lf 927827291588378652)) (node (node (lf 14429642899) (lf 134153572483084) (lf 14429642899) (lf 14429642899)) (lf 136903762043081) (lf 3375457) (lf 102262098100282)) (node (node (lf 8191210140627507527822) (lf 134154512121912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7181262891) (lf 3490037776) (lf 122605478772744)) (node (lf 532543) (lf 140754200461528) (lf 900819991233216536) (lf 122608700391462))) (node (node (node (lf 2885787659) (lf 16376127596) (lf 2885787659) (lf 2885787659)) (lf 7583948817) (lf 3359007) (lf 109963645501492)) (node (node (lf 118757524684948) (lf 81370840268820) (lf 118757524684948) (lf 118757524684948)) (lf 9224371956382669815962) (lf 3244397) (lf 1135019264605519936)) (node (node (lf 10994736881380117200906) (lf 134153572810820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7584211053) (lf 1116992771199516688) (lf 122610042732552)) (node (lf 1728707) (lf 1711438235534573676) (lf 109961364111384) (lf 122608700391466))) (node (node (node (lf 18143082815497) (lf 97863514603528) (lf 18143082815497) (lf 18143082815497)) (lf 5973368901) (lf 3440961) (lf 13422690356)) (node (node (lf 14698373275) (lf 7248216102) (lf 14698373275) (lf 14698373275)) (lf 1827023) (lf 3539325) (lf 113263120351310)) (node (lf 31339772698647) (lf 138555110105330) (lf 963882476215304208) (lf 12818284556)) (node (lf 8486466154191170060422) (lf 2105595) (lf 83570400690200) (lf 122607492759602))) (node (node (node (lf 1946329093) (lf 16375414792) (lf 1946329093) (lf 1946329093)) (lf 135804116164807) (lf 3293515) (lf 918834384642506806)) (node (node (lf 188431) (lf 108856349261880) (lf 188431) (lf 188431)) (lf 7047274567) (lf 83567178874896) (lf 963883576398102606)) (node (lf 1531963) (lf 16577880247) (lf 6862891440528599253016) (lf 1004410478975811604)) (node (lf 8634058124478226456770) (lf 8658067521) (lf 7896044218846057807900) (lf 16376389692))))) (node (node (node (node (node (lf 90119) (lf 122608700686404) (lf 90119) (lf 90119)) (lf 5167996997) (lf 8657969217) (lf 109961632284700)) (node (node (lf 10201768082) (lf 134152364376076) (lf 10201768082) (lf 10201768082)) (lf 9076798001593970114710) (lf 3490133) (lf 963880283634581558)) (node (node (lf 1319055) (lf 16375054392) (lf 1319055) (lf 1319055)) (lf 135255904018630) (lf 981868287690473488) (lf 1117005965339394126)) (node (lf 137451705688218) (lf 70926621024313) (lf 9297861658262689251352) (lf 81370840555540))) (node (node (node (lf 13355901063) (lf 122609640210514) (lf 13355901063) (lf 13355901063)) (lf 131405532717199) (lf 3178765) (lf 7516618798)) (node (node (lf 31337759285257) (lf 81367887298580) (lf 31337759285257) (lf 31337759285257)) (lf 119311374549144) (lf 3539297) (lf 109963645943866)) (node (node (lf 4362346521) (lf 16375447608) (lf 4362346521) (lf 4362346521)) (lf 68727060930637) (lf 112155286732816) (lf 105015306240008)) (node (lf 11806492703664705601592) (lf 16980599027) (lf 837753097870065688) (lf 12818645030))) (node (node (node (lf 111061010333835) (lf 81367618715656) (lf 111061010333835) (lf 111061010333835)) (lf 1513271053890732108) (lf 3162411) (lf 13422297140)) (node (node (lf 3959660571) (lf 1098987170662236180) (lf 3959660571) (lf 3959660571)) (lf 16913219788) (lf 3252619) (lf 119853210615872)) (node (lf 92487031319405306755432466) (lf 7718199347) (lf 113254932676624) (lf 16376127496)) (node (lf 13691822274) (lf 17249050869) (lf 9150503878454858579992) (lf 14966128682))) (node (node (node (lf 5570453523) (lf 118753161838600) (lf 5570453523) (lf 5570453523)) (lf 186922882973716) (lf 3195205) (lf 113257214492724)) (node (node (lf 10478020865789331144716) (lf 107756703383594) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 942187) (lf 4496719888) (lf 13422690400)) (node (lf 35737953558581) (lf 8121147507) (lf 113256140750864) (lf 12818645004)) (node (lf 14497161412) (lf 2056439) (lf 837755296490618908) (lf 122609103093816)))) (node (node (node (node (lf 1204363) (lf 134153573490756) (lf 1204363) (lf 1204363)) (lf 42336231399437) (lf 3162371) (lf 1116978477548437532)) (node (node (lf 5838675991) (lf 6979780620) (lf 5838675991) (lf 5838675991)) (lf 5973401625) (lf 3359067) (lf 927841585239539766)) (node (node (lf 1269903) (lf 134153572483128) (lf 1269903) (lf 1269903)) (lf 1621361843598311524) (lf 1134990677302771728) (lf 1117010363385905238)) (node (lf 33539064504349) (lf 13872496543862660726840) (lf 109961363750936) (lf 12818137126))) (node (node (node (lf 9739988966106397196292) (lf 118754504335448) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1071978770998050958) (lf 3277077) (lf 918834384642424884)) (node (node (lf 84628054144109948558278664) (lf 81367887446036) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12765570287405265141786) (lf 3178857) (lf 13422559296)) (node (node (lf 6510092321) (lf 118754235842620) (lf 6510092321) (lf 6510092321)) (lf 13429788193594314408012) (lf 6442876944) (lf 12818284552)) (node (lf 565315) (lf 16846315739) (lf 927825091357048856) (lf 16376127526))) (node (node (node (lf 9887797112474035109892) (lf 4026843144) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 63228026183699) (lf 3440943) (lf 119852807749684)) (node (node (lf 10537361547) (lf 1098997066267033620) (lf 10537361547) (lf 10537361547)) (lf 1826911) (lf 3539321) (lf 136347495825472)) (node (lf 133053122240658) (lf 16443662515) (lf 138546787123216) (lf 12818104332)) (node (lf 118211393167559) (lf 1056863) (lf 9150512885654113337368) (lf 122607492333618))) (node (node (node (lf 14161191059) (lf 6979813384) (lf 14161191059) (lf 14161191059)) (lf 103367511432038939215151174) (lf 3162439) (lf 119854284357684)) (node (node (lf 87971467575444) (lf 16375021610) (lf 87971467575444) (lf 87971467575444)) (lf 1990891) (lf 13423370336) (lf 138551887888496)) (node (lf 66524816023607) (lf 7986798679) (lf 117655261069328) (lf 16376127500)) (node (lf 99740291233316286277107722) (lf 2023647) (lf 85768349843484) (lf 14966161464)))) (node (node (node (node (lf 4630585349) (lf 122608834904134) (lf 4630585349) (lf 4630585349)) (lf 7315496973) (lf 3293443) (lf 1135017067730141212)) (node (node (lf 12282175639) (lf 909834881834975244) (lf 12282175639) (lf 12282175639)) (lf 8120967257) (lf 3490139) (lf 109963645550650)) (node (node (lf 1564823) (lf 111057922768952) (lf 1564823) (lf 1564823)) (lf 8255283307) (lf 927827290380009488) (lf 107764958093380)) (node (lf 68723839311925) (lf 140754200477940) (lf 83570400329752) (lf 14965735462))) (node (node (node (lf 1188963496839159812) (lf 16376127592) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 5302231057) (lf 3391773) (lf 100063074762804)) (node (node (lf 87971199107220) (lf 882786895388966932) (lf 87971199107220) (lf 87971199107220)) (lf 16846119115) (lf 3342697) (lf 112156629106752)) (node (node (lf 417827) (lf 945863681135755332) (lf 417827) (lf 417827)) (lf 16040943823) (lf 100059853537296) (lf 122608834625544)) (node (lf 1614019) (lf 16846119099) (lf 1134990677303099416) (lf 12818251818))) (node (node (node (lf 13892706443) (lf 909824986230177800) (lf 13892706443) (lf 13892706443)) (lf 981902380672499858) (lf 3350935) (lf 138546787123252)) (node (node (lf 14698111123) (lf 134152364376102) (lf 14698111123) (lf 14698111123)) (lf 778319) (lf 3416479) (lf 112163608723532)) (node (lf 33538661834773) (lf 16309182643) (lf 13422690320) (lf 122607492284428)) (node (lf 127008023109831) (lf 974959) (lf 9150548914451132366872) (lf 105015306682418))) (node (node (node (lf 1220629) (lf 972892974139195400) (lf 1220629) (lf 1220629)) (lf 119311441748167) (lf 3162443) (lf 136347495825460)) (node (node (lf 221199) (lf 134152364818482) (lf 221199) (lf 221199)) (lf 7047258181) (lf 702645106632753168) (lf 963882477960216652)) (node (lf 66524279119897) (lf 16712130775) (lf 136347495825424) (lf 122605478920212)) (node (lf 129207314800843) (lf 8658067577) (lf 819740898383806492) (lf 12818645052)))) (node (node (node (node (lf 2617319431) (lf 111057922941002) (lf 2617319431) (lf 2617319431)) (lf 1695823) (lf 3227913) (lf 927827292662120476)) (node (node (lf 12282159239) (lf 111057922768908) (lf 12282159239) (lf 12282159239)) (lf 119311441666201) (lf 3408225) (lf 1116994970222854202)) (node (node (lf 2214830097) (lf 118754235842616) (lf 2214830097) (lf 2214830097)) (lf 16040943819) (lf 100059182432272) (lf 12818104328)) (node (lf 516151) (lf 8389615707) (lf 819738701508034584) (lf 122608834625574))) (node (node (node (lf 5033271307) (lf 16375447647) (lf 5033271307) (lf 5033271307)) (lf 7584096333) (lf 3490079) (lf 963872580610506804)) (node (node (lf 118757994471574) (lf 81371108704276) (lf 118757994471574) (lf 118757994471574)) (lf 16980336845) (lf 3309933) (lf 113256140750912)) (node (node (lf 11142328850567594852366) (lf 972892975481421906) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 70926084186217) (lf 1135007169977434128) (lf 12818645000)) (node (lf 1613893) (lf 1711438235534573628) (lf 109961364242456) (lf 122608834625578))) (node (node (node (lf 1140957193) (lf 134152364376072) (lf 1140957193) (lf 1140957193)) (lf 5973368853) (lf 3506497) (lf 138551887888436)) (node (node (lf 1286173) (lf 16375021606) (lf 1286173) (lf 1286173)) (lf 12987084341976450662432) (lf 3383707) (lf 117661166731350)) (node (lf 104465887019158) (lf 16645005554) (lf 112156629106704) (lf 6375833612)) (node (lf 8486466157489704943750) (lf 2105591) (lf 1116976278525444120) (lf 12818284600))) (node (node (node (lf 3557007381) (lf 81367618715660) (lf 3557007381) (lf 3557007381)) (lf 9076798002144061571270) (lf 3178833) (lf 100062001102902)) (node (node (lf 778263) (lf 111055640952888) (lf 778263) (lf 778263)) (lf 7047274535) (lf 109961363521552) (lf 963883577471844430)) (node (lf 33539064487979) (lf 16577781975) (lf 702645109048705048) (lf 1004411578487455764)) (node (lf 8634004080183119200394) (lf 8658034801) (lf 837755299040804892) (lf 909834883244310596))))))
set_option maxRecDepth 524288 in
private def p13660 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x278604c80b893bf010c10e49b387f626ca4eec08f06d609ca4edc2970b81260605182868e2b0dac1c64709873e26022bbc0d1030d15d614c89988ad715ac38a857704761c222b5c56b048a08f4383456b8aea08e42b5498780ae261a4ecc2ff139327240e044e3825e138a4ebc0d1131914f60b3853c93ab0d3c1af49d3803e04ea04dc09b02bd052e036814a93a3028c14249cf81320a124d9c9b305bd10ee21d83be939b026426549cb885a11b24e4c30f138f104c23349c58532269a4e1c43308ba06b24e0c1d3045926fe177835e937b124424f40cd819a033c00849bb81a22612260c42d098126861bd83f486a30d441fa49578332268233bc2db12ad19ce0418010888310b422045338cee14cc33949b9882612ea299c2450a6526de08a80b6936b0edc15e49b3893e12ac1df49b1812e058a21dc43b09b926be0838115017126b604b816493430ff40d542b381920e7c159499788ae136a4c3c1f5008d25de0e7822c92df01e40724961839e08c44a9c3ed0509138e20481aa886b10d422f44e181920e7c26fc24b0561135e1cf82b089ab045405f446b88d610fa268c08f01610f6e08083da8997073c14244c787f60b7a262c07306ae0542261c00d011105260d28148885f0b4421744ad835e2582252c2d3132d126e2008976892f0b4c4d044638082254a0e3c1bb038d07b60d08986839b06bc4b741ad833a06b209fc1a1027d06c60d881cc827704cc09d4139826604e20a0c1a10281051e0d981ec828706840a14137826e051a0d4c19d0351069e0ce81a6838306bc0e041cb8362072a157c2d3055d0ace16982b2855b0b4c156441788c6105a230c46308c104062528100890f12942434439894a10e222bc4a5092d10d62528434885b115c216442588ae1092005c49b001510ae24d842a88a31314228448589961212246c4cb091912ae26b84d48923135c248448389ae120a247c4df091d122626f848888ab130c22a447b898e11ea214c4c708510ba626882e8881f134420743db89c60f6a254c4e107b50ba625482e8888312b4174443f89560ba2080c43f0201105e22081008017105c0054415882a002a207c40f00150ac616982b084df0b54137427385aa09ca138c2d504e109d616a827483df06cc0f741eb836607aa16fc2d105bd269e09789a6875b068c1d6497d85b625f24c6c1a3131926460de899092d710244b542038376080a0fec1bb03f908b616e822c84570b74115423185ba08c20b0c1a502c105960d281648307068c0c141818346060212bc1bd04ad07760dc81dc850f0b6c143428585b60a12141c2db0505057e0d2815e82c706940b141df8372077a0edc1b903b507fe0dd81fe840306ec100425b837a096a13fc2db04fd0a0616d8280857b0b6415e4255837a095221ec2db087911f60d2847c935702c42508433899610ca4d4c0d101dd269e168840905bd156e11f855a934b062c4cc4259837a09624d1c401052e266c09184a701ca10ee231843a933304bc4cc49a181960e9412582b0875b0eb40c145d385360a5c14685d2933f069404b815e933b1284264c4cb0991266e168812305bd09661ab8258925b2304496826112550966039825893330b4420482df12da06aa4cbc0c904960aba0c2c1a303092656081810d016d071e10d81c69327042c08c80b6932301bc12d498f85b60aa212ac2d905b609524c6c3ad0309262e0de8258931312d4211c49b0845261e0298140830f068c0c3498583460eb40c3465587ee0efa31cc2f7061d04f609a803d027916662d185898b12166431581790c7116660b681710ca916262d185990b1205bc2c6498387ce0f741cd498187f20efa4bec0990505254e0d9831d12a625f24bfc1a306960d3c0c1497d826a010409e446b893611aa4bdc103021a02fa218c45708610ee617582ed077125e603f80e492ef0a5c16f4975866a0684029813e92e706bc10982f9038125c601e8968818306e416e82db03bd02f605e81050181107620e846692d706744b5496f802e07020a4c0110d0605240b1455b848a08e42ad444d89be113221bc4d7086d0ea604c80be874f0ea41d382f2863f0c7c19d496d88be128e25284a292d704bc0d644d386920bcc1ba835e883b134c20e439d814a00ca1ccc39d07be0e624b4c013042e017c025496785d212e426884a892cb0c64196496386360cb24b0c1c10662257e23484bd898e12f24aac341061911f61c180a302c511de1a0832c887b0e0c0518282885f048c08082df087a137c24e4333898610ba197c435094a1332002c20900090b8e19982e3065d01ae03580690239070e0db81c2800b00140018954845f0b741174475888a126c23a4447866211f4223446f89a211da208c41108dd25760db81c692b713442234959801e0222238c47108f1255e04c811c8963001400082fd0395104e20984b088e3104c2384955863207b20e2c1b70389254e0f68419089511f626884b88833106423e444389a2110a229c4530893131c224495180de02224a7c09d01420042341c09f01360042049c095012600420d5c19d035516d6036814e8b47168c2da817702d6166a2dac5a30d0605a42da45a382ea059c0b985a2929b0a6414b85d78516175a4a5c06d069e053a4a4c131012e02fa4a3c903068224124a2c6d5048a15424a1c6e70482155a0d4c12f0351) (q (ReplayFast.packedGroup 6 0xc6c01e8219003204da126c21900320bd44ec87908407271c31c41fd8432006417a81c1049a11a209ec005041a04f417b81c7101504f610680050f1a27fc41587cb02fa0b6416e820303fa0c4c4ae880b003204f42328215038104f609a813c84070c2c102820d000a080c0e0821b1015080e233841308da10b4102878d02fa1f2c16c82dd061e0e14420835f05de1e9c10180df12b105f617f87ac827b06d44ad82e9027a0d1c0be87dd0aca2102126c4bd08ed08462b287b4841f0b6c16c839c83df08840e541b39396013a09bc2d90421019e17a8954800b09340d9813700ce001439c406793fe0fac08981870e4a1cb439d87330aca019c3944005849a06cc18c803f03de04dc39a8219000a083417a82d9041e08462368469085a12f4027833101be176a09bc24d03de00140d989ff041a0fac08983290422200c40987f5030e1ef43f285650faa019e033834702a605fc09b4211841a09340d98211063200fc00282f505b20734256846d077610b4504432985ea1d044008219039a11b4233842508261f9c31c83850712206c4c780a50e3e1e820f7c005036627fc10682db05b2257410281ef065220641a0805f073b15c4125856e865300fc17a858b098225a20f7c2f505b61ce439d803f06320d042c584b9097e11bc21589ef03de27cc11d824b0e1900160098739002600640d98735041a0f8c1f782dd038a1cb4002873703c21cf41cd83890ad506ce0d9830b80261d120d9c7451042083401f81b307d6046408983ef0616110c3f781650f5a27c40ad87dd030e052a185c3290fde1eb4099839d00c201b400587dd088a0c2a1cec41b06520e740434329803e1eb2185c15b13e1095617f830c841f209410781c0849f04bc20481ad12da269a126c781049e06cc106878905b60b6416e820b04421e3417a8319068227bc27a87030dfe11e42378419082612e421f830b06520d141268385077609541ad88ca849f1e04106877f0f521e343bb871d003e004c20f8783026600fc0d9878905ea0c6412784af12a9093e207824f05d11ea638e820d05b21e3402f83410ae1044600f8013038211b421281108f130bfc3bb476990620e243f8474185fe1e822e4c2ff0f3915961a7806d02a1158e1c584c90951083610680a50ed220d42b1808b01be1ea43a0801f0026017c4fa8a050061158e2b1882d107627f4413825f0f11158e41d8563100e27f4413820d014a0b6c15381e10e82205c0e38769103a0b1e02f8221058d158e10680a5140e1e24043808b00da037c3ec87690ff220d400c821908961f1a0e5c0230602072a20fc2db05b2095c12a800d05c30bb406042c785b60b6416e856304961592106c83505c2201c17c82c7103a083418c8a01140e1e244ff882704961d0400b81cd08ca11b4237842503de001c01942e19076282c4168741058e207441a83190b9225740e282050546078440b822100420d8c1dd82e10066004c3b442e18836107c20884bd03960b841984a0b8b9204640858289017d282616580df009d0b1e16d82d9058e209c16e8a090406003c12b4a09858e209c1778254858f1da42e48a090f1220d41f581130ff2061c50587c705b20b1c16582050436037c04188070032112c3ec8151069e20ea505c8350f8e0c6c1dd81c7100e006417c82190959282613081c7100d176e1dd82ca8b93280450488270b920b6412585db0bb1172616c82dd049617222edc2390bb5282612a834d1075280e1a7836094030b6c16e8a011405281e130883b13fa209a502c429083d280e16d82dd0dfa1c3411e856c9403280411c82450ac5280616d82dd0dfe08ec2b749ff85b60b644fd49fd869a09524fdc06f04ad27e61db80dd030d27de168849b133a0e32229c9c7061904de09b845313d9259e4b38477842e11da4fac21700be01424f9c03f0422012a069c0d30579162e18c83410b1504e617f801f027127be01f831913dd1dd617e877493e30bfc4e949ef8422051a4c5c219038126061c1898081b303640c0498982b61fb2407c461099d1eee20187af871a1eae267846103591e3e0d181a50f1d1c7e00f8032828b051438f477580421dd2258c2fd12a911c6018898906190016110800508e212c23cdc471028d112e4f7844b08561e9a3ccc34d13151e560bf87ba8f27005c2368467084a104c01981710c711dd611081ca865f0cbc058474f804200ca38fc1a3034a203c3c787d28b1708241964447863a051a175c2eb03fd044602f80308213042438f80130e9d042622387750f321e4c08b81a30212044438f80b70f2a029c2c6858b031603bc2bc4793834606940ab87af0f261e3e1a7814c8c8b062c32244478f5e27c43d5879b088e1e3c06f874f0f4f00f40274447834a068c0a58793022e042404584470f2a02fc15187990f1e05fc0a9863c888f1eac3cd81a50346052c3c983630f1e1eac18d83bb0e9e1e9c3cc82f5088e27ba3cdc20512ba1e6c10c874e93e31eac213895b0e9e1e640d281a302961e4c3c789ef82fe27b618d813c8be708fc121852e8bcf17a42f3818d0be527ae037808693d318b42c7816d0c8d279e02f84f893bb0d344c84295852a277236ec6dd0c8e063431e46dd8322065c34b45538dba154c36d823d0aa9154e12282390aa51b762ab86dd04761b9a1a8c35506a127963248523048219424f1c10d0579) (ReplayFast.packedGroup 6 0x7ac3b1834d0a2f0fb428b82008ee3207c10388088ec70fb43b187568413082410987fe8dff073c37f83ed04551d3637a874d0ad91db606b801086330c64378476387d2088c4f182828ec3043c11282bc8eaf0a0413f811507da08c23a8c115050d1d3e06e89b48db70b5c16886da87670ebc1d982f28e9b090c386474b85a60b44372474987da088c143447f84f6089408e43198e0a090c2b3424780be1d020f5c8390e961d2441181eb08fe0b5c168883f0682091a0f5c2d705a611bc0f58319107d1d263a481c710211d2e3b88217107d1d263a480170e961d34018801f0f611d36212846d12e620fa3a5c05f0ee10c461c483108e83004c018473d85fe007c23287930886274a332c245047a199239dc35904011ce60d2837907e90a161bf828486a70dec1fa8353050d0d2e1a5834907e91cde095873486e70dd41b982f28e6b0dac3dd4435886a1c0a129c40102ea1eac0ed403786ee0a1201ac2530579000601b800100690c1618283f48d531b7435446e9825606aa354c6b503121aa209dc12b02751b8e19e83bc8da306e439a4405880a0fec36844ad870612b236fc6df0dd20a2c371473586060bca105c20b0426085c10488968e671ccc109821711151cce486821511211cb620082de8dbf0a5c36f420b8e5a082c10a89348e5b226c103889e8e53073c174472585161752390c08f04e1111e02084468e3f0bfc033471d921e098448e46df851a1b7a387c2ab054a0264143431f84460c7a1abc093017d01ce1ab80728baf0a7c1d4458d82e216320d6c12702f21c0a09dc403027606b21edc3db0bae16f2381c407035902be09380ae83fb100c1c2836d03fa1eba34ec36b04dd11060868115008e024a1c7c297136504ee407838e8047008c09d4369832e1a721b3c36706d21102308c1cf050d11160c781910c2108de11b87048017002c222469d83221a722a2c5450a951bfe14f89cc8a8b08fc2a2469f8d3e16aa039c07304b514f629e854d8dfe15340bb84fc8dff05cc0ba850c8a7b14cc291817909f111de29e84770a9914f629e817502de147a29ec53d0a651b2612282410d711b060ec80288baf0a6c2eb41d383a600a234fc1770c8d1a5e0c7869e8d1b063c34b468784ee078a333c30303bd183630086530d3a063c30646558d621bb40bc85be88cf119c329463982ae23ca0a4c08f011a1a1a04fc09f029118160c48195032e1812319c17902ea163a318c1750d19180e0ca81890c05180630085f10316190a300c195031218022f6c29f139d160e2c1807f0b29175e14c86e88ba701e44d144af82ea12ba19dc2ed05de0cea2e4c45b07a212ac32a458d811a0db4197458b82e614ca2b9c08d0799031e063818f12f115c609482e684030ce4100456f9192097446145699242242410c888c8a2f06f40dc827e879b0a6409480791356266a1d2c3a501960ac21c8c34d06bd0e3e1c883cd071d144e0918512809b065c026432f865e0e3227ac09104e512fe03c807b0be112e6125827289630a6c37644af832a0132256c0a302c903a6248845a81cf039c07880e889370924133400b818a002a23cc6670a6208ec33844778a6e05ac29144678b6605dc36742338ad215cc119856088a71b0411d86c8887f0db417343db8532276a028c36d011a0f6a026c9a712da06a2001c0510006013220ec0170062073620e81cc8857114c0e042f185ee27220a4c2f10291107e17c84ac85cf0fdc17342118ba6084220cc2c512b90e7617a84b0868f0bd42c5433785a2126a04fc09f02c90ca60908956835310240d4431385ee0732185c06b01110bee0fa805704590ba61c189d085cf0a5c4fb42e1804a04720a8c35102a102c609380b083b70a440ed42d985b201fc03c858c85b315fc03d85e8858f06240c585ee84af06240c585ec842325342ef894d051e1c3a100c33705e5011602282b9040107f60b7816d0bbd076e200871481830a8c1af400d826e0304006881300ee098c0be8830801b003406082610f39030605481db018227f439087a3068207f43a841db83b602a20bec3e305b60fbc0be41db85ba1d2c0e38773104a210402f8221068215a20bec993042103064fe81c70eda1d1441582c7104102a63cf8137083e1e8c05482610f4a04f43ce40a984be1ecc006c9fd0f45001617f80050232042c006807701760bfc3d2879701520fbc1f1839b0712177c16d85d6800b00143a8400d849a1e244c9800d07c60fbc4c7839705fa27f440a82ff0e421d8c107817c801b0bfc17d82db05b20b740ed80c103c200342e4826104ae1e8a126c077026d08461cb82a8826f00143a6811907de1d6c0b28751026e1dca09ec1e1038904de4ff876505b60b644a587610eae054c0ad8633049618c200ec5190a2e08e428d4005800a083409e801d0ef20bd40e3877d0032086409b420f868207f602f820e803b083409e82f5000a071c4ff81fd049a0834002813d038e00744ff821104ba1f02108c20d05d204f20fec2e703fa0b8200ec9ff003a0b8410882e90f8108461a3821105d21f32108c3eb02260ba40c3821085c327fc1f5811310060d1c40987d5030e159200ec9ff05ea0074126c7bd0b92200c09a831b036a259a00ec2f50032086417487c3049a0e144c780a503821c9423684250f9a1d3c019835f0f7e007417042e98432006417a81378382))) (q (ReplayFast.packedGroup 6 0x48408f854887570af41d582cc836f06dc2744435824e10d405844ef86e213d2274c4e909e20914277456f80ee099a0dcc37902c906de0db81b903c5073600b81cc8adb092c13980f509ad05c61b681710ae10e3e1d0812f071d027627a809d092d13d612584f48353065c0ba81a88a2f043405d44f3873e0ff41df416186f2058225fc0d1030105ee0cf819d02f5120e25f848289c31cf418944dd82ea1cda0e6c1cd0065008e1808022899f0e5c265c3e707910fee09183fb051613844de82de8503026414f8280897f0664169448385a61814322438f831a0e3a23fc8b11216098448c443b906608643b3442b897e161403f859687b30de41d8c40b07350d6e1ad83b102da05a432943d585321c32026c28b00990f3e1f683e107350ede33882410a610ed62db81910b4d0ec62cb81670b650e8e0cd86a086b718dc2d081730d010d2610a801903810cc600d81c0865f0bdc17f842a863308ec2e6428381320ddc15082828407080c18942e9856a01ca16dc3b50309096e1a682b504b50b5e15180bc85ab0de44d642d38bce181422285f885a30d341b042cf85b6268215dc9d7030a0ec41b042b985be09ac13fc483093d051e15882af0746051a13ec8b304c2243212ec71d116907de0fb88a304262272128c07313010826104858b0b8d08260ba81790b2107f609389c283ef085410b893c83d716b433e81690c91076617c82f71281075610b8213113106f61bc8162828b05143e981090fc6056c0d181a5037a1fcc0a98628837b1e543f940ff81fe233449c8261127d03fe2b7826304be24da07dc12702561422079c31b0661034e09189b2813b12442454085869a25f201bc2d705a2034c104861d006e172c03c808b0f0e1c141a0878a806f0b5c16880d3037a0b5437e8037053a0ddc1698701041225f41288089006e0b5416882d701a61bf40de829d017900de16a82d105ae034c37e81bd041218740f583d901e603fc1e78707006e04341af834f069a0d24141829f0b9607f404e403785ae0b4406982d30e0213cc16a86fd006e06f40ea83b303d6021407d827703cd03ee0f580d305ae0b4c168870105aa1bf42798037037a07541d98085057a03ec16b82d101a61bc40de82090c3a0b4c380825d03ee1c12042c95d010a071c15e4085869a076201bc0d30aa60b4406982d70412187416a86fd03d60f6407980ff079e00dc1a68349130217b413f868f0b960a7413e403785a2034c16b82090c3a0b5437e81eb04ba021404c803706bd021616b82d105aa1bf4174868f0c3a0f6407980ff079e172c042827d84fa1c1c04ec07905360cba042c2d105ae0b5437e82e90d1e172c13e861d006e027403c80850ef509f60b686be84bb0b5416882d70dfa0f6407980ff079e0a2414e829f0e0e172c03c832f02e212b4347420985ae0b4406982d30e020b0418c41fd82e211f434741bd8db6034e06981bd03d60f1c1b041f78ee609720dec2d1037a0b4c06983df07c207ac1a682d50e161ddc0fb41bd81a607ac1ee83e1069a07f40f882d505a206f43a641fd84561d8411741bd81a607ac1a683e107ba0f7c16781f7039e1d8411782b903e206f40f581c3078e0b4437386eb0daa0c9c12e41bd878e0f941ca81bd059907de3a88230837b073c23f8131055506ee0e7875681bb03743a7825903ed034e16a80d305a206ec3108669037a15b4398805f0ebd07de1db8184837b065436241ab89ba11840d541bb85a20b5406982d30e160b0437a870d05aa0b44121856c81a7034c08a81bb037a0b4c16887130dca075e1bb829d099506f60dd82d305a21b940e781bd051207920dec2d105a607ac06981bb0dca073c08381bd053e1d5c4ee89e0837b07ac16980f305a206f434881fd0d8d06f61c28391130106ee0de80d303ae082411581f703760dfc08d82cf03d60d2c179420987ce09f43b041d78236045416783f5041206e40eb83b284130a1c15d822a83b30afc1ad41bd87da034c08a8229050e07ac1a681bd0401034e0f585d9099e034c0e7822d046206ec0fb81f903b20d3417941d987da06ec4a7828681a7076426782d101a6082411740d3899e07640f582d101a61b5407dc2bf06c5034e26783e90a2e0764388827704461d3c06981b903d60f5407d80f3079e0b441508717057e1bac2de861308761a9238bc73b05991c46168822d041307c436a41d9899e145c104829d03b21c5a104c4cf0a2e1d24155809903b208b438c823083b308140e184cf04120eac28b81b904ee09e40ec871104460af406dc0db0ed91c46388822e8e93073c38bc22d0e9208c2104c51703d6082414e836284130814267851703d6070c104871707261c443a4c1f903761d2a38bc2050386082426785170556026438b8719856a1d2238bc4cf0412145c11882790e231c4438b82130e311d2e15a894f0e91082610487708877064c21d896e8e230b3c15b83f4899f133c11681cf0e95133e26781bb0e96073c10082308bb30ce40eb8230899f145c0f583d905a603cc1e782d1069a1b94144829f053a073c2ec871313021c443488171071a133c23087030d8d145e0f582d305a21d8c3bc8517069a1ddc3ab47798ec60b4c16882310eef073c372476383d60b3c3b1822f046206ec0fb81d705e60d2c1a68349022e0a0a12ec809105e097415a88288ee7084c1a088048ec7) (q (ReplayFast.packedGroup 6 0xa6012805a802300a400843f5848a16121dac2450bc50ece2f78511048a17c21d1c5511286090c11f8554871b10041c64393898602dc1c9808886a70cec1af418b8c7a191c0c585ea84670fd41a98232863b0e8c30742d3876a06240cb85a8824304841698483063908e611c82450a8d0486241812105a508de11e86be846b055c2e5823d0bb908ce11b8567046a08ca111c22303c5015e02b83b28ab306242fd430787c20c1a2a8c9450dad137632e8525048a196a02ac0ed01d6015205cc47d01722602262c5590dd60914377414b829616d41aa857688eb073c0f1440f881e06460c8819703121aaa207c4dd0ca102e6207807280e316d403880b8881f27e4262402388ea008a1eac3ef0a3208f430e41ef87ce0fb41f881ee876f0cb42074293848a0a2c14c8504802b0f541498015048a1652196c5f3076d0af6299859302f2192a106c55f065906de0db82bc82df0834299865102de18d21c5c40107150556460815511e90e9e1d383c8841b08340b381750d2500a6049802886fb0df44d6428d8d5a154436c86d3051a19621a8c3510a6618b40b786468b1717341c343dd93d20f742d581690cf50286050858a8adb04b426343e38ada18cc1f185328b17016436042cf89aa0b3a2b6c69f0d65157e4af81c0830704540c1455b8ab614a62af85290b61157e0bb81730d95156e299865102f21652294c1750bbd0ee61f3830684fb09f448d400d801a14ca08cc533052e0a6c2ca4085813207bc08c83ed010a1b4215bc2b70771149e10d822a8a370bdc17c89228a07080411544dd8c82063433a44d589aa1ad40cd860689ab065c0ca861683231a6c0c886cc88f31b74354865e88e324c41a0892e846f090c11b445581920aba222c1d103e60bca077c10d01dd0c660ab8245063107761f681dc80d701ac04342938a5e13e4149852a86770cec08543f587ea156c2b0823b0de510be23c86650a5208e4297442182f2162a0abc50b02ae140a00ac28f0029106e28085c5048a170a207c6630a4e0914330411992a60462201c75904321fb21eac3d50e4a17721eac28f07a90fd62d6855e87df187c28d823b0c4504161f383e9060d03be08280ee851b0a3426e43bf83360efa129c10709a9045e093825280e3045c03843af880215b201ac3af00690aee06882ba84a70a3439a41d5825e094a0c3c1d51272085445040d581aa061a1f1c1730b810d461a881670c610dfe1bf83e30b2a059c2cf43e382da05cc31a43dd93d2059c0b9859c87a327cc2608964858f0f441638651031e1a6a163c2c7032a19021e8c60b058e17fa1d1c6970a650486090863a863b11141d142cf8bd6191c0cc865e850b0ddc1d841ef859e01920d3c403034d060e086804708f505f60c380d502fa060a08cc119050a0bca013c0270132077a020c8dd1222245c18e804104421e6c0f743ab8042007c47043a1920a222410c88fa86430df44d841dd87ce0c841be407180e205f2002c00503b90e4e007805a860b2544182437f8ca2171c2d842cf859e0dfc179420d841a1b2a1c3c52309f205b428f4381825213f21bec38106fa0bca1a9c55b048208ca1a8c67b02d61aca185c0ad06150d2e09880ee866702cc05a8054861f14ec0b6854a8617029c45d430587560b22170c3e707ba0e5a16ec1310ced09c608582f284df08bc2a9425f803e0bfc238424d819a015207ac4a1093a1234247826f04e20f4407a82b0841f083c27c807f09ed083e03c807b0a2108360b5867e836b05bc299417d8152053a0bdc0d50021057608389b682af08e42844151933e12b412c4139801e021a069c3a10326034a002c00505c104de0028304823b00141c94119800a0d4a089c00502a1042e002834a818b001439c40b7800a0c2a054c00506a101ae002806a80cb00141fa4055800a047200ac2990cd1003614b828d0cd10016126800502ae0f8c1f7820d072e05f43b48532800b08344fe82dd000a1fa43ad820f0fdd00160858119049a02dc09b82dd13fa055c053800513ce1d92002c00d026e029c05480150066106c22189f102b6097c00282f502261f72002c065036a029c00680a9002a04cc00281570066106c21084250886103c1998455096e27c409c8055010205ec187815d02de03141c3842f0b610b760ab874506820b721f5c2ed06bd055e1f587f107d6055c08987ce82af17640ab81368bb30fac3f045cd89f6059c27e43eb826e05643fe813702aa05643e8811387de04640b283eb02260d3c0c3814c8b8f05a433f42dd85ba11e22d6c6f1047a1be2104c2090d7616b40bb86488153007c01080a88adb0a5c4cd44d989b6115c26c848d0ad916de4ea806d12960b5404342e1804e0b822c8c131132a03ba1d9c05900210c161818304836f06dc1d940db836e036a066c1b701990dce0db83728ae306dc39d4357836e0d5a220c1b7088108060db820089eb06dc33944d3836e134a1d3c1b7074d11ee0db8682812706dc0494405836e253a008c1b700210bce0db82f286e30aa40f240fb87fa0dc206bc12f01f500d606b8034833f10242024051833e014204fc37d013d11160c4844483a701640e94101806e0402223c47b088d13c600c87a687970a5c26343c382561c0a1b8c18d0dd102761b8809c87830f0c1e583c087270e4c1ca83f489d30c6c00b841e8243064c32b411f8246) (ReplayFast.packedGroup 6 0x3e64dd856501f103ae1af804781f2001c09882c501d6041c1d8835704a60dcc02381fb0465041e151800f02ad03e62c88006806f00dc07c4091806e158a018c037082d003e0188089001e25440e2810702fe02441ca815b06c2042c113821d0599056e2b883c5023902461b189bf078e0694114822705ca087411840318062020c02b8552806300c4144808b0556001c1ca83610b6e04540b1810b038a01dc0ad8229044e0ce410e820b0121093623c84bf059d091e02b81448473006417c898a8463082c14641fd8026112a0ecc95d03cd00e609883a8806300c401c406b806201aa0d2c03104e1068e018835280ab00c402a417f80620e4a042c0310109056e018833a800b00c4002415780620cca0a2c03105b904de0188136823b00c408e41138062044a085c031021502de01880b6815300c4054406580620192048c0910dae1ab434283150b71046e018808301d61242084c03102620932058c1c90d39019e1b18192800322f445f8067116e2124058800103c222e4010839d096a108c1238880800322fc1a088af10920bd445d830b062212d4211800100be2202058c067038a22da033c849002e22fc4b988bd114e1cf4457403d83fa02c2018c03d00620fcc08d8067043609ba033c3a3006300c408481a30ed61d9c17f82f50682019c25984bd0ea60c6c4b1875d06560da41964031828a017c0a281090026007c0188425096e056c01e83f302360f940d283f102fe11dc1cd81e1054608c40ab838706fe05cc11c417f82121fac38f87ec82b7068c0d2854b0a8214ec298818902ce1f7a0a2c1090e7e1c6c17f8743042e0d04028872282670db41c6403d828a06bc084813303b2056c3fb88330e7e0be400b801f0f1e1d9c21d87c50fae00f4225804f01be038420a878500c202220adc1d9028a1e3c08481a3034a05fc3ae87550ea6056c3ac417f85ee100c203817f080a1caa0bfc1090346069427087230e5e1c9c0adc15302fe056c314440782121d0c27087ec8807068c0d2840304321fec3e487db080e054c0bf8628880f04244c487da83b31dbc0a281d9107a1d1c41b840584320064084831309c211a43ef804f0f6d018e031808087c708640e643e184ee1e621ecc05704590f46148872c87730d0402f83d082830cd40a0415581ae0ee2097c12f02a9083617c820c82fb068c0be41cb873e0ab2011c02303950e5e0b38538825304a414c84c6871308140e643798b7a13fc12285be867f1abc12286b0862b05b421a430d861a101c1fe86fa861b1ae41fc86bc840708741d141939096234410188cf116a0e6405e8389015a1704101819303cd080e46888d303262314109884b051222a4092c01f002e0be418982ff08ca0cbc20e81cd0406110c19f81250b1a27c20c9c84b11a6234444188ab0326231c09e83410619064e0108192861b233c46888b5017a0e641c480ad0bc10b9620285028083010447642e383ba060201cc3df07ce0fb401c41dd8346040c08780d1016d070609889a9097e0b540a541b388fa236207ac28b049603d44d34183830607740b2402f940a00ba0c9c05f12e228143a040f391ee217c47c888711ae017600982f500be0f82027c03d089210a425e89ed009e064c079405185ea0c344dc89628077006c00c88828073019408e89bf09a5001e00381eb08321cca003c41903d6001c48688910032037c01c846d085a13c4476403983d61064003890d0a360702003c00703d6106448582f50776037c44588e70916004c431400783d6146c1dd80df000e223c00c848b11d5001e0f5851b0776001c42184e91109001e1dd8019083e0eec06f82e506360c5418b8851062606cc2368469000e00e401d842d097a000c171805d067e0c4c23284430f72080c0e688d500a227c218fc639116907ae1bc835b06fe0b141cb81eb063e0914280439786f20d6c11f837e86f30f641bc84ad05510de62058379072e06e40b085b701dd0f661ec841903ce0f8a26fc22b045e07844d744cb858a08ca179c2f30d6d130616283a287d70f7c265427187d609c2254c52300f613f2248c0570665122e3d384c101e50a5606484de81f30dac1cf824b052a122c2468491095203e426b45478dce093c358431f82da05cc317430386060c7a1f0c34104bd05261548687055502460a485bb012216721d3c3a707930f841f483c88a8b0e641d883608317062c1c0c381032a156223ec01f10c10946128847c8a2712b416a82a48a0707bc143445383b224ec17a893c87031a3430342db82ce05d434a41b5836a18da082c18505b6041206bc0d707010ee606b83b9024a15221dcc0d7070216c21d3c3c907720e9a11bc1cf0a05016e02d8453048a08da1c0c12d07010fbe291824f0a5d0f560f0822c877b0a8c1b1430787be0c1a0bdc3f7077903660c080d902f50ce604389eb06710d26304818f0d310c3e207829905a505e6187850a822f05e408b405980b2270214dc29b0ad500761f783d5048a007219cc069050d06ce00c81b3069107be1ef81ee863b180c18e42098412156c120853c85e71b242a24155825a144a0a7c155120d05360a780d50299074632981790b2d033e0e883390455011e067804684af18fc12b864c813b18ec327862b013a1932082c10505e5120e02b823081b7036c0db405b80b6152a14dc297053608d202dc2390a91)))) (q (q (ReplayFast.packedGroup 6 0x154a02dc05b06b20194100842e80b701e40ca835900ca080402d4079808e0d640328201003901961e2840b029e0f14205806506ee01e40238257018a0b1c145811d013a0afc4f2411d808e0514122860080f30f14205806506ee0474062804700f206240ca814f0bfa17d40b38017051e062c0a5806f03cd01e61e2811d008e102c062814f00ca0d640a68377069201e403781e7008e062a03cc08b04620b640a98079115a063c14785a6829f03140be414b831206542be41458a22269429040218802008209bc005069504be10b83b8823f01b4171403787ee00da081c11f025e040c0e1408587b6021436f4127867e150a069c6790be2034c321411b870e162c0b981690a6d036606c82ce8063068402980308223056c32c818f0d45040e095851881cf07a40e54093857a05cc04940d980720cfc12281670d110146438801f01b2014410b884481b3007c1a0887080a3213c0288852817706bc2358238812f01c40034049851e134201cc0970dce040c08886b100721bbc127828b01b21b8201cc1030dce1ac44b5845b0956117c21c84a308ba121408880970aae0904204856d05120a2c3708283049200e430a80bb0cba01fc1df80e7078209a418b80490419044608181110b7d040e08185bf0d6205cc32e41038dce025c08d81c1000a130435386ef0d6206344cc82890516094c08181450dc1046e37380970d6202ec4cc828b0dc2026432e816703721a2a05dc6b10c2a065432e40978dda025c30a86b10dce0a5c257865c812f1bb437382970a8e0d4408d8131000a025c28980ba8237195437685bf0962046c37786b1024e065c32e41278b7e069c09385c90f75046e0f581aa8167092422a40ad8302224a055c8910682223a053c2dd111101a613e834108fd00be1a0830a803f02cc437889500be06fc481801f014a02b405380ab0a7a0004043806d011601a40de8419023605e41fc82b906fd007e437889500be004c49988e311e2007c0178970816724cc494886f05f2238c0598894824b26fc0d2411b8a7e153c0b6850e80df07141518399079e046c00281c703ca094c117806f046a130c14181de82370b5c0e2411382420002088c6e70532151a086c00503d504260ee818481f305d42e7409382ee0af203cc0790bd215e40b685e480f301e42bf81670af501e60b981690bed01d62c1807900f617ba008c011012601d2079c2ef03e608da074c29d0e5103661508284818302640eb408193d600144a8406785fe0bc2031c3bb00cd018620584ce8067022c10781fa80370dbc18082748013006c218808100c20024130826300c6109406080d9006621ea06cc03310b621dc501834f0f320a141af40c1884a10c400d806301020024074806104c206fc06c803301e6280c1a7835f0182011c2bc40f390b20f840f140d9884a10c400d806301020024074806104c203cc07c879907c209b4019885d10aa0bdc12d82fd01b2215a07cc03310b103ce501834f06be011c2f540e984c2006c07980e9006621e2074c01b04b209b413b803310fa21cc17b82e905fa21d406cc1b1082211941038330819b001405e40bf8dee157412286f48167085408840a1853e0962044c2db018101b60368087000a022204ac0d1029d014617f805081070ca407482b280e300142c84027800a0b5a012c369004900861488715133a0f42002c1310042009c11a83cf010625ec05f83a90882071c0f380050906154a013c0210546046c2a940258ca606343214021804a05bc01080258106267c08989ac804302841b1889301420d8c06f802112ba08140a5802511de21b448381fd01e500961b18926804304c405080250042078c066402186c602942eb84ad038a0d4448989271126114c487886d00420f8a012c0a106c601dc09880250132175c1d48279051205941a881c5124e21b449288df121e224c10c8124804b0334050840d004a02cc0138093021a261c0ec4027812e02540598131004e199c09b80710882036415b4025826202fc08481e100aa009427a89df0465033615286df12920c42050c0a1133e26b407c83ea8143020c0e98313054a0284123855281430a9406680a10aa50c4e0e9813107521b7c188c351002d074e0e980b30212132a0e9c41903cd05be0b784768213020c02b81d302110c2e109832e8303237c0c0886c85bb2364481886100ba24120c0c92700ba24920abc86111fe2394481815711f9058e147816281a3056418f40a98aee03441aa818080e302a403842db85de0d3c19042cf872e150a0b7c16f048a06d2146c2a303cd09c611e85d084df119c210859702ea178212fc53d048a156a0dac1b50d02194c0b586ce836b0b6c0da423585da0dd42a241ab8556005a075c3fd035613ca037c06f069a03aa083c08b020e07ea118c08b05b207ea0e1c12f023e182a089c3df07ce0fb42bb811282b305640c9401790ce247c00b892105ea079c1a0888d0026017c10b83b9122a013e10d8560802f005c10281c30ad1005e00b81c51211005e49082f5002e0c4c234888d11d2013c4804229863208d2113c1f10dfd08862cc81fb90fe211c45888b300be004c1a082f504be22920abc7750442111c2394107820e055c2c0417782ee1b0a0b1c08f0971056e30c8515048a186a081c1030a2d055e03c807f0b1d041e03c807b0bd503ae1b080eb0111) (q (ReplayFast.packedGroup 6 0x6e00a80090042006c2f8402b804a00842158009002a0a5c2f883af094212140df826a804300940048015052e0e1421784dd0a6204b40e880270cf20f2c173802109420d943358485039e1ca40518287049205240df8264804f0b141db4025802a10bc26e83b70012009c01285f1000a04c403282c5135219e41c78642804f0a7c394402581be002400a801b852e10bc1db866b0036008e33781f101ba0afc069401b802a0dac00483af093a123c22684a1091a0a5c298823b065a0a5424b84a504960f4c231827301fa04fc313401580ca14cc02d86790a62002411d832d085e13741db801b0332063400a85f10582165c337839f138a0a64250849d091a1134247800d0cd613bc12580f502c60ab426b802307ae118c07b81430c4d006e299805b0cf210bc26e800909c6117c2518531025a131c2ba828b0b2e0304335401580b619e40cc8025038217c2005c1b902c201b407740098ce2000e00484dd000614cc037800a8013009c1d980030a6600241228065085e0edc0f481f10cda020c018400b801209140018533004e01d42ca803508b2113422e848d0866117c1d980650256067427584ed085e1374312833500a607b401b8669002a023c024801b015e04040b6802d0056274c061800a806b009c1d98009048a01940018533065200c602d8674804f000c2998009048a0194095842f09ba0edc01a802700b61654160866d006200ec01f83a50c82052c1cc403f893211841e1818306fd00c61db82c10cda137410e842f0c4a0a741ea81e10cd2015c115808f07d203540978497019600c201ac0030a660024122842f09ba0edc11e81e903e219b402d8675073e189419a8027007e0a2414e866904960ab42498495091a11442778035004607b201fc0030a6613740048245085e0edc0f8866d00b619d41cf81e900ca00ec156849908c203ec32089830aed00ee124824b037619a201ac6690b2a00543904009800614cc004805b0a690026004852d0a4a000c29983b7085e07c401a803783ae04544bb4035876e0024296842f0a5e07c4295828b00ca26640c680dd0a41002629280030a6610bc2978009018214ac1fd80270765003614e81d70376073c08a824901ce08b2004c52f010a04a424e8299085e087c1cf8525000614cc03283ef023605b428e800901d214aa004c48f089a092c07a82b1004603dc0a04003801a14bc1ff8297006a14b400181bf001214d41cf80370a560dac12584d904ca05ec2438341099a0e2a01bc42f09ba0edc0e780f305f607bc17285ed04920214132827f0251002626e81bf0a5e0a5c196842f070a10641d983af0192048c250849d093e1214247843700b207a400480e3041e1bfc295824b04c900260f48297007e00241d7849f086e127424781230192087c2e980e509f201f437f804b0a56109c125846f028d002609180e10571000e1db800d0132000c16285348007000c04c800d0a5e00d42968297085e13741c28063000a021401b812902e214ac250851f039e121424d8980800702c40f4809901be003401a852d0a5e0a5c19683b709ce13941ff8385058a0d8c29a839f01720d0419e832506460024406889d01220d9c001400980ee00ec1308973039611b42478009093a04a205cc39f127a05ec13084db08ae072a058c21d076d0266006852f006a14b41db83ff070a0ecc1d7849d091e01640f4821c80b30324297842f09ba1294157852b0492073c1408981010a16242b9851e806b003421783b703e2087426e842f076e07c402c80cf0a5e0a5c0df82c101b60ecc12483af09421214132400d870a09141db84dd085e02640f880cf00b202e40df82c101b60afc12480810cea018c03a86ff09be19a4006820104ca00d424083d9091202c205cc3b7085e07c410e409980ca091421784dd0222073c07580b9053e02641408961018a26ba05cc385011601d405c822081d704ac12283b701d60b141228595035a116c25583850ab604643368675073e05ec1a0813a822308f412283b7085e19b4334806502560e140068111022e0214125824301d60ecc252849703d2118c3128975089e1234242869d039208b42b7815c81d719b40988005058a26a433a840f01d50446125836b09261254246845104e613bc34e80fd00460504312403180621262049c26f02c20d6a042c59509f209142cb401d80fe0072022c045078e00041818124808b011410d81e3007200044df82c5078a0f1c1af84d3069a1c3c0428471023a062a022c001078e0f1402282b5058604dc4df81ff13f2257404984d30606088c38780850072061c0888470826f07e40d14045800226fc02282c9026e001a0a5ca030575051623d815e825f190c29082450c81047602d810b92fe0d7a07cc21b036d03164fd899106f617b204ec0b502fd024e085812500bb016c1b0404381260af407c85ae805f010c01440198032218c434805d10d5006643581bf109a21a44218863003200ba02ec2f50682257410d8865068e12ec20982551099013e17a801300be085c02e8341025e013c46d403787ee0dac01b40658ca6148c1228650806f0e7c01b84d90dc501861bf82450235016e0008060808f09141bf400180b6011c032806f0116000403cc42b01160004107824500e901be037828c80cb016c1e2840b00ca031426e803901b2251a032c3590402) (ReplayFast.packedGroup 5 0x25744c6816f020608140df821b02ae010430682c706860ae2011c021021e0014011800512ba0f24293809c804702044ae80f90595003e0e2806d133e003c00c805106a2016c126400f800a02d4052802300b602dc126800f0756114c49583890599008e002899f014a000c1a88023075a0e0400f83ab120a0e8447d802585ea0732011c99f06a202941b1824d08a624ac1d583a10399008600280b5016d006e030835a802b0254001400d844a00ba005c00b002a00342ed805b0a1d005600684f70a1600542878003033614241148379047e106c0f8820f0116018c01b8293133213f200ac50b0a120afc00d400d8016016c006400b80061424005850c801b143c285801509fa1424271823f133208a41bc845f08360a5c14982c108ae14340068506803708fc20d401589fa065c001400b852e100400a800b025a0b7a005c00b0a0a075427e4015870a002c25084c9002a0914282853d03b500561c2800b0baa09bc0ed400b801600540f5801b052e0084122824f095100860f58297049e16ca00ac0150041002e00d8015004600ac25384610016161c0d482d8801708a40118379039e002c16082410835002e14b802300561284264800b04a20092011c50f0046129c23080268047143c00a84f70a16008c124838506c6006c03b8297098e03c411f841b058201cc28380d109ae265c3844023870a0a5c011802502d604cc26684a30056143c0aa843e805704b412283cb0bc5009627d82450b41008e4c0843d0556073c114401b852e006c06b83370942129c24284c908c2099c0058249004a008c2878027835213f2011c385004606a42cd85b30706028c21e82ab047a18442d740238bc6008c2d2402580360e1401283b5070a006c01280d7066e129c23081a9048a16ca012c50f09fa14f40268504804710f41c180a305561844138402187ea13da00dc2970802035c15c801b037e064c04582c503ee106a00dc37904520a5c2008385066e0ae425081bf090a099c124801b004203fc1098045043a106a010c08b021a005a00ac29708020e1406f807f02460ebc04581930572128424f8363037e121421b8267018e092400a401b88ea0aa200ac0df008a087420d82c9048208fc3a78540801705ac099400980e214f4005811a8007000c00483b709ba10bc00a801b0c6e008401285f1075e008c24e829f044e1bfc0dd848f0cde07a40594025803618dc00a8385001214c40968027036a10fc33c40238cd60a5c06f83af0942123427780228043006c31b8597011a00541c28589001210040b883cd0cf2009c2f8401b802a0e1421784dd004a00ac00d81cf0e52028c1c18149050d))) (q (ReplayFast.packedGroup 4 0x2412000c001002a000c002800f02de02240a881591259003e000895d001e05ba00ac001017a03344ac806d028a05ba000c0a500e200bc002800100220054085802b0c1a0d3403440118032007c48283a111f606cc012400185120084002899502ba000c03881e112ba02b4000835f069e00444c3801c805f02f400b800300e2029c08f82c7052e0c7200ac01501420972016c25f04dd00ae02e835e805311140fa809e801b003401c40018722000416840278032017c055402383ca08440e7829a8043005c00281fa801f086c0c1400d864e1312005c039024e05cc00582450b790016002808b001a03b4035400d801a001409c8023001e01dc0148003051208940e7821d0416009a006c0050116003c153827b00aa008c10182250aa5001600280210046003c006821c800b008408780050986256400783a3053e0c1411282eb03bd009e154805b08360bcc1868173007a023c05f4023827a003e001828900ee003c01181bf0116257420c811f040a055401381c702ae06440cf82b8804f003c043806d01360184049402380da003c011809b0116025c0f18039049a0f744a34023810e003e01181e3001d008e0078021021e01b41518005133e009c01182ed060e04141d3812102de029a013c06d133e003c010810f054600141448077077a) (q (ReplayFast.packedGroup 3 0x23ec05d8907068a0d72004c00100121312006c0191112007c48288d9009e004c006806711f500260018197024d000600a8001000600141cc898300ee016c00885b7011604240b08017003a002200bc021061e029a00ac00100b6005c00a80a90aee0d84170401580020044001801701de016c0dc801b00290076023835a802b07ec03d8014802f000402d8011002e27e41654017824201e4089401180de00060088001005900460008011000e0d8c056401585a6003a008c001000600442d1854d095a060c104852906e208ec0148042802300040088289004210ac01380328023008c00b400f8032007c0088889009e) (ReplayFast.packedGroup 2 0x8003000e02940388009001e13541c0898512f600144ca4009800e0004001800906a2060c1be83a303e6154a004c00105aa0362003c0030002002c0048007020d002600080030016002426280190072222400f890511ca2364006804f06120c8c09a82ff070a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13660 : (runProg 6 (evenMask 217) (s13660,get4 s13660 0) p13660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h82 h84 h86 h88 h90 h104 h106 h110 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s13660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6540,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1922,(R u63 Z3270 63),(R Z5135 u120 120)⟩,⟨⟨Z480,(R (R Z6890 u70 70) u94 94),Z480,Z480⟩,Z2237,Z3707,(R (R Z5605 u96 96) u120 120)⟩,⟨⟨(R u15 Z741 15),(R (R Z7638 u92 92) u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 Z2610 49),(R Z4742 u72 72),(R Z5828 u112 112)⟩,⟨(R (R Z1494 u85 85) u94 94),(R u127 Z3062 127),(R Z4911 u36 36),Z6140⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6624 u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u40 Z1978 40),Z3355,(R Z5179 u112 112)⟩,⟨⟨(R u79 Z556 79),(R (R Z7029 u70 70) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2278,Z3760,(R Z5662 u96 96)⟩,⟨⟨(R u15 Z761 15),(R (R Z7680 u92 92) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2750 u85 85) u118 118),(R (R Z4814 u72 72) u90 90),(R (R Z5968 u68 68) u83 83)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u63 Z3128 63),(R Z4988 u120 120),(R Z6264 u83 83)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6712 u58 58) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u40 Z2045 40),Z3467,(R (R Z5528 u90 90) u112 112)⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z7127 u58 58) u94 94),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,(R u110 Z2383 110),Z3817,(R (R Z5729 u96 96) u120 120)⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z7852 u58 58) u116 116) u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u40 Z2871 40),(R (R Z4846 u72 72) u120 120),(R (R Z6020 u68 68) u116 116)⟩,⟨(R Z1735 u36 36),(R (R Z3202 u46 46) u58 58),(R Z5019 u36 36),(R Z6328 u85 85)⟩⟩,⟨⟨⟨Z406,(R (R (R Z6818 u68 68) u92 92) u94 94),Z406,Z406⟩,(R u42 Z2145 42),Z3619,(R (R Z5555 u90 90) u112 112)⟩,⟨⟨Z688,(R (R Z7344 u83 83) u94 94),Z688,Z688⟩,(R u49 Z2509 49),Z3883,(R (R Z5776 u36 36) u120 120)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R Z4873 u72 72) u120 120),(R (R Z6060 u70 70) u94 94)⟩,⟨Z1846,(R u127 Z3250 127),(R Z5054 u120 120),(R (R Z6452 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6563 u118 118),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u40 Z1927 40),(R u63 Z3274 63),(R Z5142 u96 96)⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z6971 u70 70) u92 92) u94 94),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,Z2242,Z3716,(R (R Z5613 u36 36) u112 112)⟩,⟨⟨(R u79 Z745 79),(R Z7647 u92 92),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2658,(R (R Z4747 u72 72) u112 112),(R Z5835 u120 120)⟩,⟨Z1501,Z3091,(R Z4966 u90 90),(R Z6160 u116 116)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z6667 u118 118),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,Z2022,Z3375,(R Z5509 u90 90)⟩,⟨⟨Z581,(R (R Z7067 u58 58) u83 83),Z581,Z581⟩,(R (R Z2291 u106 106) u112 112),Z3765,(R Z5671 u36 36)⟩,⟨⟨(R u15 Z765 15),(R (R Z7694 u94 94) u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2774,(R (R Z4818 u72 72) u90 90),(R Z5980 u68 68)⟩,⟨Z1629,(R u127 Z3152 127),Z5001,(R (R Z6284 u83 83) u116 116)⟩⟩,⟨⟨⟨Z258,(R (R Z6737 u68 68) u94 94),Z258,Z258⟩,Z2083,Z3521,(R (R Z5533 u90 90) u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z7161 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R u110 (R Z2396 u106 106) 110) u112 112),Z3860,(R (R (R Z5747 u96 96) u112 112) u120 120)⟩,⟨Z1277,(R u113 Z2940 113),(R (R (R Z4855 u72 72) u96 96) u112 112),(R (R Z6027 u58 58) u68 68)⟩,⟨Z1765,(R (R Z3225 u94 94) u118 118),Z5031,(R (R Z6342 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),Z3635,(R (R Z5573 u90 90) u112 112)⟩,⟨⟨(R Z697 u46 46),(R (R Z7429 u85 85) u92 92),(R Z697 u46 46),(R Z697 u46 46)⟩,(R u49 Z2524 49),(R (R Z4012 u36 36) u72 72),(R (R Z5784 u36 36) u112 112)⟩,⟨Z1397,(R u63 Z3023 63),(R (R Z4880 u72 72) u120 120),(R (R Z6092 u70 70) u116 116)⟩,⟨Z1871,(R u127 Z3254 127),(R (R Z5104 u90 90) u96 96),(R Z6472 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z6567 u58 58),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1934,Z3318,(R Z5147 u96 96)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z6980 u70 70) u92 92) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2248,Z3735,(R Z5643 u112 112)⟩,⟨⟨(R u79 Z749 79),(R (R Z7658 u92 92) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2673 u20 20) u36 36),(R (R Z4754 u72 72) u90 90),(R (R Z5863 u112 112) u120 120)⟩,⟨Z1507,(R Z3097 u58 58),(R Z4970 u90 90),(R (R Z6236 u83 83) u85 85)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6688 u58 58),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z2028 u104 104),Z3420,(R Z5515 u90 90)⟩,⟨⟨Z588,(R (R Z7115 u92 92) u116 116),Z588,Z588⟩,(R Z2318 u46 46),Z3794,(R (R (R Z5714 u36 36) u96 96) u120 120)⟩,⟨⟨(R u79 Z785 79),(R (R Z7725 u94 94) u118 118),(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2778 u22 22),(R (R (R Z4823 u72 72) u90 90) u120 120),(R (R Z5987 u68 68) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u127 Z3163 127),(R (R Z5008 u96 96) u112 112),(R (R Z6291 u58 58) u83 83)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R (R Z6781 u68 68) u85 85) u92 92),(R Z273 u22 22),(R Z273 u22 22)⟩,Z2122,Z3540,(R (R (R Z5538 u90 90) u96 96) u112 112)⟩,⟨⟨(R u79 Z647 79),(R (R Z7171 u58 58) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3866,(R (R Z5751 u96 96) u120 120)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u113 Z2953 113),(R (R Z4859 u36 36) u72 72),(R (R Z6040 u70 70) u83 83)⟩,⟨Z1797,(R u63 Z3237 63),Z5035,(R Z6408 u94 94)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R (R Z6837 u68 68) u94 94) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2211,Z3644,(R (R (R Z5581 u90 90) u112 112) u120 120)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z7441 u85 85) u94 94) u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u113 Z2537 113),(R (R Z4580 u36 36) u120 120),(R Z5792 u112 112)⟩,⟨Z1404,(R u63 Z3037 63),(R (R Z4895 u72 72) u120 120),(R (R Z6099 u58 58) u70 70)⟩,⟨Z1899,(R u127 Z3259 127),(R (R Z5112 u90 90) u120 120),(R (R Z6492 u58 58) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6608,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1943,Z3326,(R Z5161 u112 112)⟩,⟨⟨(R u79 Z545 79),(R Z6996 u70 70),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u42 Z2255 42),Z3741,(R Z5657 u96 96)⟩,⟨⟨(R u79 Z753 79),(R (R Z7675 u92 92) u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u49 Z2706 49),(R (R Z4764 u72 72) u112 112),(R Z5947 u118 118)⟩,⟨Z1516,(R (R Z3121 u92 92) u116 116),(R Z4977 u90 90),(R (R Z6250 u83 83) u94 94)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6707 u58 58) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u40 Z2038 40),Z3456,(R Z5519 u90 90)⟩,⟨⟨(R Z613 u68 68),(R Z7119 u94 94),(R Z613 u68 68),(R Z613 u68 68)⟩,(R u110 Z2330 110),Z3810,(R (R Z5722 u96 96) u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z7761 u118 118),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u127 Z2849 127),(R (R Z4828 u36 36) u72 72),(R Z6000 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3175,(R Z5012 u36 36),(R (R Z6303 u85 85) u92 92)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z6812 u68 68),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z2133 u106 106),Z3614,(R (R Z5542 u36 36) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z7332 u83 83) u92 92) u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3876,(R Z5759 u36 36)⟩,⟨Z1300,Z2992,(R (R Z4867 u36 36) u72 72),(R (R Z6054 u70 70) u92 92)⟩,⟨Z1809,(R u63 Z3242 63),(R Z5047 u112 112),(R Z6440 u116 116)⟩⟩,⟨⟨⟨(R u42 Z472 42),(R (R Z6873 u58 58) u68 68),(R u42 Z472 42),(R u42 Z472 42)⟩,Z2223,Z3663,(R (R Z5585 u90 90) u120 120)⟩,⟨⟨(R u15 Z733 15),(R (R Z7632 u58 58) u118 118),(R u15 Z733 15),(R u15 Z733 15)⟩,(R u49 Z2547 49),(R (R Z4737 u72 72) u90 90),(R (R Z5811 u112 112) u120 120)⟩,⟨Z1413,(R u127 Z3051 127),(R Z4907 u90 90),(R Z6112 u85 85)⟩,⟨Z1912,(R u63 Z3266 63),(R Z5127 u96 96),(R (R Z6524 u94 94) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6548,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1923,(R u63 Z3271 63),Z5136⟩,⟨⟨Z486,(R (R Z6900 u58 58) u70 70),Z486,Z486⟩,Z2238,Z3708,(R Z5606 u96 96)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z7640 u92 92) u94 94) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u113 Z2632 113),(R Z4743 u72 72),(R Z5829 u120 120)⟩,⟨(R (R Z1495 u85 85) u94 94),(R u127 Z3063 127),(R Z4917 u112 112),Z6148⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6627 u58 58),(R u1 Z104 1),(R u1 Z104 1)⟩,Z2015,Z3357,(R (R Z5187 u112 112) u120 120)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7036 u58 58) u70 70) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2288,Z3762,(R Z5663 u36 36)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z7685 u92 92) u116 116) u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2755,(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z5970 u68 68) u85 85)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u63 Z3138 63),Z4989,(R Z6272 u83 83)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z6719 u68 68) u70 70) u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u40 Z2046 40),Z3498,(R (R Z5529 u90 90) u120 120)⟩,⟨⟨(R u15 Z619 15),(R Z7135 u118 118),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u110 Z2384 110),Z3823,(R Z5730 u96 96)⟩,⟨Z1155,(R u40 Z2873 40),(R (R (R Z4849 u36 36) u72 72) u96 96),(R (R Z6022 u68 68) u118 118)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z3203 u46 46) u58 58),(R Z5025 u112 112),(R Z6332 u85 85)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z6819 u68 68) u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u42 Z2151 42),Z3620,(R (R Z5556 u90 90) u120 120)⟩,⟨⟨(R Z693 u46 46),(R (R (R Z7350 u83 83) u94 94) u116 116),(R Z693 u46 46),(R Z693 u46 46)⟩,(R u49 Z2510 49),Z3885,(R Z5777 u36 36)⟩,⟨(R Z1390 u92 92),(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z4877 u72 72),(R Z6068 u70 70)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R u127 Z3251 127),(R Z5055 u120 120),(R Z6454 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6564 u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u40 Z1928 40),(R u127 Z3291 127),(R (R Z5144 u96 96) u112 112)⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R (R Z6972 u70 70) u92 92),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,(R u42 Z2243 42),Z3718,(R (R Z5614 u36 36) u120 120)⟩,⟨⟨(R u79 Z746 79),(R (R Z7649 u92 92) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2668 u36 36),(R (R Z4748 u72 72) u120 120),(R Z5853 u112 112)⟩,⟨Z1503,(R Z3092 u58 58),(R Z4967 u90 90),(R Z6163 u118 118)⟩⟩,⟨⟨⟨Z146,(R Z6668 u118 118),Z146,Z146⟩,(R Z2024 u104 104),Z3378,(R (R Z5510 u90 90) u96 96)⟩,⟨⟨Z582,(R (R Z7081 u58 58) u85 85),Z582,Z582⟩,(R (R Z2294 u106 106) u112 112),Z3773,(R Z5704 u112 112)⟩,⟨⟨(R u15 Z766 15),(R (R Z7696 u58 58) u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2775 u22 22),(R (R Z4820 u72 72) u90 90),(R (R Z5982 u68 68) u92 92)⟩,⟨(R Z1630 u24 24),(R u127 Z3153 127),(R (R Z5002 u36 36) u96 96),(R (R Z6286 u83 83) u118 118)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z6747 u58 58) u68 68),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u42 Z2084 42),Z3524,(R (R Z5534 u90 90) u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z7162 u58 58),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R u110 (R Z2397 u106 106) 110) u112 112),Z3861,(R (R Z5748 u96 96) u112 112)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u113 Z2943 113),(R (R (R Z4856 u72 72) u96 96) u120 120),(R (R Z6028 u58 58) u68 68)⟩,⟨(R Z1788 u36 36),(R u63 Z3232 63),(R Z5032 u112 112),(R (R Z6344 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),Z3639,(R (R Z5574 u90 90) u120 120)⟩,⟨⟨(R u110 Z704 110),(R (R (R Z7431 u85 85) u92 92) u116 116),(R u110 Z704 110),(R u110 Z704 110)⟩,(R u113 Z2530 113),(R (R Z4405 u90 90) u112 112),(R (R Z5785 u36 36) u112 112)⟩,⟨Z1398,(R u63 Z3024 63),(R Z4881 u72 72),(R (R Z6094 u70 70) u118 118)⟩,⟨Z1892,(R u127 Z3255 127),(R (R Z5105 u36 36) u90 90),(R (R Z6482 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6568 u58 58),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u40 Z1936 40),Z3320,(R (R Z5153 u36 36) u112 112)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z6981 u58 58) u70 70) u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,Z2249,Z3737,(R Z5648 u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R Z7659 u58 58) u92 92),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2700,(R (R Z4757 u72 72) u96 96),(R Z5864 u112 112)⟩,⟨Z1510,Z3100,(R Z4971 u90 90),(R Z6242 u83 83)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z6702 u116 116) u118 118),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u40 Z2032 40),Z3434,(R Z5516 u90 90)⟩,⟨⟨Z595,(R (R Z7116 u92 92) u118 118),Z595,Z595⟩,(R Z2319 u46 46),Z3795,(R (R Z5715 u36 36) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2779 u22 22),(R (R Z4824 u72 72) u90 90),(R (R Z5988 u68 68) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 Z3164 127),(R (R Z5009 u96 96) u120 120),(R (R Z6292 u58 58) u83 83)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z6782 u68 68) u85 85) u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2128,Z3557,(R (R (R Z5539 u90 90) u96 96) u120 120)⟩,⟨⟨(R u79 Z648 79),(R (R Z7172 u58 58) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3868,(R Z5755 u36 36)⟩,⟨Z1289,(R u113 Z2955 113),(R (R Z4860 u36 36) u72 72),(R (R Z6042 u70 70) u85 85)⟩,⟨Z1798,(R u63 Z3238 63),(R Z5043 u112 112),Z6410⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z6855 u58 58) u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2212,Z3645,(R (R Z5582 u90 90) u112 112)⟩,⟨⟨(R u15 Z730 15),(R (R Z7577 u58 58) u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z4636 u112 112),(R Z5793 u120 120)⟩,⟨Z1406,(R u127 Z3045 127),(R (R (R Z4898 u72 72) u112 112) u120 120),(R (R Z6100 u58 58) u70 70)⟩,⟨Z1900,(R u127 Z3261 127),(R Z5114 u90 90),(R Z6494 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6612,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u110 Z1955 110),Z3351,(R Z5162 u120 120)⟩,⟨⟨(R u79 Z550 79),(R (R Z6999 u70 70) u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u42 Z2258 42),Z3756,(R (R Z5659 u96 96) u112 112)⟩,⟨⟨(R u79 Z754 79),(R (R Z7676 u92 92) u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u49 Z2707 49),(R (R Z4765 u72 72) u120 120),(R (R Z5954 u68 68) u70 70)⟩,⟨Z1519,(R (R Z3122 u92 92) u116 116),(R Z4980 u96 96),(R Z6254 u83 83)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6708 u58 58) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u40 Z2039 40),Z3458,(R (R Z5521 u90 90) u96 96)⟩,⟨⟨(R Z614 u92 92),(R Z7123 u94 94),(R Z614 u92 92),(R Z614 u92 92)⟩,Z2338,Z3811,(R Z5723 u96 96)⟩,⟨⟨(R Z941 u20 20),(R (R Z7767 u58 58) u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R Z2855 u87 87) u120 120),(R (R Z4835 u72 72) u120 120),(R Z6008 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3177,(R Z5015 u36 36),(R Z6310 u85 85)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),(R Z6813 u68 68),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R Z2134 u106 106),Z3615,(R (R (R Z5547 u36 36) u90 90) u112 112)⟩,⟨⟨(R u79 Z659 79),(R (R Z7335 u83 83) u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3878,(R (R Z5764 u36 36) u112 112)⟩,⟨Z1343,(R (R Z3012 u106 106) u114 114),(R Z4868 u72 72),(R (R Z6056 u70 70) u92 92)⟩,⟨Z1812,(R u63 Z3247 63),(R Z5048 u120 120),(R Z6442 u118 118)⟩⟩,⟨⟨⟨(R u42 Z475 42),(R (R Z6877 u58 58) u68 68),(R u42 Z475 42),(R u42 Z475 42)⟩,Z2224,Z3665,(R (R Z5598 u36 36) u96 96)⟩,⟨⟨(R u15 Z734 15),(R (R Z7633 u92 92) u94 94),(R u15 Z734 15),(R u15 Z734 15)⟩,Z2594,(R Z4738 u72 72),(R Z5815 u120 120)⟩,⟨(R Z1415 u20 20),(R u127 Z3056 127),Z4908,(R Z6123 u92 92)⟩,⟨Z1913,(R u63 Z3267 63),(R Z5128 u36 36),(R (R Z6526 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6559 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1924,(R u63 Z3272 63),Z5137⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R (R Z6934 u70 70) u85 85) u92 92),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,Z2240,Z3710,(R Z5608 u36 36)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z7641 u92 92) u94 94) u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u113 Z2634 113),(R Z4745 u72 72),(R (R Z5832 u112 112) u120 120)⟩,⟨(R Z1496 u94 94),Z3071,(R Z4918 u120 120),(R Z6158 u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6628 u58 58),(R u65 Z127 65),(R u65 Z127 65)⟩,Z2016,Z3359,(R (R (R Z5427 u87 87) u90 90) u112 112)⟩,⟨⟨Z565,(R (R Z7056 u83 83) u92 92),Z565,Z565⟩,(R (R Z2289 u106 106) u112 112),Z3763,(R (R Z5668 u36 36) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R (R Z7686 u58 58) u92 92) u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2764,(R (R (R Z4816 u36 36) u72 72) u90 90),(R (R Z5972 u68 68) u85 85)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u63 Z3140 63),Z4990,(R Z6276 u83 83)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6720 u68 68) u70 70) u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u40 Z2050 40),Z3505,(R Z5531 u90 90)⟩,⟨⟨(R u15 Z620 15),(R Z7136 u58 58),(R u15 Z620 15),(R u15 Z620 15)⟩,(R u110 Z2394 110),Z3830,(R (R Z5739 u96 96) u112 112)⟩,⟨Z1235,Z2912,(R (R Z4850 u72 72) u96 96),(R (R Z6024 u68 68) u118 118)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R u110 Z3209 110),(R Z5026 u120 120),(R (R Z6338 u85 85) u116 116)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6821 u68 68) u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3632,(R (R Z5562 u90 90) u112 112)⟩,⟨⟨(R Z694 u46 46),(R (R (R Z7423 u85 85) u92 92) u94 94),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u49 Z2514 49),(R (R Z3993 u72 72) u90 90),(R (R Z5779 u36 36) u112 112)⟩,⟨(R (R Z1392 u83 83) u92 92),Z3018,(R Z4878 u72 72),(R Z6080 u70 70)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R u127 Z3252 127),(R Z5102 u90 90),(R Z6456 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6565 u58 58),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1930,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5145 u96 96) u120 120)⟩,⟨⟨(R u15 Z518 15),(R (R Z6977 u70 70) u92 92),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u42 Z2245 42),Z3719,(R Z5615 u36 36)⟩,⟨⟨(R u79 Z747 79),(R (R Z7650 u92 92) u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2670 u20 20) u36 36),(R Z4749 u72 72),(R (R Z5857 u112 112) u120 120)⟩,⟨Z1504,(R Z3094 u58 58),(R (R Z4968 u90 90) u96 96),(R Z6164 u118 118)⟩⟩,⟨⟨⟨Z152,(R Z6680 u116 116),Z152,Z152⟩,(R Z2025 u104 104),Z3380,(R (R Z5511 u36 36) u90 90)⟩,⟨⟨Z585,Z7102,Z585,Z585⟩,(R Z2316 u46 46),Z3774,(R (R Z5708 u36 36) u96 96)⟩,⟨⟨(R u15 Z767 15),(R (R Z7722 u58 58) u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2776 u22 22),(R (R Z4821 u72 72) u90 90),(R (R Z5984 u68 68) u92 92)⟩,⟨(R Z1631 u24 24),(R u127 Z3154 127),(R Z5003 u96 96),(R (R Z6288 u83 83) u118 118)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R (R Z6767 u68 68) u83 83) u92 92),(R Z271 u22 22),(R Z271 u22 22)⟩,Z2095,Z3536,(R (R Z5536 u90 90) u96 96)⟩,⟨⟨(R u79 Z645 79),(R Z7165 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u110 (R Z2400 u106 106) 110) u112 112),Z3863,(R (R Z5749 u96 96) u112 112)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u113 Z2946 113),(R (R Z4857 u72 72) u96 96),(R Z6032 u70 70)⟩,⟨(R Z1789 u36 36),(R u63 Z3233 63),(R Z5033 u120 120),(R (R Z6348 u58 58) u85 85)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R Z6828 u58 58) u68 68) u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2189,Z3641,(R (R Z5577 u90 90) u112 112)⟩,⟨⟨(R u110 Z710 110),(R (R (R Z7432 u85 85) u92 92) u118 118),(R u110 Z710 110),(R u110 Z710 110)⟩,(R u113 Z2531 113),(R (R Z4407 u90 90) u112 112),(R (R Z5786 u36 36) u120 120)⟩,⟨Z1400,(R u63 Z3025 63),(R (R Z4890 u72 72) u112 112),(R (R Z6096 u70 70) u118 118)⟩,⟨Z1894,(R u127 Z3257 127),(R Z5109 u90 90),(R (R Z6486 u92 92) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6580,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u40 Z1937 40),Z3321,(R (R Z5154 u36 36) u120 120)⟩,⟨⟨(R u79 Z543 79),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u79 Z543 79),(R u79 Z543 79)⟩,Z2252,Z3738,(R Z5650 u120 120)⟩,⟨⟨(R u79 Z751 79),(R Z7662 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u49 Z2701 49),(R Z4759 u72 72),(R (R Z5869 u112 112) u120 120)⟩,⟨Z1512,Z3109,(R (R Z4975 u90 90) u112 112),(R (R Z6246 u83 83) u92 92)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z6704 u116 116) u118 118),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u40 Z2033 40),Z3437,(R (R Z5517 u90 90) u112 112)⟩,⟨⟨Z604,(R (R Z7117 u58 58) u92 92),Z604,Z604⟩,(R u110 Z2326 110),Z3799,(R (R Z5716 u36 36) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7746 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u63 Z2815 63),(R (R Z4825 u72 72) u90 90),(R Z5992 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z3165 127),(R Z5010 u96 96),(R Z6300 u85 85)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z6809 u68 68),(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z2130 u106 106),Z3585,(R (R Z5540 u90 90) u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z7295 u83 83) u85 85) u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3874,(R (R Z5757 u36 36) u112 112)⟩,⟨Z1291,(R u113 Z2956 113),(R (R (R Z4864 u36 36) u72 72) u112 112),(R Z6050 u70 70)⟩,⟨Z1799,(R u63 Z3239 63),(R Z5044 u120 120),Z6412⟩⟩,⟨⟨⟨Z455,(R (R Z6862 u58 58) u68 68),Z455,Z455⟩,Z2214,Z3649,(R (R Z5583 u90 90) u112 112)⟩,⟨⟨(R u15 Z731 15),(R (R Z7587 u58 58) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u49 Z2542 49),(R Z4637 u120 120),(R Z5803 u112 112)⟩,⟨Z1407,(R u127 Z3049 127),(R (R Z4899 u72 72) u112 112),(R Z6106 u83 83)⟩,⟨Z1901,(R u127 Z3263 127),Z5115,(R Z6496 u94 94)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6620 u116 116),Z88,Z88⟩,(R (R (R Z1973 u70 70) u104 104) u118 118),Z3352,(R Z5168 u112 112)⟩,⟨⟨(R u79 Z551 79),(R (R Z7000 u58 58) u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2276,Z3758,(R (R Z5660 u96 96) u120 120)⟩,⟨⟨(R u79 Z757 79),(R (R Z7677 u58 58) u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u49 Z2719 49),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z5960 u68 68)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z3123 u92 92) u116 116),(R Z4981 u36 36),(R Z6256 u83 83)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6710 u58 58) u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u40 Z2040 40),Z3460,(R (R Z5522 u36 36) u90 90)⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z7125 u94 94) u116 116),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,Z2347,Z3813,(R Z5724 u96 96)⟩,⟨⟨(R Z1048 u22 22),(R (R Z7768 u58 58) u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u40 Z2862 40),(R Z4836 u72 72),(R Z6012 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z3198 u46 46) u58 58),(R (R Z5017 u36 36) u112 112),(R Z6312 u85 85)⟩⟩,⟨⟨⟨Z364,(R (R Z6815 u68 68) u116 116),Z364,Z364⟩,(R u42 Z2138 42),Z3616,(R (R (R Z5548 u36 36) u90 90) u120 120)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z7341 u83 83) u92 92) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3879,(R (R Z5765 u36 36) u120 120)⟩,⟨Z1349,(R (R Z3013 u90 90) u114 114),(R Z4870 u72 72),(R (R Z6058 u70 70) u94 94)⟩,⟨Z1815,(R u127 Z3248 127),(R (R Z5051 u112 112) u120 120),(R Z6444 u118 118)⟩⟩,⟨⟨⟨(R u42 Z477 42),(R (R (R Z6882 u58 58) u68 68) u116 116),(R u42 Z477 42),(R u42 Z477 42)⟩,Z2229,Z3668,(R Z5599 u96 96)⟩,⟨⟨(R u15 Z735 15),(R (R Z7634 u92 92) u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2597 49),(R (R Z4740 u72 72) u96 96),(R Z5824 u112 112)⟩,⟨Z1447,(R u127 Z3057 127),Z4909,Z6132⟩,⟨Z1918,(R u63 Z3268 63),Z5132,(R (R Z6532 u58 58) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6560 u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u40 Z1925 40),(R u63 Z3273 63),(R (R Z5138 u36 36) u96 96)⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R Z6970 u58 58) u70 70),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,Z2241,Z3713,(R Z5611 u36 36)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7642 u58 58) u92 92) u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2645 u83 83) u116 116),(R Z4746 u72 72),(R Z5833 u112 112)⟩,⟨(R (R Z1497 u85 85) u94 94),Z3089,Z4920,(R Z6159 u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6664 u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,Z2019,Z3372,(R (R (R Z5428 u87 87) u90 90) u120 120)⟩,⟨⟨Z579,(R (R Z7057 u83 83) u94 94),Z579,Z579⟩,(R (R Z2290 u106 106) u112 112),Z3764,(R (R Z5669 u36 36) u120 120)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z7687 u58 58) u92 92) u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2767,(R (R Z4817 u72 72) u90 90),(R Z5978 u68 68)⟩,⟨(R Z1628 u24 24),(R u127 Z3151 127),(R Z4991 u96 96),(R (R Z6282 u83 83) u116 116)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z6736 u68 68) u92 92),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R u40 (R Z2051 u36 36) 40),Z3517,(R (R (R Z5532 u36 36) u90 90) u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z7144 u58 58),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R u110 (R Z2395 u106 106) 110) u112 112),Z3854,(R (R Z5743 u96 96) u112 112)⟩,⟨Z1260,(R u49 Z2932 49),(R (R Z4851 u72 72) u96 96),(R (R Z6026 u58 58) u68 68)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R u110 Z3215 110),Z5027,(R (R Z6340 u85 85) u116 116)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z6824 u68 68) u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3633,(R (R Z5563 u90 90) u120 120)⟩,⟨⟨(R Z696 u46 46),(R (R Z7424 u85 85) u92 92),(R Z696 u46 46),(R Z696 u46 46)⟩,(R u49 Z2518 49),(R (R Z3995 u72 72) u90 90),(R (R (R Z5783 u36 36) u112 112) u120 120)⟩,⟨Z1395,(R u63 Z3019 63),(R (R Z4879 u72 72) u112 112),(R (R Z6090 u70 70) u116 116)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R u127 Z3253 127),(R Z5103 u90 90),(R Z6464 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6566 u58 58),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1931,Z3317,(R Z5146 u96 96)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z6979 u70 70) u92 92) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u42 Z2246 42),Z3733,(R Z5628 u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R Z7651 u58 58) u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2671 u20 20) u36 36),(R Z4750 u72 72),(R Z5858 u112 112)⟩,⟨Z1506,(R Z3095 u58 58),(R (R Z4969 u36 36) u90 90),(R (R Z6234 u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6683 u118 118),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z2027 u104 104),Z3417,(R Z5512 u90 90)⟩,⟨⟨Z587,(R (R Z7107 u92 92) u94 94),Z587,Z587⟩,(R Z2317 u46 46),Z3793,(R (R (R Z5713 u36 36) u96 96) u112 112)⟩,⟨⟨(R u15 Z768 15),(R (R Z7724 u94 94) u116 116),(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2777 u22 22),(R (R (R Z4822 u72 72) u90 90) u112 112),(R (R Z5986 u68 68) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u127 Z3162 127),(R Z5004 u96 96),(R (R Z6290 u58 58) u83 83)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R (R Z6768 u68 68) u83 83) u94 94),(R Z272 u22 22),(R Z272 u22 22)⟩,Z2102,Z3539,(R (R Z5537 u90 90) u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z7166 u58 58),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2401,Z3864,(R (R Z5750 u96 96) u120 120)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u113 Z2947 113),(R (R Z4858 u72 72) u96 96),(R (R Z6038 u70 70) u83 83)⟩,⟨Z1796,(R u63 Z3235 63),Z5034,(R Z6404 u92 92)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2210,Z3642,(R (R Z5578 u90 90) u120 120)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R (R Z7433 u58 58) u85 85) u92 92),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u113 Z2534 113),(R (R Z4576 u36 36) u112 112),(R (R Z5787 u36 36) u120 120)⟩,⟨Z1401,(R u63 Z3035 63),(R (R Z4891 u72 72) u120 120),(R (R Z6098 u58 58) u70 70)⟩,⟨Z1896,(R u127 Z3258 127),(R (R Z5111 u90 90) u112 112),(R (R Z6488 u92 92) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6592 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u40 Z1940 40),Z3325,(R Z5156 u36 36)⟩,⟨⟨(R u79 Z544 79),(R Z6993 u70 70),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u42 Z2254 42),Z3739,(R (R Z5653 u36 36) u96 96)⟩,⟨⟨(R u79 Z752 79),(R (R Z7665 u92 92) u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u49 Z2705 49),(R Z4760 u72 72),Z5915⟩,⟨Z1513,(R (R Z3119 u92 92) u116 116),(R (R Z4976 u90 90) u120 120),(R (R Z6248 u83 83) u92 92)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z6706 u58 58) u116 116),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,(R u40 Z2034 40),Z3452,(R (R Z5518 u90 90) u120 120)⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z7118 u94 94),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,(R u110 Z2329 110),Z3800,(R (R Z5721 u96 96) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7757 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u127 Z2846 127),(R (R Z4827 u72 72) u96 96),(R Z5996 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u127 Z3166 127),(R Z5011 u96 96),(R (R Z6302 u85 85) u92 92)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z6810 u68 68),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z2131 u106 106),Z3613,(R (R Z5541 u90 90) u96 96)⟩,⟨⟨(R u79 Z657 79),(R (R Z7331 u58 58) u83 83),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3875,(R (R Z5758 u36 36) u120 120)⟩,⟨Z1294,(R u113 Z2958 113),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z6052 u70 70)⟩,⟨Z1808,(R u63 Z3241 63),Z5045,(R Z6438 u116 116)⟩⟩,⟨⟨⟨Z459,(R Z6869 u68 68),Z459,Z459⟩,Z2217,Z3661,(R (R Z5584 u90 90) u120 120)⟩,⟨⟨(R u15 Z732 15),(R (R Z7631 u58 58) u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u49 Z2544 49),(R Z4733 u72 72),(R Z5804 u120 120)⟩,⟨Z1410,(R u127 Z3050 127),(R (R Z4901 u72 72) u120 120),(R Z6108 u83 83)⟩,⟨Z1911,(R u63 Z3265 63),(R Z5116 u96 96),(R (R Z6522 u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6623 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1977,Z3353,(R Z5169 u120 120)⟩,⟨⟨(R u79 Z555 79),(R (R Z7014 u70 70) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2277,Z3759,(R Z5661 u96 96)⟩,⟨⟨(R u15 Z760 15),(R (R Z7679 u92 92) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2738 113),(R (R Z4813 u72 72) u90 90),(R (R Z5966 u68 68) u83 83)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z3127 63),(R Z4987 u112 112),(R Z6260 u83 83)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6711 u58 58) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u40 Z2044 40),Z3465,(R Z5526 u90 90)⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z7126 u94 94) u118 118),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,(R u110 Z2382 110),Z3816,(R (R Z5728 u96 96) u112 112)⟩,⟨⟨(R Z1153 u24 24),(R Z7835 u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2870,(R Z4837 u72 72),(R (R Z6018 u68 68) u116 116)⟩,⟨Z1712,(R (R Z3200 u46 46) u58 58),(R (R Z5018 u36 36) u120 120),(R Z6316 u85 85)⟩⟩,⟨⟨⟨(R u40 Z366 40),(R (R Z6817 u58 58) u68 68),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u42 Z2140 42),Z3618,(R (R Z5550 u36 36) u90 90)⟩,⟨⟨Z671,(R (R (R Z7342 u58 58) u83 83) u92 92),Z671,Z671⟩,(R Z2477 u46 46),Z3881,(R (R Z5775 u36 36) u112 112)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R Z4872 u72 72) u112 112),(R (R Z6059 u70 70) u94 94)⟩,⟨Z1817,(R u127 Z3249 127),(R Z5052 u112 112),(R (R Z6450 u92 92) u94 94)⟩⟩,⟨⟨⟨(R u42 Z478 42),(R (R Z6889 u70 70) u92 92),(R u42 Z478 42),(R u42 Z478 42)⟩,Z2236,Z3689,(R (R Z5604 u96 96) u112 112)⟩,⟨⟨(R u15 Z737 15),(R (R Z7635 u92 92) u94 94),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u49 Z2598 49),(R (R Z4741 u36 36) u72 72),(R Z5825 u120 120)⟩,⟨Z1452,(R u127 Z3061 127),(R Z4910 u96 96),Z6136⟩,⟨Z1920,(R u63 Z3269 63),(R Z5134 u112 112),Z6539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13660 ok13660)
