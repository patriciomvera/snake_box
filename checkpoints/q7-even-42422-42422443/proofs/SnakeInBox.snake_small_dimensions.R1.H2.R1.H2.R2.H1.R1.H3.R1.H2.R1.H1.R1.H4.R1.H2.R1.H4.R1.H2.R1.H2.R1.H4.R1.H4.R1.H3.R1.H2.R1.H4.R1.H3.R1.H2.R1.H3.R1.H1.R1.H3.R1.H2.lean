import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s20578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862972507520915324956) (lf 57349) (lf 57349)) (node (lf 1089973376620322962) (lf 108858027065356) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16980353181) (lf 120952453414932) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 13624369291) (lf 12214255656) (lf 13624369291) (lf 13624369291)) (node (lf 137451705688242) (lf 107764957872170) (lf 137451705688242) (lf 137451705688242)) (node (lf 13282196226605658701896) (lf 107756703416362) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3522871)) (node (node (lf 101165808402568) (lf 123157382692916) (lf 101165808402568) (lf 101165808402568)) (node (lf 8486430125394151096454) (lf 122608834936902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905641320629) (lf 1098986069003108412) (lf 136905641320629) (lf 136905641320629)) (lf 3162467)) (node (node (lf 4362346513) (lf 9150666034429723279432) (lf 4362346513) (lf 4362346513)) (node (lf 8929206034056095482002) (lf 9002956938666584981512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727732084845) (lf 12885450816))) (node (node (node (lf 1204363) (lf 9297978754052024352796) (lf 1204363) (lf 1204363)) (node (lf 12416622771) (lf 14965620756) (lf 12416622771) (lf 12416622771)) (node (lf 17248821469) (lf 945857082320945172) (lf 17248821469) (lf 17248821469)) (lf 3293453)) (node (node (lf 7600842263877932630150) (lf 1117002666804314152) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 1004411580500721714) (lf 516155) (lf 516155)) (node (lf 1639378441600868452) (lf 134148204101674) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195205)) (node (node (lf 12550627475) (lf 7379562422871689527354) (lf 12550627475) (lf 12550627475)) (node (lf 13490495625) (lf 12818677848) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 1098986069003272260) (lf 8121147447) (lf 8121147447)) (lf 3457393)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (node (lf 135804116066455) (lf 107756703268876) (lf 135804116066455) (lf 135804116066455)) (lf 139105000128732) (lf 1008926169741606947))) (node (node (node (lf 2617319431) (lf 7896107269240841109532) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925142) (lf 111057050353684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 107759387836436) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 5570453523) (lf 7896017207143898185774) (lf 5570453523) (lf 5570453523)) (node (lf 12953526433) (lf 107758515421244) (lf 12953526433) (lf 12953526433)) (node (lf 1657395039200723052) (lf 891810590002561074) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359055)) (node (node (lf 85837127663781805736280084) (lf 109964048269376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 43435743043599) (lf 1098953083653816328) (lf 43435743043599) (lf 43435743043599)) (lf 8121131097) (lf 3187075)) (node (node (lf 10994736881380117200906) (lf 107764958093380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278219) (lf 108856349261836) (lf 51133398278219) (lf 51133398278219)) (lf 2056383) (lf 8043564121643404345360))) (node (node (node (lf 22541129293831) (lf 9150593952646429409308) (lf 22541129293831) (lf 22541129293831)) (node (lf 136902151184567) (lf 1004403883113906214) (lf 136902151184567) (lf 136902151184567)) (node (lf 843815) (lf 882796790993616934) (lf 843815) (lf 843815)) (lf 3408175)) (node (node (lf 1237015) (lf 7379535397975390371892) (lf 1237015) (lf 1237015)) (node (lf 1459221259480481796) (lf 1004418178778546244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662515) (lf 1098979471933276216) (lf 16443662515) (lf 16443662515)) (lf 3293529)) (node (node (lf 1319055) (lf 9298239982621621616704) (lf 1319055) (lf 1319055)) (node (lf 123159128375440) (lf 7748434226463977652232) (lf 123159128375440) (lf 123159128375440)) (lf 8389615707) (lf 98959536488483)) (node (node (lf 131954281660560) (lf 105012488142856) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810525) (lf 7248478220) (lf 1810525) (lf 1810525)) (lf 17249050873) (lf 136349106503696)))) (node (node (node (node (lf 90119) (lf 6862999529118679597084) (lf 90119) (lf 90119)) (node (lf 64325255864371) (lf 115455096930316) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 97860561813524) (lf 778331) (lf 778331)) (lf 3318163)) (node (node (lf 1206973497100812292) (lf 900822184887795752) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35738222026781) (lf 12818513962) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 134148203708458) (lf 7315742795) (lf 7315742795)) (lf 3178813)) (node (node (lf 101165808402568) (lf 8043744285419708792884) (lf 101165808402568) (lf 101165808402568)) (node (lf 48933166964805) (lf 990902975072010314) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980582645) (lf 120952453791804) (lf 16980582645) (lf 16980582645)) (lf 3342691)) (node (node (lf 12953329821) (lf 123159127523406) (lf 12953329821) (lf 12953329821)) (node (lf 16443482309) (lf 97859890479116) (lf 16443482309) (lf 16443482309)) (lf 68727329366109) (lf 1008916280780783688))) (node (node (node (lf 1089541) (lf 8264979100320919928860) (lf 1089541) (lf 1089541)) (node (lf 134152768102578) (lf 105015708942356) (lf 134152768102578) (lf 134152768102578)) (node (lf 876645) (lf 1098979471933243412) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 1224996691971784716) (lf 14630469672) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564859) (lf 122607492595762) (lf 1564859) (lf 1564859)) (node (lf 7584210991) (lf 882803388063383602) (lf 7584210991) (lf 7584210991)) (lf 3342661)) (node (node (lf 14698373275) (lf 9150449853951027707962) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 134155384815704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712130775) (lf 108858899628102) (lf 16712130775) (lf 16712130775)) (lf 3424627)) (node (node (lf 88859811120682653817520134) (lf 136355548954736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1108007568553853078) (lf 97860561813516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007727) (lf 702640709391581200))) (node (node (node (lf 4764917767) (lf 9150485866255372320796) (lf 4764917767) (lf 4764917767)) (node (lf 35737953558581) (lf 12818513940) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 111056580591636) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 12013756563) (lf 9297996778346138517550) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 111057050353724) (lf 581699) (lf 581699)) (node (lf 7986913395) (lf 945853785531105330) (lf 7986913395) (lf 7986913395)) (lf 3539279)) (node (node (lf 120957017759898) (lf 113262583201856) (lf 120957017759898) (lf 120957017759898)) (node (lf 16040714443) (lf 882780298318872584) (lf 16040714443) (lf 16040714443)) (lf 8120901689) (lf 3416479)) (node (node (lf 11142328850567594852366) (lf 1004393985495842824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 134148203708428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079) (lf 8043600150440423374864))) (node (node (node (lf 79791760605864921497911300) (lf 9298275991627431346204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16711688377) (lf 1004410480183771174) (lf 16711688377) (lf 16711688377)) (node (lf 16040911015) (lf 909818390100131878) (lf 16040911015) (lf 16040911015)) (lf 3522863)) (node (node (lf 10256777044238822162438) (lf 9297996781644673400884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 47834058006599) (lf 107764958199876) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846315699) (lf 882806689282687032) (lf 16846315699) (lf 16846315699)) (lf 3490139)) (node (node (lf 1269903) (lf 119860189937736) (lf 1269903) (lf 1269903)) (node (lf 131956429357200) (lf 828737104132898824) (lf 131956429357200) (lf 131956429357200)) (lf 8255135803) (lf 123158389325864)) (node (node (lf 63225878437907) (lf 1099000913752653832) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057693) (lf 134148204101644) (lf 68725987057693) (lf 68725987057693)) (lf 17249018097) (lf 8265123208911926280208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952078723155656732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286613) (lf 12818677772) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827035) (lf 945853783786012692) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 3154255887) (lf 12885426216) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 860288695843356722) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 108858899480618) (lf 16846250187) (lf 16846250187)) (lf 3350935)) (node (node (lf 3959660571) (lf 9297996782744185028662) (lf 3959660571) (lf 3959660571)) (node (lf 4899528713) (lf 115455096979538) (lf 4899528713) (lf 4899528713)) (node (lf 16712114357) (lf 134148204101692) (lf 16712114357) (lf 16712114357)) (lf 3178861)) (node (node (lf 1843361) (lf 119861129461846) (lf 1843361) (lf 1843361)) (node (lf 1761367) (lf 5905743884) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700) (lf 15033172003))) (node (node (node (lf 1409392645) (lf 7379562406379015110684) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855654) (lf 12818284564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942115) (lf 115454224334868) (lf 942115) (lf 942115)) (lf 3195157)) (node (node (lf 1204243) (lf 16912449576) (lf 1204243) (lf 1204243)) (node (lf 35738222010401) (lf 882810542673657912) (lf 35738222010401) (lf 35738222010401)) (node (lf 16175194319) (lf 990889780730888242) (lf 16175194319) (lf 16175194319)) (lf 3260743)) (node (node (lf 33537051025429) (lf 117660227125306) (lf 33537051025429) (lf 33537051025429)) (node (lf 120410416439435) (lf 74768132964360) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781975) (lf 1098989367538319434) (lf 16577781975) (lf 16577781975)) (lf 3195253)) (node (node (lf 126456052433063) (lf 9150566962934502342742) (lf 126456052433063) (lf 126456052433063)) (node (lf 66526426882121) (lf 97863783038988) (lf 66526426882121) (lf 66526426882121)) (lf 2105595) (lf 8264843985735028801552))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023607) (lf 122610311200788) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 7248478228) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 29139004465171) (lf 131953073193006) (lf 29139004465171) (lf 29139004465171)) (node (lf 1630403) (lf 14966161468) (lf 1630403) (lf 1630403)) (node (lf 7986896947) (lf 990889781804892210) (lf 7986896947) (lf 7986896947)) (lf 3277139)) (node (node (lf 270359) (lf 131954281152576) (lf 270359) (lf 270359)) (node (lf 15101190345) (lf 747672308961034248) (lf 15101190345) (lf 15101190345)) (lf 140754200477940) (lf 3383707)) (node (node (lf 1071961176664227982) (lf 882780300131205128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 1098986069003108364) (lf 121510733439131) (lf 121510733439131)) (lf 8658067553) (lf 8043645186436697161744))) (node (node (node (lf 13490069641) (lf 819754091852234792) (lf 13490069641) (lf 13490069641)) (node (lf 33539064422427) (lf 105014501408806) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108016365720617126) (lf 882803388063301674) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309875)) (node (node (lf 1761431) (lf 8855301945472603127860) (lf 1761431) (lf 1761431)) (node (lf 98531217821732469624815622) (lf 1098986069003329604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727597867109) (lf 101162318233656) (lf 68727597867109) (lf 68727597867109)) (lf 3318163)) (node (node (lf 1564823) (lf 138551887888456) (lf 1564823) (lf 1564823)) (node (lf 12470512453668972421186) (lf 74772696760328) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16980598971) (lf 1116999921649516590)) (node (node (lf 92487031319405306755432466) (lf 105014500835340) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101305051) (lf 97859890659348) (lf 15101305051) (lf 15101305051)) (lf 17248952513) (lf 819740897712603164)))) (node (node (node (node (lf 1597573) (lf 7084369465202851627036) (lf 1597573) (lf 1597573)) (node (lf 11363464596172608782356) (lf 134155384815628) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12986944728738600517664) (lf 1098976173398310932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178765)) (node (node (lf 13892706443) (lf 1135012667535654952) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810909) (lf 882810542271004722) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314408036) (lf 1098993765584617514) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506497)) (node (node (lf 10537361555) (lf 109963377180726) (lf 10537361555) (lf 10537361555)) (node (lf 5973286921) (lf 1099000918718709842) (lf 5973286921) (lf 5973286921)) (node (lf 16443547829) (lf 945863679793578052) (lf 16443547829) (lf 16443547829)) (lf 3342701)) (node (node (lf 417827) (lf 138552827412566) (lf 417827) (lf 417827)) (node (lf 65426781003799) (lf 1098969576328445964) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609606975708) (lf 16644595832))) (node (node (node (lf 13221568645) (lf 9150449837458353291292) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957911) (lf 107758515421204) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 134148203708436) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 5570207763) (lf 1117010363385823272) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601592) (lf 105015709368376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8855513644349823500462) (lf 882803389405626418) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244363)) (node (node (lf 33537050976269) (lf 138550948364346) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053955576127045770) (lf 882780298318807048) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2039929) (lf 3252619)) (node (node (lf 2751782921) (lf 9298276025712291807322) (lf 2751782921) (lf 2751782921)) (node (lf 1549304248486510664) (lf 945857082320945164) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 2105535) (lf 9664004112))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (node (lf 66524279119913) (lf 105014500868134) (lf 66524279119913) (lf 66524279119913)) (node (lf 2007269) (lf 134148204101652) (lf 2007269) (lf 2007269)) (lf 3260715)) (node (node (lf 1243022086335799314) (lf 7084369478396991160372) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1459221259681833026) (lf 1004411581708681284) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 111830139851395719213236274) (lf 945857082320977976) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3178841)) (node (node (lf 778255) (lf 9298140903429819285568) (lf 778255) (lf 778255)) (node (lf 15101190289) (lf 1098953083654062088) (lf 15101190289) (lf 15101190289)) (lf 140754200477880) (lf 3539327)) (node (node (lf 16174817455) (lf 909801897895477256) (lf 16174817455) (lf 16174817455)) (node (lf 9224371956933029675210) (lf 1098989367538040844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034753) (lf 9150485859658302554128))) (node (node (node (lf 5033271307) (lf 12080021544) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550665754) (lf 105015306240042) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121098313) (lf 1098976173398310954) (lf 8121098313) (lf 8121098313)) (lf 3359031)) (node (node (lf 14429642887) (lf 9298059832039456702516) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 108858027212870) (lf 127008023060679) (lf 127008023060679)) (node (lf 13724918087124272316468) (lf 945863679390810172) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3473761)) (node (node (lf 1318945) (lf 8265123239698251857992) (lf 1318945) (lf 1318945)) (node (lf 14698602707) (lf 7305793433487435923464) (lf 14698602707) (lf 14698602707)) (lf 16846250171) (lf 963869282075574307)) (node (node (lf 837769598330101906) (lf 12818284556) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139103053766813) (lf 108856349114388) (lf 139103053766813) (lf 139103053766813)) (lf 3187075) (lf 10469310492))))) (node (node (node (node (node (lf 90117) (lf 95667980976156) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 122608834625548) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520860) (lf 7248101396) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260675)) (node (node (lf 111061010333835) (lf 1116992771199516712) (lf 111061010333835) (lf 111061010333835)) (node (lf 1126004372998078618) (lf 107758515421226) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282160192310947151912) (lf 111055640952874) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3359035)) (node (node (lf 10738647176) (lf 131953475846196) (lf 10738647176) (lf 10738647176)) (node (lf 8486466154191170060422) (lf 1098987168514957382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980549875) (lf 108857557303356) (lf 16980549875) (lf 16980549875)) (lf 3195235)) (node (node (lf 6509830161) (lf 9298276015816687157320) (lf 6509830161) (lf 6509830161)) (node (lf 14832787653) (lf 74774039166984) (lf 14832787653) (lf 14832787653)) (lf 68727732019293) (lf 13087801408))) (node (node (node (lf 1597579) (lf 7084387479601361141788) (lf 1597579) (lf 1597579)) (node (lf 134702591025331) (lf 105015306240020) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101304993) (lf 101160975794196) (lf 15101304993) (lf 15101304993)) (lf 3326221)) (node (node (lf 1187857) (lf 1135017065582231592) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 945853783786119218) (lf 516151) (lf 516151)) (node (lf 7584211051) (lf 828760191998033970) (lf 7584211051) (lf 7584211051)) (lf 3227973)) (node (node (lf 14698111123) (lf 105565599039546) (lf 14698111123) (lf 14698111123)) (node (lf 110514207752328) (lf 7248535640) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986896983) (lf 1098986069003436100) (lf 7986896983) (lf 7986896983)) (lf 3482023)) (node (node (lf 30239724216359) (lf 131956428636256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1108007568553951430) (lf 7248101388) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140754468896988) (lf 1117015865977405536))) (node (node (node (lf 4764803079) (lf 8043681221830785957916) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651826838) (lf 122609103093780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 1098986069003108372) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 82814444134824463330082835) (lf 6863008546213539004462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 17248559289) (lf 122608700391484) (lf 17248559289) (lf 17248559289)) (node (lf 1974511) (lf 909824987169898546) (lf 1974511) (lf 1974511)) (lf 3440975)) (node (node (lf 85837127663781805736280076) (lf 8855337980866691924032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12322920488879339945998) (lf 801715503818244104) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121131065) (lf 3219847)) (node (node (lf 1433647) (lf 74773166129160) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 115454224334860) (lf 67626072694859) (lf 67626072694859)) (lf 2023663) (lf 98965710602256))) (node (node (node (lf 22541129293829) (lf 9298167905236374257692) (lf 22541129293829) (lf 22541129293829)) (node (lf 16711622839) (lf 105014501015590) (lf 16711622839) (lf 16711622839)) (node (lf 7986798631) (lf 91265371176998) (lf 7986798631) (lf 7986798631)) (lf 3440943)) (node (node (lf 3691175955) (lf 102266661453876) (lf 3691175955) (lf 3691175955)) (node (lf 15369576645) (lf 107758515585092) (lf 15369576645) (lf 15369576645)) (node (lf 16577880275) (lf 7305793459875714990136) (lf 16577880275) (lf 16577880275)) (lf 3342681)) (node (node (lf 1564833) (lf 9298276011418640646208) (lf 1564833) (lf 1564833)) (node (lf 131955221397648) (lf 801715506368626696) (lf 131955221397648) (lf 131955221397648)) (lf 8389615675) (lf 98960543219752)) (node (node (lf 1466419) (lf 74774039224328) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 134148203937804) (lf 68725987057755) (lf 68725987057755)) (lf 17249050865) (lf 138548129792016)))) (node (node (node (node (lf 155655) (lf 7084360458003596869660) (lf 155655) (lf 155655)) (node (lf 33538661834773) (lf 12818513932) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 882803388063301652) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 1206980094170578948) (lf 12482723880) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723839311931) (lf 134153237332010) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 107758045659178) (lf 7315742763) (lf 7315742763)) (lf 3244349)) (node (node (lf 12349341832) (lf 9298239976024551850036) (lf 12349341832) (lf 12349341832)) (node (lf 4899528773) (lf 111057922941002) (lf 4899528773) (lf 4899528773)) (node (lf 139104933028021) (lf 7248478268) (lf 139104933028021) (lf 139104933028021)) (lf 3178857)) (node (node (lf 15100813469) (lf 131955220676686) (lf 15100813469) (lf 15100813469)) (node (lf 14765670596) (lf 101158828015628) (lf 14765670596) (lf 14765670596)) (lf 68727329366077) (lf 1117002671837872200))) (node (node (node (lf 872488965) (lf 8855274910680699322396) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 101161445556244) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 107756703416340) (lf 942181) (lf 942181)) (lf 3522833)) (node (node (lf 1224996691971784712) (lf 15033172008) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564855) (lf 105015306715186) (lf 1564855) (lf 1564855)) (node (lf 7449731119) (lf 909824986230259762) (lf 7449731119) (lf 7449731119)) (lf 3162439)) (node (node (lf 8043618171440365453450) (lf 9298023806540972556346) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 120953527591004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130743) (lf 1098987168515063878) (lf 16712130743) (lf 16712130743)) (lf 3506547)) (node (node (lf 100617059360903) (lf 138554572243056) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798001593970114710) (lf 882803388063301644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007711) (lf 7084252365015470014480))) (node (node (node (lf 4765048839) (lf 9298059818845317169180) (lf 4765048839) (lf 4765048839)) (node (lf 31339772813353) (lf 6376062996) (lf 31339772813353) (lf 31339772813353)) (node (lf 893029) (lf 115455969345556) (lf 893029) (lf 893029)) (lf 3490079)) (node (node (lf 14161240211) (lf 105564793733166) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 122609640030268) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 990889780731117618) (lf 7852679251) (lf 7852679251)) (lf 3162451)) (node (node (lf 120957017759898) (lf 117660629778496) (lf 120957017759898) (lf 120957017759898)) (node (lf 13893197967) (lf 891787497707831304) (lf 13893197967) (lf 13893197967)) (lf 113643749955258445950812216) (lf 3506557)) (node (node (lf 11142328850567594819598) (lf 105012487602184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 891820483057057804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445859000902036996286) (lf 102264245534736))) (node (node (node (lf 9740205152082650513412) (lf 810743593928343592) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1116998273120780468) (lf 1004411579695415334) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577781959) (lf 91266713583654) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 1237139) (lf 7379562419573154644020) (lf 1237139) (lf 1237139)) (node (lf 98531217821735768226848834) (lf 107759388057668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16309182643) (lf 9002893914660080746552) (lf 16309182643) (lf 16309182643)) (lf 3178845)) (node (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 882780298319200264) (lf 1728595) (lf 1728595)) (lf 16980599027) (lf 136352529055784)) (node (node (lf 92484965266054652776169490) (lf 12817956876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1567320846489067610) (lf 801731996492808212) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17249018081) (lf 8855419019271705673744)))) (node (node (node (node (lf 1106053) (lf 8855247889082935050268) (lf 1106053) (lf 1106053)) (node (lf 64325524332597) (lf 7248535564) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827031) (lf 97862440861716) (lf 1827031) (lf 1827031)) (lf 3227913)) (node (node (lf 5301739535) (lf 963875879145439272) (lf 5301739535) (lf 5301739535)) (node (lf 35738221977629) (lf 97860763222066) (lf 35738221977629) (lf 35738221977629)) (node (lf 137454927306954) (lf 1098987168514752554) (lf 137454927306954) (lf 137454927306954)) (lf 3375425)) (node (node (lf 6107144219) (lf 105565330604086) (lf 6107144219) (lf 6107144219)) (node (lf 5973286981) (lf 122609640079442) (lf 5973286981) (lf 5973286981)) (node (lf 16980549861) (lf 891820484265033796) (lf 16980549861) (lf 16980549861)) (lf 3244397)) (node (node (lf 15101075617) (lf 123159664394326) (lf 15101075617) (lf 15101075617)) (node (lf 48934106587207) (lf 7247921164) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792886373586534460) (lf 15033172035))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 6375833620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 5906071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925)) (node (node (lf 1543675923) (lf 963883575726948392) (lf 1543675923) (lf 1543675923)) (node (lf 70922862567481) (lf 882806688410271800) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040943791) (lf 97863783120946) (lf 16040943791) (lf 16040943791)) (lf 3293511)) (node (node (lf 33537051025421) (lf 123157785346106) (lf 33537051025421) (lf 33537051025421)) (node (lf 129206509461643) (lf 74769609359368) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781943) (lf 115455969394770) (lf 16577781943) (lf 16577781943)) (lf 3228021)) (node (node (lf 126455515504774) (lf 8855446079352376918102) (lf 126455515504774) (lf 126455515504774)) (node (lf 66526963769417) (lf 1098976173398310924) (lf 66526963769417) (lf 66526963769417)) (lf 2105591) (lf 819734300642836496))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136297) (lf 7248535572) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693637) (lf 134148203937812) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 29139004465157) (lf 136351119769646) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 134148203995196) (lf 1663171) (lf 1663171)) (node (lf 8255332435) (lf 1098976173398786098) (lf 8255332435) (lf 8255332435)) (lf 3342675)) (node (node (lf 221207) (lf 136352327729216) (lf 221207) (lf 221207)) (node (lf 16174932169) (lf 74770817564680) (lf 16174932169) (lf 16174932169)) (lf 1153058410315284664) (lf 3441023)) (node (node (lf 1581231) (lf 1004410478170505224) (lf 1581231) (lf 1581231)) (node (lf 138003542139083) (lf 108857557303308) (lf 138003542139083) (lf 138003542139083)) (lf 8658067521) (lf 8265006115321614434320))) (node (node (node (lf 900799099506311300) (lf 837768490630152232) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 67624059232299) (lf 1098983323579875366) (lf 67624059232299) (lf 67624059232299)) (node (lf 8121098343) (lf 909824986230177834) (lf 8121098343) (lf 8121098343)) (lf 3326259)) (node (node (lf 12282159251) (lf 9298023803242437673012) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 1099000917779185732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727597867061) (lf 1098979471933669432) (lf 68727597867061) (lf 68727597867061)) (lf 3375457)) (node (node (lf 1826967) (lf 7896134315027861192776) (lf 1826967) (lf 1826967)) (node (lf 12470404365078690807826) (lf 990866690986704904) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846315739) (lf 12080021539)) (node (node (lf 102816619602099) (lf 12818137100) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709890977949) (lf 101158828195860) (lf 123709890977949) (lf 123709890977949)) (lf 17248821441) (lf 837755296490520604)))) (node (node (node (node (lf 1138823) (lf 7379517370382741323804) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966136882) (lf 105014500835348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 106390194929471084095537184) (lf 101159096746004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195149)) (node (node (lf 11745222791) (lf 13422362664) (lf 11745222791) (lf 11745222791)) (node (lf 11658900736126696718364) (lf 882803389875388466) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1639371844329750628) (lf 7248478250) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522881)) (node (node (lf 10537361547) (lf 123157516910646) (lf 10537361547) (lf 10537361547)) (node (lf 13490512069) (lf 120959097602136) (lf 13490512069) (lf 13490512069)) (node (lf 9298276040563618513076) (lf 945863681135755332) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3285391)) (node (node (lf 1482885) (lf 123159932829786) (lf 1482885) (lf 1482885)) (node (lf 103367511432038939215151126) (lf 97859890659340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140754468946164) (lf 16913031292))) (node (node (node (lf 1613957) (lf 9298023790048298139676) (lf 1613957) (lf 1613957)) (node (lf 135802102669491) (lf 122608700391444) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 891820483057057812) (lf 1876163) (lf 1876163)) (lf 3277079)) (node (node (lf 3422740499) (lf 1080987063388209192) (lf 3422740499) (lf 3422740499)) (node (lf 96718788228421268288241696) (lf 101162318291000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 882803390747803698) (lf 1974385) (lf 1974385)) (lf 3260747)) (node (node (lf 51129237020685) (lf 9298167921729048674362) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173196812426) (lf 891787497707765768) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8121147509) (lf 3424633)) (node (node (lf 3825541129) (lf 9150666047623862812768) (lf 3825541129) (lf 3825541129)) (node (lf 12691900407449987498056) (lf 101160975794188) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2056439) (lf 981863889644093456))) (node (node (node (lf 13355901063) (lf 9150548916650155622428) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 860285396503117862) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876165) (lf 91263491981350) (lf 1876165) (lf 1876165)) (lf 3309867)) (node (node (lf 1243022085866012676) (lf 100067638165556) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1459205866317692932) (lf 909834883244310596) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577896691) (lf 101160975827000) (lf 16577896691) (lf 16577896691)) (lf 3211609)) (node (node (lf 86441664369572614215221262) (lf 8855446067257749012544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16175079625) (lf 801715504489578504) (lf 16175079625) (lf 16175079625)) (lf 140754200461496) (lf 1116999919636250640)) (node (node (lf 1581201) (lf 945830694914506760) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675162) (lf 115454627168268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969249) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 1135006070465789992) (lf 2885902347) (lf 2885902347)) (node (lf 94905178124558541550600218) (lf 105015708942378) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098281) (lf 101159096746026) (lf 8121098281) (lf 8121098281)) (lf 3424567)) (node (node (lf 14429905047) (lf 113261777895476) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 122608834773062) (lf 127008023109831) (lf 127008023109831)) (node (lf 13724936101522781798452) (lf 107758045659196) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3490145)) (node (node (lf 2214830097) (lf 9150566955237920948296) (lf 2214830097) (lf 2214830097)) (node (lf 16309215443) (lf 882780299661443080) (lf 16309215443) (lf 16309215443)) (lf 16846119099) (lf 963869282075697204)) (node (node (lf 1089973376620331187) (lf 14965768204) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16980386013) (lf 111055640805396) (lf 16980386013) (lf 16980386013)) (lf 3195139) (lf 1080949679992406044))))) (node (node (node (node (node (lf 155653) (lf 9297942725255005323292) (lf 155653) (lf 155653)) (node (lf 33538930286643) (lf 111057050353676) (lf 33538930286643) (lf 33538930286643)) (node (lf 1826911) (lf 134148203560980) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 15944059559947) (lf 1135007169977434152) (lf 15944059559947) (lf 15944059559947)) (node (lf 137451705688218) (lf 108864469516330) (lf 137451705688218) (lf 137451705688218)) (node (lf 13282196221107966115880) (lf 5906071594) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3391803)) (node (node (lf 12349341846) (lf 136351522422836) (lf 12349341846) (lf 12349341846)) (node (lf 8486466157489704943750) (lf 1099000917913403462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104664576181) (lf 1098987168514752572) (lf 139104664576181) (lf 139104664576181)) (lf 3260771)) (node (node (lf 6510092321) (lf 117661569302606) (lf 6510092321) (lf 6510092321)) (node (lf 16443482323) (lf 1098953083654602760) (lf 16443482323) (lf 16443482323)) (lf 70926889558125) (lf 13423370312))) (node (node (node (lf 1597587) (lf 7379535384781250838556) (lf 1597587) (lf 1597587)) (node (lf 16443154611) (lf 97862910623764) (lf 16443154611) (lf 16443154611)) (node (lf 1153045214564941984) (lf 990893079265738772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377)) (node (node (lf 9346855575561) (lf 13825065000) (lf 9346855575561) (lf 9346855575561)) (node (lf 516143) (lf 945853784658690098) (lf 516143) (lf 516143)) (node (lf 7584211047) (lf 7231952437086679138354) (lf 7584211047) (lf 7584211047)) (lf 3260741)) (node (node (lf 12550627467) (lf 8265006138411358617658) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 134153237332056) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 909835982286176326) (lf 7986667575) (lf 7986667575)) (lf 3506545)) (node (node (lf 56628003266567) (lf 136354475212896) (lf 56628003266567) (lf 56628003266567)) (node (lf 999917328870719638) (lf 134148203560972) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056879) (lf 1117024662070427760))) (node (node (node (lf 4764852231) (lf 8265042150715703230492) (lf 4764852231) (lf 4764852231)) (node (lf 9076653868811560468630) (lf 115455096930324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 108857557303316) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 12013723795) (lf 7084387489496965791790) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231119008) (lf 108864469516348) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2105585) (lf 909824988512075826) (lf 2105585) (lf 2105585)) (lf 3457359)) (node (node (lf 10738704538) (lf 9150485886046581620800) (lf 10738704538) (lf 10738704538)) (node (lf 12322920488879339913230) (lf 828737101985120264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8658034777) (lf 3375485)) (node (node (lf 25841409253391) (lf 74773166194696) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033349713947) (lf 5906071564) (lf 50033349713947) (lf 50033349713947)) (lf 2023647) (lf 7896017190651223769104))) (node (node (node (lf 40134926016521) (lf 9150666010240467468316) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953526453) (lf 882810541465698342) (lf 12953526453) (lf 12953526453)) (node (lf 6912794663) (lf 91266713354278) (lf 6912794663) (lf 6912794663)) (lf 3457327)) (node (node (lf 5838659603) (lf 8264979113515059462196) (lf 5838659603) (lf 5838659603)) (node (lf 1026930679425286276) (lf 122608700555332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577880243) (lf 7748515317645549535288) (lf 16577880243) (lf 16577880243)) (lf 3359067)) (node (node (lf 1826977) (lf 113263120072776) (lf 1826977) (lf 1826977)) (node (lf 131956429406352) (lf 801715507710803976) (lf 131956429406352) (lf 131956429406352)) (lf 8255332411) (lf 100059182333987)) (node (node (lf 32439284441139) (lf 1098983321566609416) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 120953527566348) (lf 53332555816989) (lf 53332555816989)) (lf 17249050849) (lf 8043708236831480463376)))) (node (node (node (node (lf 155659) (lf 7379508363183486566428) (lf 155659) (lf 155659)) (node (lf 64325524299827) (lf 6376062988) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 891810587452260372) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 1171471) (lf 1135009369000722472) (lf 1171471) (lf 1171471)) (node (lf 33539064504349) (lf 134148203995178) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 107759387836458) (lf 7181262891) (lf 7181262891)) (lf 3309885)) (node (node (lf 1269787) (lf 7084387493895012302902) (lf 1269787) (lf 1269787)) (node (lf 5973286983) (lf 1098989367538212938) (lf 5973286983) (lf 5973286983)) (node (lf 16712114405) (lf 134148203937852) (lf 16712114405) (lf 16712114405)) (lf 3211625)) (node (node (lf 1319057) (lf 136353267253326) (lf 1319057) (lf 1319057)) (node (lf 16376283332) (lf 4026695692) (lf 16376283332) (lf 16376283332)) (lf 68727329235005) (lf 14362894422))) (node (node (node (lf 1409359877) (lf 9150422815860589019164) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 122607894986772) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 108856349261844) (lf 942183) (lf 942183)) (lf 3490067)) (node (node (lf 1224996691971768328) (lf 16107044904) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564847) (lf 1099000916571226162) (lf 1564847) (lf 1564847)) (node (lf 16175194347) (lf 945853783786094642) (lf 16175194347) (lf 16175194347)) (lf 3211591)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 134148204101727) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880279) (lf 945866978328461386) (lf 16577880279) (lf 16577880279)) (lf 3539315)) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287348809) (lf 891810587452260364) (lf 53332287348809) (lf 53332287348809)) (lf 909375) (lf 85771570872336))) (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136309) (lf 14965997588) (lf 66524279136309) (lf 66524279136309)) (node (lf 958565) (lf 1098993765584617492) (lf 958565) (lf 958565)) (lf 3522847)) (node (node (lf 14161436819) (lf 109962840309806) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 12818513980) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 97863783350322) (lf 7852679219) (lf 7852679219)) (lf 3195219)) (node (node (lf 14765236378) (lf 119859653066816) (lf 14765236378) (lf 14765236378)) (node (lf 16040714439) (lf 990866690986377224) (lf 16040714439) (lf 16040714439)) (lf 136905775554745) (lf 3539325)) (node (node (lf 11745419407) (lf 74771019038728) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439179) (lf 107758045659148) (lf 121510733439179) (lf 121510733439179)) (lf 8658067577) (lf 8043618164838932889616))) (node (node (node (lf 13490004103) (lf 837765192095219752) (lf 13490004103) (lf 13490004103)) (node (lf 1531963) (lf 1004418176765280294) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 1098969576329019430) (lf 16577781927) (lf 16577781927)) (lf 3227955)) (node (node (lf 1237127) (lf 105565196386356) (lf 1237127) (lf 1237127)) (node (lf 98530627489893313900199942) (lf 122608700719172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007157) (lf 891813887195267128) (lf 2007157) (lf 2007157)) (lf 3244381)) (node (node (lf 1826971) (lf 131954818023496) (lf 1826971) (lf 1826971)) (node (lf 63227757748243) (lf 891787497708158984) (lf 63227757748243) (lf 63227757748243)) (lf 16980599019) (lf 138546786926627)) (node (node (lf 92487031319406406334308386) (lf 6375505932) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1567305453124927516) (lf 828753594659684372) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 17249018049) (lf 9150566924451595370512)))) (node (node (node (node (lf 1138821) (lf 9297969746852769595420) (lf 1138821) (lf 1138821)) (node (lf 64325255864341) (lf 134153237331980) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 990889780730806292) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 5301985295) (lf 1080969471201902632) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311925) (lf 97862910705714) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930667) (lf 111057922768938) (lf 68727060930667) (lf 68727060930667)) (lf 3440961)) (node (node (lf 3959644179) (lf 9150449851752004452406) (lf 3959644179) (lf 3959644179)) (node (lf 48933166948361) (lf 990907373118521426) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104664461493) (lf 909834882774548548) (lf 139104664461493) (lf 139104664461493)) (lf 3260781)) (node (node (lf 319523) (lf 131955757547606) (lf 319523) (lf 319523)) (node (lf 48934106488855) (lf 134148203380748) (lf 48934106488855) (lf 48934106488855)) (lf 139105067245789) (lf 15033983072))) (node (node (node (lf 4630683653) (lf 8265006121918684200988) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 14965768212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 120952453562388) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 1812111379) (lf 1117005965339246632) (lf 1812111379) (lf 1812111379)) (node (lf 70922862567457) (lf 1004411580903374904) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040911023) (lf 1098976173398392882) (lf 16040911023) (lf 16040911023)) (lf 3342663)) (node (node (lf 18143888187405) (lf 131953878499386) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212802) (lf 801715503818178568) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577650871) (lf 1098993765584830546) (lf 16577650871) (lf 16577650871)) (lf 3277173)) (node (node (lf 126456052375686) (lf 9150666042126304673878) (lf 126456052375686) (lf 126456052375686)) (node (lf 12691900407449987498056) (lf 101159096745996) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2105583) (lf 837748699420753936))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 14966161428) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564549) (lf 120953527566356) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 10182836931262867980292) (lf 8265069182209072152622) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1728707) (lf 134155384815676) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 882806686598266936) (lf 8255332403) (lf 8255332403)) (lf 3424599)) (node (node (lf 221199) (lf 138551351017536) (lf 221199) (lf 221199)) (node (lf 13893181585) (lf 882780298319052808) (lf 13893181585) (lf 13893181585)) (lf 1153058410315284664) (lf 3473791)) (node (node (lf 1433745) (lf 891787499385962504) (lf 1433745) (lf 1433745)) (node (lf 121510733373595) (lf 1098987168514752524) (lf 121510733373595) (lf 121510733373595)) (lf 8658034801) (lf 109960827043856))) (node (node (node (lf 1138699) (lf 864790088797028392) (lf 1138699) (lf 1138699)) (node (lf 32439015923739) (lf 1098969576328912934) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584145449) (lf 97862440861738) (lf 7584145449) (lf 7584145449)) (lf 3375413)) (node (node (lf 14429642899) (lf 109963242962996) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 945864779774967878) (lf 118211393167559) (lf 118211393167559)) (node (lf 112434676557187077582389300) (lf 891820483057057852) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3408225)) (node (node (lf 1564815) (lf 8043744296414825070664) (lf 1564815) (lf 1564815)) (node (lf 12470512451469747699730) (lf 74774038937608) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846315707) (lf 12080144436)) (node (node (lf 100617462112403) (lf 105015306240012) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980353243) (lf 4026875924) (lf 16980353243) (lf 16980353243)) (lf 9482761497348356702400) (lf 864776894657396764)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 11363716797751741530132) (lf 122606686879764) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12987084341976450695200) (lf 882806686598234132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244301)) (node (node (lf 13892706439) (lf 963880277192015912) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 1004410480989077554) (lf 1564735) (lf 1564735)) (node (lf 1639378441600868458) (lf 134148203937834) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3547567)) (node (node (lf 12550643867) (lf 131953610063926) (lf 12550643867) (lf 12550643867)) (node (lf 110514274869385) (lf 120952655151192) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 990899676335767620) (lf 2023543) (lf 2023543)) (lf 3375473)) (node (node (lf 1876149) (lf 131956025983066) (lf 1876149) (lf 1876149)) (node (lf 103367511432038939215052822) (lf 101158828195852) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153060609606975708) (lf 1008923977362178134))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 108858027065364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 909834881834975252) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 5570224147) (lf 1117015860944044072) (lf 5570224147) (lf 5570224147)) (node (lf 11806492703664705601568) (lf 1098979471933562936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211053) (lf 9002893911361545863218) (lf 7584211053) (lf 7584211053)) (lf 3293515)) (node (node (lf 51131384569877) (lf 9298239979323086733370) (lf 51131384569877) (lf 51131384569877)) (node (lf 1695823) (lf 990866690986311688) (lf 1695823) (lf 1695823)) (lf 8121147481) (lf 3449251)) (node (node (lf 10994736881380318601250) (lf 9298276029010826690656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1549304248956297288) (lf 990893079265738764) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 2056431) (lf 1008885487810969616))) (node (node (node (lf 13356032135) (lf 9150566931048665137180) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 1004400584578973734) (lf 12416639157) (lf 12416639157)) (node (lf 1892455) (lf 801731997163995174) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 10182836931262867980292) (lf 9297978767246163886132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11953940559313576148996) (lf 945863686705791044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846332147) (lf 990893079265771576) (lf 16846332147) (lf 16846332147)) (lf 3227993)) (node (node (lf 1319067) (lf 9298167925027583557696) (lf 1319067) (lf 1319067)) (node (lf 15101141137) (lf 7231925392399170682888) (lf 15101141137) (lf 15101141137)) (lf 2056315) (lf 13087506460)) (node (node (lf 1974465) (lf 74773166751752) (lf 1974465) (lf 1974465)) (node (lf 9224371956933029609626) (lf 1098993765584617484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657969217) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 837769590141796392) (lf 5033517067) (lf 5033517067)) (node (lf 138001260109979) (lf 12818284586) (lf 138001260109979) (lf 138001260109979)) (node (lf 7583899689) (lf 882806686598234154) (lf 7583899689) (lf 7583899689)) (lf 3473719)) (node (node (lf 12416376969) (lf 117659824472116) (lf 12416376969) (lf 12416376969)) (node (lf 8486466157489772093634) (lf 990900776048754758) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13724936103172250566708) (lf 990899676335603772) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3514795)) (node (node (lf 4362346525) (lf 8855446071655795523656) (lf 4362346525) (lf 4362346525)) (node (lf 16309248211) (lf 9002893888271801679880) (lf 16309248211) (lf 16309248211)) (lf 9298289549712696230074) (lf 1116999922186387510)) (node (node (lf 1089971177462849682) (lf 107764957872140) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15101304989) (lf 115454224187412) (lf 15101304989) (lf 15101304989)) (lf 3219847) (lf 1116978477548240924))))) (node (node (node (node (node (lf 548869) (lf 6715425576528734748700) (lf 548869) (lf 548869)) (node (lf 31339638579221) (lf 115461539381260) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 828760191729549332) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 15944059559941) (lf 864793387331960872) (lf 15944059559941) (lf 15944059559941)) (node (lf 35738222026805) (lf 122608834625578) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925227) (lf 120952453562410) (lf 1925227) (lf 1925227)) (lf 3506491)) (node (node (lf 12349259912) (lf 138550545711156) (lf 12349259912) (lf 12349259912)) (node (lf 1646665) (lf 111057050468426) (lf 1646665) (lf 1646665)) (node (lf 16443662517) (lf 111056580591676) (lf 16443662517) (lf 16443662517)) (lf 3309923)) (node (node (lf 1319069) (lf 119860592590926) (lf 1319069) (lf 1319069)) (node (lf 16443400389) (lf 2818736140) (lf 16443400389) (lf 16443400389)) (lf 70926889558077) (lf 963880284506996808))) (node (node (node (lf 873778601320824964) (lf 102265050841116) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16443187381) (lf 122607492284436) (lf 16443187381) (lf 16443187381)) (node (lf 843877) (lf 101162317971476) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 18143082815497) (lf 14362001448) (lf 18143082815497) (lf 18143082815497)) (node (lf 1581247) (lf 105015306551346) (lf 1581247) (lf 1581247)) (node (lf 7584211023) (lf 9002839868166017318962) (lf 7584211023) (lf 7584211023)) (lf 3293509)) (node (node (lf 14698111115) (lf 8855301948771138011194) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 134148203995224) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130791) (lf 990900775847395398) (lf 16712130791) (lf 16712130791)) (lf 3539313)) (node (node (lf 56628540137479) (lf 138553498501216) (lf 56628540137479) (lf 56628540137479)) (node (lf 1108007568553951382) (lf 828760191729549324) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056863) (lf 1135043458626453624))) (node (node (node (lf 2617434119) (lf 8855337961075482624028) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 122609640030228) (lf 1515577) (lf 1515577)) (node (lf 1089999768121016514) (lf 1098987168514752532) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3408159)) (node (node (lf 14161207443) (lf 102266258800686) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 122608834625596) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 945853784188928050) (lf 1990771) (lf 1990771)) (lf 3490127)) (node (node (lf 120957017759898) (lf 9298059838636526469184) (lf 120957017759898) (lf 120957017759898)) (node (lf 13893198023) (lf 74770817384456) (lf 13893198023) (lf 13893198023)) (lf 8658034745) (lf 3391869)) (node (node (lf 61026049810471) (lf 122604673466376) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 7248248844) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2023615) (lf 8043591143241168617488))) (node (node (node (lf 9740205138888510980100) (lf 9298239962830412316700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622837) (lf 882796792805621798) (lf 16711622837) (lf 16711622837)) (node (lf 16040911047) (lf 1098969576328626214) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 5838921751) (lf 8855274923874838855732) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 990899676537126980) (lf 1630279) (lf 1630279)) (node (lf 16846315731) (lf 882806687940509752) (lf 16846315731) (lf 16846315731)) (lf 3391835)) (node (node (lf 1269911) (lf 117661166649416) (lf 1269911) (lf 1269911)) (node (lf 1080987069697294480) (lf 9002812823478508863496) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 8255266907) (lf 548904)) (node (node (lf 63225878454323) (lf 1098953083654496264) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605853) (lf 1098999263142838284) (lf 68725718605853) (lf 68725718605853)) (lf 17249050817) (lf 8043744265628499492880)))) (node (node (node (node (lf 548875) (lf 98966515908636) (lf 548875) (lf 548875)) (node (lf 64324987412501) (lf 120952655151116) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 909824986230177812) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 1140973575) (lf 900825483422728232) (lf 1140973575) (lf 1140973575)) (node (lf 68723570860085) (lf 134155384815658) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943819) (lf 1098986069003108394) (lf 16040943819) (lf 16040943819)) (lf 3326269)) (node (node (lf 1946378259) (lf 102266795671606) (lf 1946378259) (lf 1946378259)) (node (lf 48933166964745) (lf 115461539430482) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905641205941) (lf 120953527566396) (lf 136905641205941) (lf 136905641205941)) (lf 3309929)) (node (node (lf 1581217) (lf 138552290541646) (lf 1581217) (lf 1581217)) (node (lf 16376365252) (lf 111055640625164) (lf 16376365252) (lf 16376365252)) (lf 68726792364093) (lf 14631329882))) (node (node (node (lf 4630585349) (lf 9297996768450533867548) (lf 4630585349) (lf 4630585349)) (node (lf 65424633258023) (lf 4228349972) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 111055640952852) (lf 942187) (lf 942187)) (lf 3178773)) (node (node (lf 1187977) (lf 16643981352) (lf 1187977) (lf 1187977)) (node (lf 1581121) (lf 122607895019576) (lf 1581121) (lf 1581121)) (node (lf 16175194343) (lf 97862440943666) (lf 16175194343) (lf 16175194343)) (lf 3227975)) (node (node (lf 15944730714125) (lf 9298059835337991585850) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 134155384815724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880247) (lf 1098989367538155594) (lf 16577880247) (lf 16577880247)) (lf 3178869)) (node (node (lf 100067236438150) (lf 8265123247394833252438) (lf 100067236438150) (lf 100067236438150)) (node (lf 66526963769431) (lf 97862440861708) (lf 66526963769431) (lf 66526963769431)) (lf 115457138689183988937637950) (lf 8043483056850111528976))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558569) (lf 120952655151124) (lf 35737953558569) (lf 35737953558569)) (node (lf 827461) (lf 120952453791764) (lf 827461) (lf 827461)) (lf 3162407)) (node (node (lf 945853788618670227) (lf 123156980039726) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1614019) (lf 12818677820) (lf 1614019) (lf 1614019)) (node (lf 7986896979) (lf 1098976173398622258) (lf 7986896979) (lf 7986896979)) (lf 3227987)) (node (node (lf 14765260957) (lf 123158187999296) (lf 14765260957) (lf 14765260957)) (node (lf 8781650092016033906830) (lf 1098953083653881864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303956283577) (lf 3359103)) (node (node (lf 16040452263) (lf 105012487749640) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139091) (lf 107759387836428) (lf 138003542139091) (lf 138003542139091)) (lf 8658067569) (lf 105562780467216))) (node (node (node (lf 13490004101) (lf 11677319208) (lf 13490004101) (lf 13490004101)) (node (lf 33539064487979) (lf 122606687289382) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 97860561813546) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 1499287) (lf 8265006135112823734324) (lf 1499287) (lf 1499287)) (node (lf 98531217785703672605851654) (lf 1098986074036666436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528306159669) (lf 909828285704781880) (lf 66528306159669) (lf 66528306159669)) (lf 3277149)) (node (node (lf 1237135) (lf 136352864600136) (lf 1237135) (lf 1237135)) (node (lf 63228026183699) (lf 945830694041911304) (lf 63228026183699) (lf 63228026183699)) (lf 16980599003) (lf 138546787147816)) (node (node (lf 92487031301390908245950482) (lf 14965440524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438441861148) (lf 91263491948564) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17248952545) (lf 810733698323644444)))) (node (node (node (node (lf 1204357) (lf 6863008536317934354460) (lf 1204357) (lf 1204357)) (node (lf 64325524299797) (lf 134148203995148) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 97863783038996) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 11745222795) (lf 1116998268757737512) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311901) (lf 122607492366386) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930661) (lf 1098989367538040874) (lf 68727060930661) (lf 68727060930661)) (lf 3473729)) (node (node (lf 6107389979) (lf 9298023804341949300790) (lf 6107389979) (lf 6107389979)) (node (lf 4899512329) (lf 115455969452114) (lf 4899512329) (lf 4899512329)) (node (lf 16980549813) (lf 909834884116725828) (lf 16980549813) (lf 16980549813)) (lf 3309933)) (node (node (lf 352291) (lf 136353804124246) (lf 352291) (lf 352291)) (node (lf 47834326425623) (lf 91263491948556) (lf 47834326425623) (lf 47834326425623)) (lf 141304224719069) (lf 16643981347))) (node (node (node (lf 1122437) (lf 8855301932278463594524) (lf 1122437) (lf 1122437)) (node (lf 101717107957927) (lf 107764957872148) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 7248248852) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 3422724115) (lf 1008923970718318632) (lf 3422724115) (lf 3422724115)) (node (lf 11806208975238779568160) (lf 101161445818424) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040714415) (lf 7453367409167124955186) (lf 16040714415) (lf 16040714415)) (lf 3162443)) (node (node (lf 33537319477269) (lf 136351925076026) (lf 33537319477269) (lf 33537319477269)) (node (lf 981897982089117834) (lf 74770817318920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150697582724241866934) (lf 134148204101720) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3309941)) (node (node (lf 3825541159) (lf 9150593986731289870426) (lf 3825541159) (lf 3825541159)) (node (lf 1549291054346977352) (lf 882806686598234124) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 2105567) (lf 900799095143464976))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023605) (lf 134155384815636) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547845) (lf 1098999263142838292) (lf 16443547845) (lf 16443547845)) (lf 3244331)) (node (node (lf 1243008891726479364) (lf 6863008549512073887796) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1613893) (lf 891820484734795844) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 891813885987225656) (lf 7718199347) (lf 7718199347)) (lf 3490135)) (node (node (lf 188431) (lf 8265123235300205346880) (lf 188431) (lf 188431)) (node (lf 16175079631) (lf 74774038790152) (lf 16175079631) (lf 16175079631)) (lf 136905708437688) (lf 3506559)) (node (node (lf 1974447) (lf 1004411577682149384) (lf 1974447) (lf 1974447)) (node (lf 120410684874907) (lf 111057922768908) (lf 120410684874907) (lf 120410684874907)) (lf 8658034785) (lf 8043681215233716191248))) (node (node (node (lf 2885787659) (lf 900818886352863272) (lf 2885787659) (lf 2885787659)) (node (lf 67623924949035) (lf 1099000915765919782) (lf 67623924949035) (lf 67623924949035)) (node (lf 7584129065) (lf 97863783039018) (lf 7584129065) (lf 7584129065)) (lf 3424565)) (node (node (lf 12282159239) (lf 8265042163909842763828) (lf 12282159239) (lf 12282159239)) (node (lf 127007486189767) (lf 1004418178912763974) (lf 127007486189767) (lf 127007486189767)) (node (lf 13724936103172250681396) (lf 909834881834975292) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3440993)) (node (node (lf 8191210140627507527822) (lf 8855401035659521736776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470512453668770955282) (lf 1098953083654209544) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846250203) (lf 13087703092)) (node (node (lf 133602945179827) (lf 105015708942348) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832853149) (lf 107756703268884) (lf 14832853149) (lf 14832853149)) (lf 3162371) (lf 900805692213231644)))) (node (node (node (node (lf 1597575) (lf 9150404801462079504412) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764785684) (lf 12818137108) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12987084341976450662432) (lf 891813885987192852) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3260685)) (node (node (lf 13892968591) (lf 1008916274136809512) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 891817741525762098) (lf 532543) (lf 532543)) (node (lf 1639378441399517284) (lf 1098999263142838314) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821)) (node (node (lf 14698127515) (lf 136351656640566) (lf 14698127515) (lf 14698127515)) (node (lf 13490512009) (lf 7248478271) (lf 13490512009) (lf 13490512009)) (node (lf 8121147479) (lf 107759388000324) (lf 8121147479) (lf 8121147479)) (lf 3408241)) (node (node (lf 15302295684) (lf 136354072559706) (lf 15302295684) (lf 15302295684)) (node (lf 135804116164759) (lf 4026875916) (lf 135804116164759) (lf 135804116164759)) (lf 140754468946140) (lf 1117010368419266646))) (node (node (node (lf 1543577607) (lf 7600959364060951412764) (lf 1543577607) (lf 1543577607)) (node (lf 7010591510958326464662) (lf 122608834625556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 107758045659156) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 3422773267) (lf 1117024657037197352) (lf 3422773267) (lf 3422773267)) (node (lf 11806492703664705568800) (lf 107764957872188) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8657969261) (lf 7748524321546269409330) (lf 8657969261) (lf 8657969261)) (lf 3342667)) (node (node (lf 51131384569869) (lf 9298276008120105762874) (lf 51131384569869) (lf 51131384569869)) (node (lf 61028197556295) (lf 74774038544392) (lf 61028197556295) (lf 61028197556295)) (lf 8658034805) (lf 3539321)) (node (node (lf 10994736874783047434250) (lf 14965792788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 107756703416332) (lf 1794139) (lf 1794139)) (lf 2056415) (lf 1134986279256391696))) (node (node (node (lf 1122313) (lf 8855446047466539712540) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 860288695038050342) (lf 12953526455) (lf 12953526455)) (node (lf 843847) (lf 828753594928267302) (lf 843847) (lf 843847)) (lf 3359023)) (node (node (lf 1243022086335799300) (lf 7084387492795500675124) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 11953940559313576148996) (lf 945863680263340100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443662547) (lf 101162318004280) (lf 16443662547) (lf 16443662547)) (lf 3277145)) (node (node (lf 1319063) (lf 9150666030031676768320) (lf 1319063) (lf 1319063)) (node (lf 131956429406408) (lf 7305712368694143107080) (lf 131956429406408) (lf 131956429406408)) (lf 8389615731) (lf 1116999920441557020)) (node (node (lf 1974417) (lf 990866691188293640) (lf 1974417) (lf 1974417)) (node (lf 9224371956382669815962) (lf 120952453791756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657838145) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 864791188308672552) (lf 13624270987) (lf 13624270987)) (node (lf 104466155454618) (lf 14965768234) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120770601) (lf 101160975794218) (lf 8120770601) (lf 8120770601)) (lf 3506487)) (node (node (lf 12416458889) (lf 119858847760436) (lf 12416458889) (lf 12416458889)) (node (lf 7896134315035445444742) (lf 108858899685446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712114419) (lf 107759387836476) (lf 16712114419) (lf 16712114419)) (lf 3539297)) (node (node (lf 6509830173) (lf 9150593976835685220424) (lf 6509830173) (lf 6509830173)) (node (lf 14698569875) (lf 891787498916200456) (lf 14698569875) (lf 14698569875)) (lf 2072701) (lf 12885426211)) (node (node (lf 1089973376486105234) (lf 107758515421196) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 139103322218653) (lf 5905924116) (lf 139103322218653) (lf 139103322218653)) (lf 3227907) (lf 1134992876326158364))))))
set_option maxRecDepth 524288 in
private def p20578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c37746df8e361b7a376c7390dd91ae639c86b88d171ce4345461d8e72187236dc7430db5192e3a0864a8bef1d042fb46cb8e821b2a2d7c7550b5d1ca63ac85ae8e131d5c2d747078ea616ba382c74f0b5d136639684d88e071ca426c47018e561362219c7050865193638184328c971c0421946498e1210ca322c7070865056e325815a8c7719240ad462d8c9a056a305c64502b503a631d80e8818718b406140118c160042303c6070021180e30180108bff17fc00845fb8bf600422fbc5f7002118fe0bf8407083a1bd43a4863f022205043a385630b221bcc3a88683041e09e6150827884f70a8413d43c988120f221cdc40b07350e76205839c868b10341a2432985960ca2196c2cb06590c9e165832686ef0b341bb4419880e106220dc185083512be15484ae893b104424e42c5854e0b126efc40f1bbd370e2098dc29bb30aa46ec4e1184ca18326ccc46f1b3136ee0c18da49b0f177c6c34d9d891a36ea6c2c4eb1b3935961638d649aff0a846c24d3d859235fa1bec41106f90fe61fc8d3c83a30ab40e8434f882a0d3a1ecc41107b10cde1698336866b0b4c19a42438556090a122c2ab04890a06154828084ff0aa413f438185aa0e02181c2d106050eae20983aa8753104c1d443a788260e9a11fc2ab047d09061558240860b0b44182430185a20c0217ec2d105f90bfe16882fe86730b4c19c433b85a60cea1d1c41307450e9620983a4884b103c21243df88220f7a1edc41107b50f7620883dc81370b4404d4df184c637c26b0c4131ac1383e44183229c1b03bc08141cf88de073a323c64702b5382e01a82de9c130374703cdaf05bd381605c8dec8daf1bf436b467b8e7a19ea701c65303dd047608e81449c0300d46ffc4f91bfb0b7c6fdc6a70e6d37e605b8dec9bef18dc39b4df580a20174191409b80ba11bc18240978136025c01342df858e0b7a6f9c441003e06ca6f8c2ab0a5603bc120441b880e177c20d4de587f610925a6c0f11bc912be2b88280883f101c20f44ad895e12b42234b3d855603bc11f473b8dee1cf439d4b319be22cf409e813f16612cf65a68139167937c65a38b3702762dca6f7c5b30b7616626f6c2c7006a036c6d782de9bd70b54167838c9bd3046c0a24de78bc6166a6f2c4130a620be41d44de3832204126f0c323068e0c12141c2a90505377e0c884248cbb1a4432e4ddd80a206d26edc46d08d2172a0f7c19903dd37662b882829baf254c42b8289126d35d624581971ae9360e2f18d82858b179c1624dd588be010c242806b0e1e185637886148c1b0a9c0c782c488c702440e5422f88c61344117843303521834384428585520a126e9c2a90ae20a126e8c4b50966111a6e7c19700ee07026e6c323069a0c126e5c3170622344a6e4cd550c31371e2dd85b10ab137162e785909b8703c41d34dc180660b826dfc15d02ce040a6dec2a909ba13841404dbb832e01f40e04db99b6236de26f838a85c3114c17045f988a6122c163819700ee00cc2fc46a78de21a9a084c15d02ce04226dac45b1b6700ec0cf4db188b2146a31bc6f10c6d36be35486398d2218e2441c46f110536b615385f303260b126d5c5e70b3d36a625482a50122072238fc7470e921c7a6d3c5d30575369620385db0839368e0cb84cd04de07b46a381bc9af311446bc4da1821618ba6cfc2d1082a104c182466b80fa06fa085c7410cd5041e083815f02153676066838084670a8c1194d9b8c221a826c3c29f1b0d0b7601782dc839f01740e781b29b3308dc4414d978d26197e3a8865e9b2b1d2431f4d5d9aba1b022b5c56d0ad6111a6c9c2a7058936460aa80a89b1f12a40d181ca86fb15cc1be83da9b1b101c0c28d87083a362e34c86fb8dfa1bea6c4c2a3049e361e0c282be82af0a8c0d184a90396055c11a4d858ad2045c13c4d83895a172a0a7c4eb019a07f20a6c14d02ba053a6bac4331aea127a6c0c20f016e03726bfc46500960bc2308c7430c21156e2b885ca8aaf156c2d985569afb162424f4d7b8d561a7a16cc2c705b135e62c5849e9aef10cc6bac7110e821c026b9c489093535c616382e09adf122c24d4d6d830e04126b5c2dd093e35a635187138e721c4a32ac58b09f51816302873509f517e60e086550bf21a7c1704d67815e01ca35bc6b70e821a7a6b2c455006a0b826b1c0b901b9358629a80fb074d18d638d863489431adc3a08618893b15bc1ed4429894210a424e4d5f8912127a6abcc39044e306a6a7c3a10a6d194e33587410e5d193e6ab864e8b47105425b834e8b4316842d885a2800f001c0018d4e820303bc12e81008c1b183432946b38de21aca35ec6bd0ca935763a8871c9ab71d0435b46ab8bf21aaa6acc6ab1aaf1d043854d558e8219526a9c58f093d354607881768da31814368470d88be0bba2fec5fd0e1919be302866e85cb0b3c17246ad8bfa1ab26a7c4890655353624f8d4b8d6e1af63a087108c13182435e4d498e82193a300c7130c021ccc27d4d478cda195e39c86569a8b118424240ad815a350e37c86278e46189a6a0c0f501f2009a07bc0f701e6009a69fc0ed01d6009a69ec56f023e0f6a48ac0910155220e02e81b4857b0a7c15e487f90fe095c1248255110521fe43f89150496225a43fc24d04b221fa69dc15f02ce052a5bfc30b062e0c4c5bf42db858e0b6a69cc1850575) (ReplayFast.packedGroup 6 0x37dc06d4a1b81b637dc27c49f1943627c453285c1055216e40b1816b14e2298c0a28a5902723bbc7768a5f044e0884539859b14b6162c137882e9ddf298c5388a650b820aa42dc82a7104609bc52d822514e6166c2c5883a9ddb298c53285c1055216e4777824f0fe609bc1458a5b1dda1ffa777ca6314ca170415485b90556205c137828b14b62084776c2250b353bae27081fa91d30a244744ee980ee022a773c26f1dcb122c6e74ee3862a0b7a40ac1450272202e40588090516205276fc54112093b6e188845f00860bc276cc4d701820dd2532cedb1da2296c6da8a651db229cc50d8edf006a3b8c26681ef0ce218dc06d4ee39da2083c52d4edd9dba09aa770c4cd09f13b7e15482ab016202dc0fc8a5a9db33b6c76e8ed905560a9c482826b14be094412988749dbb16e42e385509db705c40b18459033e00dc0814ed99da2296c7698a1b041e29cc76bc0371dab11640cf4ed185520aac7684ed382e2058c0814ed183f607e421c8ecf802e067a766c26702093b2e15582ad1d9301440d74ec789521302391c2950e453b1615085630e093b0e76188eb05162382761c28f052a24826cac5dd03023652274c69b0e51139627484e49d8314840f2824d04613afe0c880f1084a16cc1d44e69812a39a272dc0f1020505560aa80aa9b4f0f8c2b085d102fe396c14c8da69d7b04a42bd83da9d77178428485549c4b389415f4eb98222158c13c4eb78a66091275ac5df1d6539fe0c18e7e9d67060c20f4eb18a4a039c11a4eaf894e1302756c52104690f7e1c283de9d5715042a48cf29d5311e445d4ea7827a04fc5c84ea581f60eaa2a5c51f0a95046608c8144818f032c06381769d470dfc2014e5786f20e8a361c0e70d85388e0c28e228c8312a4048863d0c82190e32f86271cad050e0bd86290c86050a750cd43015118ee31d80a89d3f0de41d34e9d808206a274dc17f1cb53a664d283e910ad1b1636286f89d2f06840f182448d03039c3404e9581f60ea2749c0f10751369e6d385908d03102c150852503ca08cc34087288d871494119439d873a1b0a70ac12302ed191e70a80aa8c7f191c0a0460987d218fa1a1c3450686117c304832c9d2318dc32d4e8f86f23582746c11504f13a2e0448e898c461aa2087c6070cb50346068810e9d0f17f43504575855215d2742c46b06050fce1b5838c8297047c1f9814a8dcf1b9c37a4e83830e0512740ce251b0d39fe04980a89cfb046408d80268c77189c31d4e7b8be6109273cc1871b7e051273bc2e700be0c8a73ac2e7068939ce2d985bb0b3d39c624f8e6f8c461c62736c187023939ae29685ca9cd312ac1a145758aea0a0c272c4e50b95399e25581c89ccb1a6437d841e8c1318243224e638066022a2bcc579050939861bc83db0b760e9a72fc0ef020938e614b8e389cbb02440544e5b87d2174420e4e598df2189c379865f012212a472bc463037202aa72ac2971c7d35462098d50873b1b541ce461b811612142fe861a9ca706146c447258e4a1302728c3791b85393e6a1841e9c9b197c3124e4b86fe1272724c095068938fe0be8e3e9c8f15ec1ef410f821e0502722c37907bd390e07782409b2b0af471280a88c8f36543234e418a06166271fc3e91b1138f60b0816f020538ee07782429b2301440d941439b22050a71cc5d3057938de03280aa9c6b11bc1814e3382260f9c2b083ca9c63061c0a34e2f8b860ea2716c17f083938ae0be8e298bba0af2713c0ab1c4b18a434c4e238bbe0af2710c037033d36262ef8d889c3f041c077826a9c3b0ba41a247278d361c9a70dc5f70d3d1c96392841e9c33062c2124d7d9afa01ca70bc41d0e4b1bec3924e158d821892709c4ab0395379636886a49bc315841e44dd581ba00340454da78e361bd26d1cdbb1b1b350c0554d839b060aea6c4c2bd1b071a6437d841c9b031a9c3224d7d809a013c0bb4d6b8c0e1912056c0ad1b7534e60ad87088eb311546ff4757830e040a3aac2f507511d4e04980aa8ea3033427581fe8e9f0b4c6f04749858e35aa117c195045d1d1e1888dd48e8708346d14741805a036a39ec4511af91ce614f8d8c8e6b103c6f2472d8ada360a231c2a508c51c8e14f8da685c30b1c17042dd858e0b72335c48d0cd51c36164870c8dfb177c6c446f1806a36020f5c19903d50afe14f82be83930a940e441bd832e06f20e0c197038106fe0cb81be8dd3060448a441d880e1072175c2c905d50bc616482f0846b0a8c11a41a9832a06a20e5c2a503950cae165832a84630a8c11841f1833207c20f6c19903d91a7614f8d3885770a7c15d42b9853e0ae215bc29f056d0dd6166837485db0b2417642ef85920bba179c2c905e50dc6166837086e70b341b943c788120f1a1e5c40907950d0e20683428c5b1a74316469b8d3a1a6a340c69d0d0119a634e86688c571a74315415b8dfa056a061c6fd0185190e37e86428d8f1bf436346918dfa1ba2314c6fd0c51004634880108d1f1a4434746238d22188a30bc6910c2d19ce34886728c0f1bc430346e18de21b82310c6f10c411c8639187208d8b1c8c36246658e461992381c73d0e0519de39e86768dab1cf436a471b8e921d1a373c7490dcd1a163a486848e0b1d44382460b8ea2182a372c7510dc91b063a886c08d071d4434146798ea219e2074c71b01d11cae38d87348ddf)) (q (ReplayFast.packedGroup 6 0x116c6aa8027088e01d424381bf150d299626580b9089e00d450d49c99b3e29ac02881730b8a078c4e48241036927266cf8a6b1bba271c50e8a77041e287453b844d139128761138ed6939329ac2668a1d02161cbc5328a6e884f1174230845f1c0227246cf8427138d29b66cf8a6c884f118422f8e011392109c101845d1c423b5c21c8a77042a083c5288db314b9380602f8f4c9b6729ac11bc23703fa00747914a5d8826105452e442788be11842138a6e94ab089c6da4a1d845608dc55080b703dd109e22f8461143a29dc52a8f71084e271a52ac45f08c2287453b8a551ea211740b981650206097418e8ddd14d529b653580511e45109e2a08427085a0c4c7004a1d88be11842138413082229b4530838709be28747b8838106262bde0588dec94db2bdc53684571b653b7e308863095ef089c7a84a6d884e3dc41898e0514392976550809b14b92986209841514da026c57b49d788b2089471049c9882610544eb809b13912956276845f08c216dc2e285511dbe29ba528c413082a2ad404d8a60948f1aac7994a43882610547a24a3f8c2e1ad2510c30d06162b92056c183015927be0cb844b1df1271e02289ee867f030426b8648808b293452a80450b7e16dc2e289c714ae15442a0833f14a216642c489ac867f295c2a08a210916065c50e844b05a60cfc1c18a47059a132c325872f1e5636d219fc413082228ec1c682c71b82361434f833f144d271e52a8a3f1442122c03b844b071228ec01989c7148528fe52a804514420b4c2098411147e291c6c28a27070e28ec2fc826f146928fe528816502da051c22c836b071600ec207841308220b9418d8a3f072626444c983e5109d290e3a4857f1485271e4e3830b147d3da635486231df93a2606081f09487103c2088403025a26fe7b48d708fb73db435043c5862e0b721e1c1850bbe0afc6c5841a87833a2416f40458782290c0228f74867f066432584d7099a291c1c28a56808b29347b78a3b0066113c18582df0d3e1aac1738a1d137e103c2098405082210547bd85410a7a151452b8385148e0e4c4c882f1130a264c4b383c507860114024833f06461c24038815b03061f6a7bdca3b0066113c16f86a10bfa28742078415090212ec1af8365015e0c8a7b7c5b70b8a0e2452b8a4d0aa215041c18f6f0726291a7baca3f1eea3d6451d436f8bee0dbc3254f75948600cc2278d711eea15fc52a86a30e26357e2278d5e9eeb0f04208840f02ca05b40a28402938f104c20a8307062e0bfc02989c6878305940b683c114a2051c7ba4a1d88261054230845f143a026c51f4f7594ae16dc20785c5149a15442a08f751ef3215c1f289a49eef21241f2897e9eeb10444cf4f738126060c727ce4f01553dc6209841508c2117c534809b15b129be209841514de026c57d4a778826105453b809b16093dbe209899687832944521807907820e1c51d844f006635c43548623011604fc51a43c194a205940b681470822291c1e08a35027e21427b6c5fd09013dae09f808a9ed31aa4311808a9ecf3ba474482e09ecb012c23282ee8bff17fc35c8f289b3f014c6cf431d8826105418e46058c0a1a927b1c901101e0f9447f431d80a60c7417f4f618d4a0b6a7afca7102053d7622183809e3b3c743544f5b89c207fa7acc03b08b63d5e18d82e49eab104c2088f468b3b145c2ce4f5381b637de6fb84fa9ea305cc0b281049ccf02547334f4f9b5e035a36dc6db0d413d360b9816502053d2e02f81029e93177415c48b787620ecc45b4f4785aa36127a2c05305fd38662f283ff1c313d0e2bd812905093c462298f109e830a1c1078d7e9c6b017471a4f3f8bd215622adc5e30ab53cf605b84cd041e036c6d0cda103e13a1e74384829e770c4c2278549036e121279cc44d14c93cde39b84fa9e6b07c46a38ee489a7134c26b82788c3f18d430f4f3380160bc2798cef306e1358e10b81391ac53cbe2a084809e5b01e40444f2b840613e2794c07909120caa793c45f0622010c1774f25842e195409c87370c6e358a791c23703693a762308e9c9e43117c18884848e1b1c3477983729e3f08dc0fe4f1d8c72036a78dc30905bd145628a859a9d4b14d47524f19886e10d41a383011e2f006c19c4d4d80f212246a6832a9dd7049413f4ed1816e036a1bbc0c109ae0dda39fc00d03e119ce34d873e8c9307c4339864894b3176415f490f903a244c144890e940f0a5c1488922821f043c33549eb9da23c5c5088eeb14c627f44f58203140e02e401a89f914b2195278bca151e2b0aa415584e1044a07ea789c2211da13bae775845513f93bae22781e31dd608945774f119ae235a424d46558996195239ec48b0e793bfe1888efe9e1f11740d84f0d80f20caa001c26f00053c2e22f84829e133b9c32d86211dd13c1e1378a809b37137c2234069805e0b7c6cd80689e0b1acc3224f038886146a780c2ab054e3b7277fc04300d53bae15482ab15de3bac54c4efd80ee022277dc61500d53be6245864a9def12341954ecb887a0ce24f8c9f11d963b4a77aceef0e8337dc3a04eef889a083c7774ef38da21ac2778c6ad0bf53bbe2668a6485d7117c1754eed80a60c0a539c07d091a0cb2538c03906420b92532c54109f1298e15482ab14bf0334275820094b700e41724003800600140e08d4703e11ca6334872894b3) (q (ReplayFast.packedGroup 6 0x147c29082e70fce3a543e44e658bb206146c383b31cc9037e363866681b3037c00280d89fb70a2c3f94fd985a23f627dbc7f511320a444434f898516219a49dc93b1f6d3c6e2298f1a8cab114432a4f2580623c924aec5d712b9256e2ea895a8e6b064439a4e4989563922771c02f1dc507de29781f69c5314d47c44b7f88de2dfa1b7c2cd06dd19260cc86488f3f3e843cf48b79c523f6c45b89529fb7093c12d891e916f094c489489d916e22727ecc467088d3de66b482d89ed33da416f499f9ef2267a7ebcfd70ff124d64a88935051221527ebc88b0512224279ec26f1e793f5617a8e949fa701442344fd182ce0f6a7e7c6ed0d4537f622a80351bfa13f270bc289126513062ed8e1709813f3609c8f089f8b223c39c889e9c5322bc4488251110137364488739115525866e689608e4f1c9c7144b3b86162cea393c7271f893bde03e8ef688d311a40d948b9899613345b048a184b6250244ec8a1113e0ebc44e48b7916e22e2754cea911793f2e23f847d13513f2601a87589ce3122c03b8e7101113f1e2ee82be846314841184fc58bba13027e1ce651b0d1c962ed87249c4706142ef841f1b16388a7e0c50b0aa93e8616882cf064524ee49d828b052e20a249dc93b0512218a066c0cd07193dc67b8828b052e20b27b8c869051224fa543c2851ee20a021bdc37b1f411cee2eb83af0e762a1a1a4c16702de020c69f4233891e0d2419a41538466054c13c4fbf87ea1662718c11f1c6106a602581a89f7b057c212483b851a0a3c41d495d8bb2257246ac09301222352339c6650cf9152e27985cd0302095c39185158ce6152a282c5bd0a0a145425642f380960bca6b5c077091635aa7ddc03309161d22744c4cd1d1139062de85b51c8125762e6895c99db33b41858ce69f730a344904fb7906a2494148895c9f6b0f944a64fb19f6221647d9c28b104d3ec620d828912713ebe1458824924f119c18248f189c207f2409c81311e2249c146883692b7175c2ec895a9f5b00ac0168b909b9b0c4c18c8b6a994f0a644b1496199f60c5c5b844b9886a12e242dc20b194d20be4b088370522249a3c5cce11836083c65145058a0a379a3c4c28705260a5441744eb89c213aa3c3c78b0f12216c1d787868f171e2c3d1485b87661e223cfcdcd08ce0c8a3cec3ad10b51e2e3cf83ad0f151e263ce83b10f1112e621b84b89b3f144c6cf49b585260a5443448e785260a1c4164813936a204c14488e6936b0a4c143882a9303123c19c48b9917a0eb445c497792ee26d41d6898092ef0ecc1d7897689d713ac1c64fab87c623fa7d4c1a31d613e9e363869883ef09740fb4fa5887e110c25c433f83320cfa7d1cec50ac60a443a285909f43111c16a82d1074513ae16a84eb088d07de0fb8e429f3f0c1402d82448c0715a408b83c8873b024c1ce437b86f6370a074c0e90c051eae0bf87aa9f3b02541cec0e705d214941ce4f9b88b611646914f998c521a1a7cbc5d7083d3e56010801d01413e4e2da85c30aa13e462798d00917f175c45f4f8f82ba0f6a1cec39d0689106e1f482970835311661f830b188917ee30885fa9b07177c6c14f8d8bb6107a6e5c67b04692dee6e58b7a9f1735546e745818b021c12179c46505e53e2607d82429f0f355479545158b7a16d428a46098ba218227c2c05903693e0e3a88244932b26a41d7899496ff01740d9464f8c9e120a5bdcb7f16f5194632886b31a793e060c28f808d3b19ec758441b8836362c34e4f818bbe399434e4f7f8a8634da7bec0c707011cee39d841e9ef7014c1804f75899a02dc0f84f71819207f2743ce8705bd3dbe05b8a76867f0b3419f474988a61d2270ac1811c293db603b8f6a9e3700cc78d4655842e1952792c4511e493d7e12e8e5e8c130a3c3044e0183063802537c44f14dd272610789c88ab70aa42ad4f3b88c23cea6b1c0311ac53cce0198d709cbb060472e4d89830636226c7c2a51b1d3a760dc8e9c9d730a4475c4e3982fa38e20a5c18b029537061638dc08cd7065c335469d8bbe1a72708c5e71c210fe620883f8878b113c1e24f2b80ee122c0df4ee388aa3b8a77cc3cd06753a5629a8e948467148411946c5883a1b141a24e7b80b60bfa02bc05702ed385615b8d9708c5380e168846f0ad52a1e1d78a8690230a1c14488109c0302447508dba8e73177c39c4dff8126129c1a24193832639ea6d9c08107aa0cea6cfc5b50b7a16626c2c5e10aa12c062088e14958f14442ab4a878bae152a53bc4cd03dd29be1858e0a94db05cc0b28f5e86eb1b2c1ba4a6b87263b62534c22303f9299612f810494c3137c1c0455382e605942a9810294bb36bc06e4a5188b2089c0cf4a43870a15424e4c0b7099a380c77741f59e9a07d42a9c17302ca2874082431d863e290a0fac1f50882104c20a8a77089a154c04d831d148629bc53483070a8229dc4e484130822271c1c680351b0a37fc1078a5c9393104c20884cb099a29846c28a5c8aa729dc0fa84351c42154c52889c703ea10d4710822114ba02dc2668203158e29bc777872f021607c41378a868aa7080c53b844d048e150c1148f5514c20b3426584f90e5e109c54389ef160107d62db85c51b3e29ac02889c914ba3d545368a6114a2271c01b8ddd1b22070c4eb8a770aa608542a184cb120a07d40fb8a65089a13e456c872f059e) (ReplayFast.packedGroup 6 0x3e22592c4371e0524ae14c892a964310bc0f84b1b879a100a587c403079a0e32577c94f075e252a574c4cd03e104c622784611d0d02d609880b501b91cfe137873f03812b3601a8e08957f162c7dd4ab18bc2166c2dd8d84954f14a41d346e782261b9a54cc17f07ca107246cc25311b12a260c18f969503381c06c4a7780860b3435585f706da3b6a531cf311db5292600d801500e528de015844b0e8d0d861a38e7a86bf0d840ef835e94173fdc358482380fe0d2c19b43d387a605e240bcf19068e0b9400980151d960c0240ac63701b11c36021830f07261c32402c52b1f05164e14c84f30b251af624f86bd1b391d362f6874c8dcf05fc1f28da50dce0f22400cdb70a35069656688010b8216e42cf81a5038e0e244024801900a06940e3838914922004154816302d60a9c58d8149027a202e40587891076208a402cb250b8216e42cd8a49042e292440082a902c605ac1538815141520064008aa702e2058c110810490032b340b1816b1492201458d8149027a2a2415482ad04de2002402ca49159a058c0b58a0b028a04e451b8b25159a27c42e085b905560ab4590859b0b161ffc41081a31009200640b880094bf01e47b54a37834a0e240e341a5964206945928a371e2a2a9a51bca0b15122b3413785f8834b069454441a78216065426680b70c9617dc0d38a76834b292452f8dc1146e06945534a5f94920b5c4f58aa71aca28de10780b7143700d478e41a58916114c16b82c713e2065453189eb14922c3c01980771b8202e4265869f0bee355432581a51e5527f62098e6a93831394100490d871e3be41c648c5899602e450d41cd839a06ca461c0931b29191e04986471bfd0f2e20e86e7079501a6227831700d1054e147815290db068c04884a908c63934055466f8f06009a159c5d30bb226b20f7c0c103dd0ac62e18fd304850a762a08758840b39f40a241ed8076116c17241c791862a6443689c113e20aa414e82ab054e28dc558822d13fa231455f8ae9150224341028ee705620acc0e381c50cb219bc0f581ed017e02ec26a84d11a7128de4618a99146e02dc52f8203044e2bbc2668f06902f27c415482ab0fe6068c40b4f0791862a644628ae915023cd44fe4a5f946e230c54c82a902c605ac4628abf028a27f41058139101121b64368a5f1e262a6252fcabf146e0aa40b1816b055a231480a89fc90db21b44618a99118b3c1c55f48c393d62ba452f8abe90db2ac415482ab055a0a9c46188c5049e21b256ec0310272022a52fc2a90556297c78a8add15de3c9451b5015828a04e44004f9d89563e72809c48b093d3a2e5368553071d362e0cb80770bed29b622d8a6c8cf33a2c16e424d87263b6a0a9c24d03ca158c27981530cea086a0a9c6790d06054a286ce691b163f1a27fc50d09fe111a26fc4df1b85048e09381229f9f03c43ab457b9f9e0fb2141c573088e0cbc1ee4129825215ec141474d84d2183215ec74d0d360af23aac5290ea9404613481e08247048c013500f84ce041a806c2670aa9391e0948e468ae715cc2bb8446a0170de44cd4de588aa3792804cff502761aec37783ec9ffb3ff41b846eb86f2261a35bc0331fea1adc16f4327864e1bac1f54ec18bd23b02803c6ab05d62be2370c6e10769401616f86db07693fd620684091fe9379616f8de506e3132c204840b06e10fae204840707d5400e204840b0996400c17043eb8b120faa801cde506e1400636883729fff102c20383b706e63ff636586d89ff73bcc1b94ff98dbe1ac2193c40d0812122419342eb881a102c1754ff78dbe0eda7fac07906513fce09d83ec86e7102420580b906e53fc619486eb9ab61baa7f7c15f07493fb62948dc29fd7010c176407b9aaa01ec0e081150bed07be26b81ee9fd317ac6ef40df812a037a7f3ce21086a36426c1c1851b053f9601b805100e53f8e02e8fe297a72f341858bd29fc711bc18044e38a620ea226ec4e709c6172a1d5c52d0b96139c1d544db89ba136c2e545158302176428a82be9c6f060471b4e13812a384a7f0c4ab0346118a7e1c5df030a3f0a712c1811c493f7e077819104c604127eec25d1c513e0e1318e3a9d8314a42a844a19e5a12847944e259c4a02aa734c5db1d653996198834e94c317842cc47ed81e204123f5c31f0cf91a0629483a88493092434047e988d6172a3e3cec30f8d1f9e6df81468fa317ac21247cd871e29841c547c983020af23e3c947050e24ba06fc4ab1cd2037c0e54729881a0a94255872903951f0671280a88e4f129c39347079cf6040a33ec05300e505e6248833482b315bc0ac87ed02f21424332c5b10b7615520bcc56f02f21f440ac82690fd905662b781790fa207742b781790fa205643f540fb81f63a546b08b7f1f0505662ea856f0f8212a42b887cd0542157470887c7058a097c3dd87c903461484760867d0cf6199438381591b1d0b160c782c48fcb145c2d047d78a1616820bcc179055e07820bcc56f0f8205e43f687af8b760ffe2848d8482f315bc2b887cd054215742ec87d702f20f8439c87e906ae0ffc3f287af1fba0a2415c47d78ade096c3dd41798bb215bc2b887cd054215740bc87d706b60d4c3f487e5080e361c25587e682f317642b785710f9a0a842d8855d1cca1fa41ab87e51fba0afc0bc84249fbb12ac20687e78d321a4c36387051c92)))) (q (q (ReplayFast.packedGroup 6 0x10544c484050956366c0ee894f050e060412b85d909d20aea124c40f0822266c2b484151312104c4c981730b8a077c0ea81db1346233c4a788ab094e025414385dd04aa09247a4891b0d26197c34181cb1d2e35fa3d2c40f082a028c6d187a5119d368e20784151312167448084ab1b3607744a788ab050e095470a81a10346201448d4d9b8146103c20a83649b1b076c0ee83649ac7075c467459d87c205940b6859d1a8305246a0459d8b7e16dc2ce4d479f6a20ca6a0c40f082234fe42889a713360f9c42948519a7e21641f188509a7f0f941f489a09a5334a44834d338082010c0fa4ae18996133454ecae11eaa2a72697c243048a09740ff450f9f5e20c2280c50f0a02111a696c4cd08a2162c24584fb0e5e3554085873e85ab3b6c0dd82d481eb11542c4860505c1002e00580f5074934a67d589008b071a5c39085cf1caa160c7634d2580be041a38ec0910a5918ae0c180910bb612a436486c10cd218ac379871d1b52072c05580a91cd23b1c020802b0916112c18c81b9093e3bec38b461b86f20e922c1c4970952060c04885db080e0a9434c86930df618a432f8e69083a02ac0548da90396160c0158319037201dc23087050a7a186a474c4bb11d134660c881029a2b30fc081405780b6015a677c5db1c59330e70f8756813b027401347e987ee38c21e5c11302fe0f2a296c1831b45002e1d18e950a5a07f2000c0010016036a177cf0505dd19461f8842502be3a7a0d4c651035113fe016806a88cf119c3f44019803213fa141c019050515ce00c857282470064091420580320812634c0191cf90d2600c83488a0b00642824c4980323742256c019095915ae00c856a81ef006407b4c3f803234fa618c0191a81009e00c8026888f006422344e789ce0f3c1c04bdb89563852324c0b7099a19225e1c5291e7d01260b5804889d710e42754b9183020afa3c7c5d30f1d1e261578788970315bc7df450d830a143258fc0931c6d205e18d8816812f006404b44eb887e13aa41dc2871075290e0c086250c4e197c34b84630b4a0afa479c47b0e9a2412474c1c303c122e607782448fa700cc77447a788f624123d2c1d706c91e8e07886808f3714242ab4799812638923cac1811f8d1c9e0c087268f1f0a2c3e4478d8b66377a3c3c4b303a11e162ec8e248f0717ac5218fe88efb03c40c7826902090dd61ba8eb48ee300d43b84777806a02e43b8cf4f05bd00e601c80728ed7177c7124769852a21623afc4030f991d761f487388eb722e45b384d717011d2e14888f28bf705fc0be817b0fa51116185831116d5110622a82de88770a1410043c98dd2393423143759a861ba21b7c5711bcd0cae2fd806a85ab356479042258306363200fc3750e5d006600c801e8047092c7d440199cfe00646cd8023075e1e32011cd9b0032105c72f832b0f0e1dac6f58225044e041c038875b00460b543af82d3830e05140f7c1670209008e0c1805f00460b4c0ee81ef0f4a21b43be42d580320cac72f8deb0a2e1e9c1f082d486570f2472f42d5852e394a168c3bd059f1b6c16d40198f2a0b541f883fb07c20dbc22082cf06561e6c3c780330226006401185d31cbe0f2416887990c6a0ec47b04019832210ec00c85f31b2609940cf444186de06443cd8299052e1ddc01185f304ca364a0c4c18902890f262888dea86df0ff43ae434184ca36b2168c561088a10ec6f582d109da146c2c882030e96036c34880b907910b566cd878c85a30b4416a8c2d072630c2167c2cf05a20b5467c839319e90cae16882d517820e4c5e142d38f06008c3a6877083df097c15787831be62cf2099c5610ba61642024c16d0b95007e16a82cf003e34641698d15087600640cf82030092089467d8cb909ae04cc6454049859e007c690801f059e33ec16a8d191722347c7928c3e803f0b4c0248d0705a601243c2832b1a5e287467782d51a5a2e44019801f0876110400c819f040608946248cc3017204e406e862f021607bc115822d036a31a2195c2d105a601246928b9100661154195830b05bd0cae02482d505a634b45c886a90c72358c6244133818209bc0f88d471b390126227804911d212245c8807900661e1402f843b00320b7c3a4869f0d521a8c6ad86230e260cac044808b1ae6067c0bd80930156189c37c86971cd238e401182650e9a36b43b4847b0f4501265c8807900660b446948e8705be2f6c34f86a90682188c044808b02f6356c5918b1f05aa34cc1688d29172201e43c2805f08be02ac6858c9b0c4a04cc0cb848d14e6182c024836e97b72e4401982df0d3e356c77b8c9a979b356c34f8f32972310ec00c819f059e0b4416a8bcd17a62f6c22782031c0a2e425e6c2cf17993a861858d029d0f0b441858d2891d30c1c3c280af0f0a007c00c80728f1323a43c44e7f859e0b541c54e6b889e0b62733cf1d05b51e1616782d116f63e843c24e5f887600640cf466f8bc23f020d4c465035100962dd859a8047009400f8023003219ba704c0911c0f060c0544db783063a8420e423d847a06d2260c18309811e8e74d87a28f07074c3c14d9b85a20b5439ac0f1074917962f287349b2b39fc7268e668b47027c2d14d8584c6397a474c29710151e26405878911d122263fb860911112a9e16882f91b362a9a49ec52b1d7520be4178d8510560a5c49e4d858512) (ReplayFast.packedGroup 6 0x20444144deb9f6e0a5c144888c92571ffc7ed87f491bf0a5414988628e971d2c46f483b907624aa497c289125d376e23f89409bab25c44968609107924de42b89ad0c1224da6e8c92310660a444aa47cd8716031c3e644e789ce0e3a6d8c80d11d60a5c47c4d9f879e0e326bec5291d7527f64fe816c9a8b178c2cf4d4181020cda699c25504b6241268dc50907fe16ec6f34ce18ade05b2634c5bd0b3d0ae62ec82b898cb114c7bc849a98b714d41e244ad9b3e12b20b9c9f102e512b672084ac9877016c0814bcb96d606e46304b4b9146227c1f487f681ef059c04180f68e5302543944b498346384a550c1f315412cee1f2896a9627226c58988cc965f259c597896e87570eac27184468ca7194c7704a818a622a02597c3af12d521fe154808880af21fc02b4a618a1229823fec7fd0fe209443fa405b80b603c4182464f837211843278e9c9653031c1c64b198372316a589c1a312312c1661f8104914325bc450889a95f724041e188ec95ef223c7e1889e95e722ac711889095db344467f8c3713d232ca46ccc6503722dd202bc057120a096c46c4ae592d625c441e83e915c325ac729894089cf139c1c6452f8a5e090256ac52f1c8505860b7816102092b46207841107192b2e2dd84930a5d2b0e0628730956b103c6d84303808a0c0a557c0710042028202cc059035d2ab60a78d1a953b2a7418b8b3a9553223c7c0889e954309747214a9d97960c4459c400b829e002a4fec9fd0a62111a54bc3e9101d2a3e189830d17952a0617c84708a870d4c04d42d58a860b5253fceab1efd29be20a830094db29b418b830b169529b65a48311187514be299852f088d12ce09183dc803312d425980191f251246248816c94af0e242ab4a4d8a9a153c0b643a180b60e82521ca430a8615246864a4786260c3467a4a2d9bee0372222c445145a33d2521cce10a82336a337ca3b0b7619ba11ec46d047928ee2858a358bc2166a449c897075e224a516c31716d9289e07f80fd0111288663480888b3315ac2cc4a03987e35b24e3c57307b1270601886370c42375247bcff9076921c636f83b48e630c740fe472d83ba09aa35ec48b0d7916de2db8b1e8c3f01e409d80310116187c06c46a18ade04aa2aac2690bda15522fec3e907c6210a2e5c1250b8b048401343a187423a122dbc24f0346290a2bac2ab01de02222adc3f11d3e16cc212455383221fb227cc09703a1016602c80550111139602181bb062213fa26ec44d1a8903ce75b80f30701136e1078f6e88cf1bc46d78440884f0c7c1d4405790fe21c4482825110e901160228056882b01142334413808a27021d5c0450755104602284dc881f011426d43f3808a35f21e2c0450ab50c7602284e4818f011406341f5808a15d20bbc0450e5905ce0228dda82db01142e54089808a05da038c04509ba3df2002c00d000a0222022c04502da0c1c03882d7082a104c7a68f4514422bea0b6cf51008a2934022816d03ea05cc58941f580e20b5c1f9416d83ea01c40b68e8b070a381458941f580e23d3422a8a1d165105ce0388e8b070a3d5459489e9155101160228173072601c418489c714de1aa431c855300e2271c01a816d03ea2c647aa8ed1155907d603882d7089e05b42a08fc9098e0e34038816d0826104457b8380808b0114501831d1e9901167a6831d03ea01c4189844f00660b7c35085fd1e762ad4352872b008a3d340b685b70b8a28742a88b050a823bbc4828221154105ce4e38071089e109c184816d14de37b4523869e82cb068c06f407194da01c20a4c5410726265a038cae5078a154c579854102e60594082855302da16dc2e280710aa22412038c553071a0dac54e8a3b048e01c42078af315c205b40b981651d9a09944a2814909f211445764149816e05b40a4872f0e6e042c31b81f101b20a246c1440f82da16dc20785c512fe403447b40718aa62bcc226854115c205b427c87310bfa2a0425d8f4d081e105403883649433119432549fb89ae07c24f4c4551a81274e26589ee8b7f3d1c1c643c5860e0c4c4e9416d945a3a2c4fd816d070a3d54556416d93f628b40b68553155905b62df816d050a289c4fd8203143236d44e380310272295c51a8b19151e27a457982cd0172065c03b8d331c360f1252bcf51040628746da8a8f15e63d9c5974a198b7e05b414289fb143228d610184591469289e4fd8ad508b2080c2df816d050a28d24fdc9c7042e27ec2088413144e3d1c4e382171596132c166844d084e080c53f819714ae192c34f8db5158637045684a5789162b42513ca2d152e085c5134a359d9e3d6a516cdd1146a08341058a571bd628b251acdd1146a083c5578ad51bd728747a64acd861a2b326e8c2471ea1368e6fa81b49b37116401b8511033d205640a87369a83083c6fc4ad9806a399a566c3930f4a3bcc76c4a81884e3cba50dc13b1599274e5108413082a2b9456c83191e8a274a428c03515011e961c98d3c8b3b00841c0450f88f211f43fe44e98a1e212a202c44f006a35c2124ca1b1ac905260a485bf0b6e0f842cf414984920f840b2816d0822052442842bb83422012124c3e1081e05940b68249126635040b68dd28493103c2ce890104921f743d289a50576233c0eb88ab08f6268a15dc413081e264c2ce890104921f743d289a50a3e10444cd85690542)) (q (ReplayFast.packedGroup 6 0x42c6448c6f09b62fd22cecaa716a9002e74a800a8677167419d41f983f21cc268acbef041e317266ec20d042e2faa5cbcb3703722e5a4ccce99135924de0368d14926324dc1d78931109e18244cc4a7f87d21f8a48bc5b31c2d224e1c280ce8b8b09fc77585c490e7360c449486991da360c480428b90e621ec145887486f7171c1bd4531863e347217cc53105f112461538490834f083c0d342ef85920bba324c20f0c9121861238a7e894b128c252864a8c77024c31d485d922e218443483e310b9329e120813f027a2e2a4dcc0771dd237240df4917922e0fa41f289b8948f07f469381fa8483306c66e813b176903de07b8240819307f40fd80c91ba5257e0368204902b26ec7e1895e804f01bc03680268b8f16cc2e347ab827220523c5c1830f55081e103878a93fb16cc7de49bd948624124dbcdbf1ba50be617c83a2936b26d44824911922234324d1c31b1d2926561558edc927f291c7508cfa925f005c78f843f1e4507e615481f88d171a2c3994921932a268a444c8a31112227a416c9111a1a314c1058cce851f24fc434828f1059245e4db89bc9223244410b820f195d2446609820d186523ae54089fc91c300540cf40f3887e3d1c07948219222245c1448820880323844758289101909f614387f2847310040a64049847208ec13e8049011113a6274892f124209b414884e8936b26d46534e0d93060a64424483b8d4a1b7c1de480b84d60644706409b86a2026a3a5c74b10161e2441d4efb9b7e09fa3a5c7890e96202a61dcc3b0645027604c809c9df323b4419828d12453bde6ce8ba4904b0a1c4124ef3875e229a70ace150ea1385e2da84709b630d2408148b9917209aa0d2c1c70626069267cc47b10ed09f6044827d01892a062de8a8099eb027c0f0494789f20782497c92f128d239647281e095f737d40d74ae583fa03ac08148c98272143a446c8c9111a068c4884aa199f6318467a8ca9159a33e22e3c5bb0b86171c4fe487f90fe07f2472c09f1106168a40fce2f15c90a060f98aa10b760a02350c94f1c2e214a0d8c4031e8623920b7c16f093505ce0d881730ae206844f881b1035e01640b9801b003a1a8240cc8730fde0a2443a47fd8ffa206412d824f103d150e2458489190508564d283b1132508262b483ca840f081c10a82091811081e61c820719690bfe1f08afa83eb07d42a142fd85fa0bfc21e8f1693cb04fc42c49cf939e27942c589e091f323e46d84ed989163c426f3c5171bce3b647614edf88a600cc6b7816f9ad20b7a07bc16f01ed05e66f38b8102f1301e1068217180d3b662dd8470936f0f9c4db4ecf83ae2dfa766c5030a26111a765c8ab11221fe445483e50e713b0e2b58de69d6f21e444587f91162182445548399ee220e2714ce371f4a01c226fcfe31c510eae07889fd0756170c26f8fd896f30c645bc45f1831e17c46c94eb581e23a5427181b49c5338a417e8e7b08d6090a04fc4b7013e07422a1c579088d0ee62a18322859f0b3c1dc4eaf8272214274bc0b715b121c635284fd8a8221c227bc4fd085613da745cedf01b135767578d5d1bfd026e04d83229d0f358444183a3074a11b47c24e858a563cfa392c4a90e49349e0648284818b03140ff493f851a0a6449f482f905220bc693847b1071258e09c8e8492b70e341e6838e92533f1c15f895b137520e641c89290522258a47cc8f9128e0a644184e8580623c222bec54f081e15f2717c97112820a5c41e4943928a11ec4a1493992722554144885891f30a54149884a8f8f3b0c3e388f89a4f20a4417847b1ee11da63b488ed101e0a5c483457d8afa29321e3c6e5078d1da63b48955053220ca3b4c2930ed120e67b88838878f044c1e34acb871e38bc1c6492b8b862b2a062c0c512552a06540856a912f14ac2a84895912e2252676cd2719d939fe22f84cd13dd39f624783349ccf0e341c7890d079a3d7243fc0c9018a21fc0fd4e5f9cbe3f2c4568479115d38be1e883809b233884670c4590aad12462f38ce0891f123c24843ab9c5e0eaa693c30d0626338a44bc47f112e257a44ac897112934761a38ecb1ef526062f585508aef260419c83370aee2932627c5eb06c92f7e5ef8139189d14ce2998d90938304e44e04921852e2482432c16302891fee68e830b1a4d143e287886508fe1fea72fc89b12de11ec4b6489788fa11e444b4e4d90aa11ec42b4e41926a11ec6eb4e37871e0e341f883809c5b11ec3f04d4f88f620b2697cdd71a5b24d423d8fd68fb7113c3ed82de87970f941e54ac381de34ba553c20d1a5929a62358d4e82e305c45614467806a119a275c0331ecd110e22184ea89c313845344173834205ca53bcaa70d0119e60178678886310c453b407b832e01ea2c9c5cd0b2503ee29a80fa8fcf061c3f34e1f919622440d189129c37122c6324003899a000c79e4c8b99f6322c6908d1f1a5a32e270acf431e8d381657789529bef0e341c783f7070137564aa83e91065096647a8dd512d5095e6fb825904ae34cc4574259912209644a94df790f234cc4764ca7994e20e26f9c335066e10f400d81b29bd7100c1e8838c9ba322ac7c088909257032404448e591ca24ea492c95309e62552477c7f711460a5c44748199072094c40c48e59f623742414cdeb12552046414881111de0a34492481190220a4c4724829906a) (q (ReplayFast.packedGroup 6 0x142c0be81d71fae231c12d82bf01221a643c2862900ca3974496813f06b61a82337c2670cdd199609e83c28a17142c02c87ac8a17199449a8827106625f449c850b0c851996419864312fa24e443b88570a17142c51a87d7004a19941f08981048e1a8639c86a090ef20cc0c086430bb2075c4018fd70122096c3c282bf00ca1a64349883d0df6197c1a9835b109a1a847f08eb31c260ebc48781a11fba213a413c4bb1a5d190e77c8643104e0a1c407464385120a4c47145af83ae232a139c5af04e6375a2d7c83312460a34476897d127228ec4198923051a21dc47642739066248c3508d2d1fae077c3e785d702fe075c46580910a3a25041a98949095609cc09f841d0de6190c37c451d8bae0ecc0328e4e84e712ac04885d70542101c0548d950c4a189c13986c10df216bc7248a890a3a0b9c7498aee92fb281c7d9883292f70c8401c497785be25d604586a292bf00dc6b34931831e3d7a488c91116ce24c44af8db5197a0c54667495f996a30646698bb30272257c65e8453078201dc63c495f9b6a24c64888b6719a6080c60c8cb51766112c49849438b1e2162498c139005a0364319808b18f1248618a88509223334c2258cb50c3a32f463c8bb30066022c3518dc08c3b116c53841af835e09747f3408b80ee195c30e87131dca022c14890129193122c2448c9690eb0c5c18c8d20852b0a5414c829710e90a563f782950fe922fe70c8d8c917b00d40198b9490b7301c42d8c2891770d1c19140258b660092432c16b10c922762058409132121fe7748e6f20250126024887e846f10e421a8236912f02bc44ac0370cf9222616689d28143077c050487784ce14443324873863e38d2434c4cd016e28b2423c8470bb622fa423c8bb0baa22f2417c48b03810f0601983c11cc5209628b8b808b6b16d4634465187e20de432884250b763e3a3f2c20f1ee901ce00b801d00e51e765688e368e8f04e427545818b023a9c5ef458198662f1409d8d088a67122412c450f80f201dc64a44e78b6a16f42cd44db81d6041211fc23f0a66390a200c8f91bb20d56200835505262092222c22d10f90e861d0886e87ff143c3fb884908f6211a1ebc48b04b10e8645288811f3a229a1b0c081067101660578e7900b10d76227844b089a348a1a4c34918810d567dc88308693085c691425988a2127c6b48d648337241c54b890080b302bc08380af00b106361ea8d4082532b8441e8b3b12d103b645784db15e501661eb80590646076c0c6810300b20d5472d80ed060a10d421f843d06ba03bc1eb8e0f060e03ac0518129044e066c1c6834903ab256c1c04129820603bc0758dbf1cb61d1c135819f04fe139c00a80290e960ce475b8b9717960b6c35486231dfa3cb4641405983b609640c6810301d638f47698e5b048e0f5c0ef81d500b2099c113838f0fca0f840944059831a040c6df8ed301de075402c83d704b203ac71e8e5b01461d1c135827f0a72139c3a5844506c2105c7f487e5070a226c5288aa10b0200a41684361888a20bc5cb8bcb00660b6c35486231dfa053e58c8b5282531e74094814f1f8909660c681031cb60f5c1d08e7b06c20d640ed810301de36fc6d8819b0e8e09ac13f83ff0e96258412c460588aa18123ceca9d10d21112094c1290f3a2bdc54e8869919229b2417c88910ed1f961c781df06b20fc421087e489cf14242738a34902b0cc43af47e59c520e323a3c10301de110c57243d7815e0f5a398c5490e8d0f5e08380af1cf20f5a094c1291f861cc23cecaa91d523e0444a4731912a250a094c73102522052398c47f08f625f21ebcdb504ce02bc71e818d020603b46df857503aa06bc0ed8e5b048e077c01d822104fe0d240f6832506aa0d741eb879d0fca0f8472087310b011e760ef882f03be1604398899908f62482398ce050e72246c4c48165119d16065b881b918c50f5e1eb87e507ea3b2a1ebc8291ba20f5c4cc84db9de622aa1ebc873115506c651f8f26829f053c44e81b108f604a20d8c97d13660ec44dd412988fa25fa07dc0fb0251053e4bb847b08fa1ce44a240fb87660ebc07d412982523ddc1f2879c825325ec1d689b081f721041f2897481e712f42c040cb80e23e541c040a18252178c5c0836f03ba0e341a981b103ae130c4ca8ad11a3609ac07d83810042007406580a10aea03fc19180f308d60c12094c1dd036204a40d881dd132a13142618ad103ae0e341a9814f1d8237dc0c38021003a0284063414f871e0fdc4ca8ad1071a09ac1eb8187063e01b474a8aaf1bed04a64ca84c3098a0e3c1f0838d06b612ec123830708062c3c1bc83cf02da136c44b814f02521d2c57688690a8631942e8cd011952083c61544db848e09ac115823b02521d2c4348aed122224c426d89a51f22269a1ebc1871f9e38f461d8b29087e37da1dcc5d1083d03ce1918f47077203cc7cf43bf87ae0cda0d8c38d071e066c0ce835b06a6131439883bf036205e458d43bf969a0de476184028363075c1a984c304ba2bec0cd873104ce07741ad838f07c208840ce82471b9a06c47028739134a246c46789890fba17645c88d971fc106c61ad8203060e322c22782d90d3e1a8c6ad871312be100c0d883bf1a0e29cc642495f897615fc6f38429063e2e0c0dc8c6a8e6339e40c3895e8007123400144db889e0b64632869f0916) (ReplayFast.packedGroup 6 0x12245c78dc11879025611380bd000a162c2288203012a133405284890c02127a052c227017a001404a8aa717f5025611080051712303c11380bd08a2162c244849f0e2235546a682cb0406091c5f886bd1e56070c2558095014a2fac0d78b7f16863034015845f015227ba052c00504da08845c48227017a11442c5849f0e22355479587190d1e080c05280bb029a168460a813f05361ffc15781a304ba208205dc4cb07063042052c58b08a211846ba40479aaa042c266873e800b089c05e8221181213340cc845104062e340028037008e30ac01980f5186a02946b3804d00a601446168bef146230cc5138f1b0d3e02ec24384891b6630ba052cb8d008e30ac0198227017a088460484cd04060c1c14e8c32808f1874002cb8d044e02f41108c09099a0664228820317ea001461580a50916011c5f784610176192c61682cb102e30ba05dc2c9143102963978ee10a8230ca023cd551e56070c5bf8c2d0592117c4f74005971a2fd45a3802b044e02f41108c09099a080c07a800504ee09d403b8451145e28cc0068679014e029403b8451058e122c01584cd03320b743a483c102de1a7c2c28141094a355431e8f2b0cbe182c382864108c6011c117400d862a30ca002cb8d168e00ac11380bd044230242668a2f1466080c07a8dc10d3e1aa4085862303e2003405d8005017e398c05280a70c7d0e9e6e58662839712a40e54177855614d40bb439b88be0c3424243978ad6167a1bec0b7099a3d4a001c21700050db605c82170e82195219fc4531ae507e62e181f8839b02bc4bd405580aa07320d7c051035d026604c8e64860302041df4185830a01643c542b99b0e24a20b7c45302dd05e62f18178856b0fc43e842a183220fc42124295852a226443d82930ffd09066538241177a04e46124283874e0e94235830084e3137c74a421f843e17742e989aa843f25442e7895482a300c416f86a90c7205441e041e980622b7409c8151801a035a05ec0bd1886314c0a88b4f062a31642298c05172a07a461c407b93de01ec2af8d38843b0df414140bd817a05445a74219815e0d8a05ecc59172a02f4692418983761cc205ec44b0056091c22d803b1b6a02f41018d57180a09bc773848b0cb618847ab8c4708be0cfc62683831eda315a0a8cc59089630e46028b95031205440f48c4308b6296a0f4c8bd12ed06265ca8c05187231642258321063e310c6298c47117a25d478d4151806e359c0298c47061a314a08ac0431de23b6a086ccb30b1232c2061c05903c102f66da8a5504422442054c10d091a01f420682a10aca07a405e80a9018606fc32d86590d661cac76d85230e021c242c3853f09ed030e06187cb0431030e33f860f0d56352476d86c31d3a0862054c10d017a04540f4856505420c44021840d0dae02a46aa86ab0cd63b6c07285230736030c0ad81371d1604dc27f80670372384c39481810cc61514381858705361a2c27b40a98c32183c3488629021a02f418880430312054407280671db602a43578a5f0d72180c53941898c5e183c08a81e90622010c061818901b102f608a856505420c44021842b00fa117c2068431017a0db4267860f0d121c2c76d86b50cba19ac3e5821902b6062439482b5053617342e784808433199c70941898542103410f410d8622010c215807d08be065c164840d0c0e00442fb865b0d1a1c3c35a860f0c5e36743358edb0542159429184830c4a19d434987cb0e52384c3338669021a09c413781891e1612040dd853f0b9a176426c839702b6087410c829a843b0a3410e4189859201f40cb80430c0e196c6ce826f04e219ac2158e130cce198c00886b51db6148c2b2872904da17dc317860f0dc61cdc387868d062217542ed85cf0bba12fc79081bb0312080c146821d0e06085c1de8ccd0ea2312a10ec4cb01ae08720c4c5650542010c206829b03120e5c10fc15b043305ec03341898a4613dc381410d859201f40cb80430c0e196c335842b1c26198434286670d22004435a8edb0a4636742b287290bee183c35f870f0622117c0868481097e019c10c811102f6134c13c80a903ce062210cc2c900fa065c02186070e1e10ac79081bb0cb636742fb862f04320b240cb807d008617dc31780d5186d0436164807d032e010c303865b0cd6384c33086850cce1a4433180110d6a3b6c2918d9d0aca1ca42fb860f0622087c27282b90a7e151403382c900fa065c02186070e2e123421585d50b9a126436a85230cb6367400886bf067a043426b839b02a202a40c4ca730c06187c61b410d8b9a175c2ea85230aca1c0c13c8d7f06d6043408881890b9a175c2ea84ef07f225740a5895887f30fe470c895689df20dc41a835b106106260c488bf03ba179442f41898312219c425835b10c513962a38728843f079c277821f09ca086a10cc1e701ae08623e5c1b91dfd120e188845f081a197c3828e13037212142ea84828d4315940f48e8c8cdf00cc4df4643806a03746d78d708a17114c6a9431d80b2404208cc1871d0604640138dbe8513061c082810700de37a461f423b97822f245d48e7f173d012618e8048807b122c6bb8d6e8013002401e81bf038606ca0fcc5b3047607e2139c97d127217942858643051209ca321c64312fa24e4350866f1bad1a8629c8d2f124625f449c86430cde375c2ec80590f96))))) (q (q (q (ReplayFast.packedGroup 6 0x162c13a859c814b00045ab822700022e14002801f16ea080c0018b3e80cf007c0008005044e080c0338b8516ea13345ab826f0fca042c3978f391705019e00f8001000a089c101806716ee11440528b730b122cdc598803110d102960338001014a2dc41c18b6f003e089c5bb84cd000a080c5a989c91e7208ac39786cb111229ac2308b6d11062d42052c2270002019c5bb801f060e00144f48b6a80cf0c1c00f8001000a089c1018067016a1334228858b014a04d406e8b38826b162c1c185a116620a6a052c035014904360a6894281e7114c3214067803e00141018067016a114406e801f154e000459940dd806204e443440b5844e0004002801f04062d040048b5880cf089c00082210eb6001400f80b70406162c03381f10ce218dc05a80b982722d0205ac005003e02dc0008227040603740188b4080cf162c00f8001044e09bc5ac401f8442089c4888001000a080c086801f16ca113413b8cbb199a04d4490401f81e60434110822712220004002813d0076116c17283830636019c5b0875b16c62d7c05c86550726007a033c13d08b600ec1728307063604341c18221044e2444079858b000a080c01681a7198e2a945518cbf0a82010c27b872f0e6e1aac31b86151db63c9c05a80d900ce0e5409b81390c75069e110822712220db4002413d8442089c48880f300020014101813d16ba162c05d8b34827b08841138911027a069c2a08cb8853b09645d541a7827a0884113891101e6162c002820309ee1cdc4e08baa827b0c5c11082271222001410180f30b1637f42a083d718e903ce0868221044e24440008005040632cc54a8b5b152611440d38ca9027a32bc18b802d08a20b7c35286df0e5616142a089211e720ef421684c91d361f6c07986f2834f00b41c18cad034e32ba09ec005000208845ad82271222080c18b8dfd0a8232ba086c221044e24442d0813d021a08841138911053a32ba09ec2270b420884488813d19a2162c665829d8a82099c4d6413d8442089c48885a1000a163409e829b829a216213bc383089a00b466481a7199909967778d1e84b3122403c8d791cde2b7203ec26f00fa20ba098c317037204c2117c22f027a04e45f2422f978e04ec68741d1816e3bd20d3c541118904d66598139176103d60e881e080eb244474b8d00800318740008075026a2efc1108ba9006e03d4002413580ea000401b805f000a088409a81a719fe03d607a89e8834f0014110805f000201d409a80310406069c6408dc10d5218e476841a7800a02dc2288059000a00c4101826501b618bc3198d550e263cac4748d6e826b00c46548cb318de370427585f907ae1a7c35481351d72355431186871e563bf4314891480eb000401b80050442080c03a84510b16069c553822f006204e443f422f84062eac5d780af045e15046fe422f860e0c2433e8bac834f162c0d38ba104ee2e6a0d3c58b08a200c409c886918e202ee05d842f04b101d60008037000a088403a8c77193632345d1813908ce0c1c1848d6700a6324203ac001000a08841018075179e2ec401a8f3c80eb00dc09c80031976333422a80af10a20c1c184867d1981000e09c8031016e13341378da101b900060018221000a089c1018911033202dc000807519422fa41378031027203743178d5502162c846e74075816e01d46478ba5006a370409c8a5c80eb02dc137800917a22f8c01a80db08a618bc31a8d550d4a20bc16f8075061214c45ea4009816e00c409c8ee71d220372001c0050442089c10180031222066405b800900032f246808d11191200c46e08077058e1a7c35485f70c720002004c0b70012069c647896317a1069e464803508a60b8434f86a90d46355431c871301ba127c09c82911dee2f62004cca117d234c413789c10cb63672001c0050442080c00481a708aa08bc05b82770b160a6c137800315d22f5c33881390c6e1bc214dcba30272143c337427788aa09d601a837c845f115413a858b045e14cc6394275998a2ec403c81390cdd08be2c583d6834f069c5d58cbb18e200c409c84510b1621fa0d3c4cd034e32345d084510b16270479b41a7954e000c68b4009845e2efc67f8ca9190233dc01884510a86066405b84cd00ee0b2c06d862f1aaa069c6c5864b18c21174004422f80be00d46b2869f0d52356c31c86231da232cc5d48cab18de150c12c8ee91e523cb409a85f90ea63e6475c41af8fbe38b43dc40f5815e02fe183867d127d02963028440800b001461b8221182e089c10180a5180609bc5c98c37017a02fc62a85a1029a16344f240bf889a0e0c6258c511d12150432940a98fe6353c41540a5800a089c05e82210406314460b8c41099a1504189875900662e4a002c227017a080c002858b014a025405480bb88a213ec6fd8dc0812b0254054c227017a00141108b89154e2e1a04ac0a9012a001411380bd154e2fda04ac0a5012a089c05e80050b1611441018aa7102e13ec39786cb17fe2fe45358bfd070605342d089e5180102a60528095044e02f400282211816162c2288817181a0b2422f8d7517e1029611380bd000a162c2288221040610bc266849f0e2a1cac27b85411825025611380bd000a162c2288221012a029421784cd093e2e24605871700661a9c17040a5812a089c05e80050b16114410184fb0e6e1ccc3538713093e) (ReplayFast.packedGroup 6 0x197435682c9081606a41158ad3142e2a34773848b1dca2444326826d098e0802117c22f13ce0bac355869f0475014611789e705d61aac34f80510477073411bcaf1164e3c6c50b422f881a102c02182ed0d621b7c20383b7164d08b622982de844f0644078855a84430e9c231420b848e0b4a102c06f1405006e009801b126d07c63ca8fa71bfd046e0c087c082333a0c08d811883d70ff40a641e196f60746189830d16f1071e1a8831f187507067398471072d04460888278807b00f45134049807a01220dec03d0f39032e01e80ca834f00f447541a5807a0eaa0bec03d0af9031601e80c482eb00f4247416f807a39f20b6c03d0aed05ae01e87cc82cb00f41814163807a2ad20a8c03d14dd051601e8a4c80e300f40384045807a01120a0c03d082904f601e8412826f00f42084135807a103a098c03d07e504b601e8b00821b00f46a840c7807a031a080c03d02d9022601e808881e73a7c1bc8fd081cb2b6467e40c9819212ba06fc20b041a02f206dc17b02fa035602c87ce817300f40c38a20816b03bc6b640a783220402052cdd5129d02562f782a080fb0d1c17e407b889200ba03ac187040901a609d81508097000411b819e808f0004114402f80023882006c00d185607b40178321168d00be61b800d1856011c692400d801a2d1c02c802f1fca30cc01b87eb185a0c1c61b8bf509162e340198f1b02de1a7c25d8d551e56070c7648fe712620782017c00d168e00dc02c802f060e0c2c33e8c2c805f2e3402c800d168e00dc3f58c2d186e114c01982df0d461c4c35486230d3e1aac5f78461145e28cc02582f117ea3554019846108a60b1c2458d6f1e561f4c77e89ef1b16404c25e84bf038a05ec29180e500f500360068c3708a62e3416e86a30e261aa4311869f1ab61aac0178a2f146601a4617848900f23ca4796833f1abe0cb41e08093094e029c2e783e7022615840a0863d0d821b9430587051bfe37841cc8eda80d330dc2298b8d05ba1a7c3558d55064a01a45f78bf51e56070c06f8b7f1e4e30b2034c041186e114c16e86a90c2e00bc0dc806a808f02546da403d808e07b401e4067859601e42ff4047807a0c84769403d9da6011c0e38f15143a058c0b58145006e113c034803300ce01d401e8ace80eb27c415482a700ea288c5558a91027206dc43f857f105101d6137807515723f34514407593e20aa415581b7088901a64f882a9055627e44fa89f313ee08b413781b710f9019e4f882ab14fa29e450f8a7b045a04e40db87f0808f011c4f585b90b82166c4f882a905560ab44fc89f5142228544f9858b04de2232023c1c7089e16e42e0859b13e20aa4153804700ce2b3c03a8ab9036e01a203ac0011e01019e01b8033055a0a9c01e8a7d1516162c02c81e1097610a438b86a705be0c1c185867d150900f6057848b13e2118401982c7032a0aa415582ad054e078425d849b007a05bc38884c7060e0c2c6aa80730cfa019a023c1c70066011c03a807d1396273c24581a50e9101f601989f1034217240ba82a7026212ec07a40758b7217042cd89f105520a9c4f08acf037201a64328828808f27c40518047008206e4034406784022b147738a9e808f00cc4e589e1139e114c738403b8016385200fc0011b69003e1178c37172604fc62a4005800a39b4000800f19761d4400f838c801f00ec67f8c8d04de00140968c41016e2f3c03b803101aa18bc6aa810b16420702002cc41191a33fc00080050076003c65d826f101204e45e7400f800a00ec6208001003e348c1ae800e803f000400f403b988233fc000820b069232ec00fca51002e3d6a002c001000a348c7cd8ed714a236f400b801f04c626dc28d401f89c23bea002c26d188233fc000844d042e001465d800f801e007c2a08d1e803f241446282631559003e6208031179d00163f2810b0e5e0992001c58b08a21334137848b0fca011c33687110e5e195c24c84f5105e11cc00786488003080c002801f0076000c2288001005a019c2c5837c800700ec03380050002007c10181d117c2000c64d403b844e00ec0528067003e00141018c9d00122f8a01dc0050002029403a8067005a007c1138203007602dc5e8813901aa18bc6aa8ee7191d00ee22d803b05ca0c6c002801f016e0004016820301b618c4308862f02161aac6aa8067044e02d45d28bd504de122c03e8f271dfe06f40b281ea816b02dc01680db0c5e1aac09c80091926093464c83830b42043464f40a580ea0014000802d003e02dc11382031f36348c01d82e501b618bc18d8d2b0592010c6508d8b17d101d60028001003e02dc113820300ea34dc18a8ad880eb0b5c000822710ea001400f820308a637e2033c22700ce02940028221040601d41138067014a340400083151a1902967ac822700ce34440028001005a007c05b81990442080c68282c90086036c31785f71a0a0b2464480770475019e0338203000a007c00080b503a233ea033c0050002007c101806703a2342a033c0050002007c10181d108a2116c01d82e5014a007c2668005000200b405b81990636019c68182c9008635ac64240a5800a000400f820303a22f12033c45f1a050006000806703da02945b5822716ee0014101801f016b02dc12440a58002089c002801f00ce029405a820303da2df405b80f3017202d60f6820308a2)) (q (ReplayFast.packedGroup 6 0x28e0518aea815f16c407940a381462b9c02e8409080e02bc37783ed027628e2057c7150896028c5738ac10b1e404c54140a395d6022402e80a3017602bc4e88307023e2b5c1868ae2823f0d1c02981a8817712ec2068adb1e5212246ad87110896126a051c089014602bc4e88307043102be18c8ae28147022402e840d0176028c08f8adb015e274401584a0823f0d1c56b8ae3061e02bc4e840bb81120c1c02e801d081a0da41f883851472227456f83730d9e1ae4794816f15b5022602e80890176051c0c4811f0317102420383f71335047e044811f0176062c17a818900ba051c69d82790749062e0c4840d080e26220c4c05d011202ec0a3840d08120d440a58986828f28e42068409028e0d44426898702760fc45734147880e214c09c8ac0823f02ec2058407132610342058351130902ee0448a3900ba02ec08f8ae7027620f208fc11f027f10241f88968823f101c4b540bb8812101c05d83fd07ee25e205dc4090176062c0a3811f12d102ee20484071c6225e2044c01d0712053400e845700ba29c405d831b027e0e241c38089138a27544ed8ffb05d502260c4808915f23ffc57a4089811206ec358900116210626015801d08ae10242058407149628f45278a450112298c0ff86b10856131c51286df0dde06241da83ef145614e42bf82230a3504fe00e838900ba00741c3813e817700741c48387017604fe0d98a4f027e00320ffc40d081203041bb870d0d9e28f435c88171fea29020d9c13b163a3ffc58a40bb803a0e2422b840d0812102c203883f108a2104421825905f6205c4e3405d93da02ec50686a50dbe01744ff840b080e0c4c1db40bb80ba27fc01a8a0d00e30c4c16d405d803a0e1c22b8a09141a29c44e183191ffd007602e8a1300e2007405d8a09070628345078327140a205c1168a00817701c40f6805d00e2007418d8321141a270c1b5831903fd0226206840b1fd501c602e801d13fe27b401a82011419017600e81b300e200cc801805d04ea2c4202ec071003a06cc228823b00ba022405d8a4108120f341538969068e28f41848a4a817700cc2288d710d4a1bbc1f58a4e811300740d98071006611446b886a50dde0fac05d801d0366017403880890b16114411d829b1591022601984511ae21a9437783eb0812101c04480bb079a26841fd899a817709d458e408988a208ec05d8217159101c6044807084cb1cd44c942599cae16cc328408980ba07b2038c259003a06cc228805d0812102c2038adb00e22b7c16684cb06e21b4c36686d10cba1ab4155835f068e2b5c1328a6701121e844d78a831d4a122c795843303863c3a044c25915b60aac02e801d036601c456f835f068e0d2c1b886cf0dda0fac57383d50662102c203899315ae2b7c1b886cd0d5a3fbc2058089186200dc76d89d0855706cc00e807115be0dc412c8adb0d9e1bb41f58ae7081a10241f88987113a05be1a3873480e306cc00e807115ce0fac37787150e7a2a0a038c25915b6017400e807106be0d1c1558ae280e3096456d83cd0466208c00e842108462b8c038816f068e0aae1168ad682df0c040b7839f01110a6e2048407079a0a9c4cd896906ae267423e88a884b300740d9805d03da28e412c8ac084f3102420584072016264a132c40d08160bca03cc079081a102413241b383662c8a132cff104c906ce00e81b315fe08b62058407061a09e20ddc40d0816101c187804314160bb20d9c1bb15d6205c585807903762bac00e840d08120ca435d86d10dde0dc458b8a5304ca0e0c595405d80ba06cc57581bb80662c8c100801c83670074205831b06422bfc4f1844d05aa007c55d405d860e0074205840700ba0c6c19081bb03fe15041da86d90dba1aac37682eb07d606ca0ffc1ff0d62102c203854105d60ed47fe8af483ff102c20384fc837711442058af913ba0b5400f8ab683670e0c57e405d860e007402e8033053608b410090070d3d017600e83070816101c02e89d1063e2b5c13c8ae280bb00ac00e8451060e1034205805d15ae0b24175845f05aa010c35a8ab30cba00045608a831dce065c24580771dca2a6c177801104da131c05881fe80bb007418381bb081a102c2038ae30a8201742ab83bb0db2356c7948adb068e22d202ec5410376102c203805d14ce1374370870e80bb3664237805d11062a6c0d9822b03862a0c2458743158106ee0158451037206ec5338ab300022b045418197091601dc1558ad71b322dfc4418a9b038608ac3a142ab88160b24175845f022a1acc32280b1098e133478f8a9a855308dc11642a7881a102420586eb13090a6e14d8307003a115435b8033081a102422082010d4a2c8c58386ef07d60d1c58e83cd130d0a6e183801d006637941008b1084f3150447b82ea84ef0f3c08042758816101c2a08313076a1b6c73542018816101c10042658812101c7f942498812101c4ec900913bd08ee5e68ff4846f35ec1754201862621c4220401d803a2cb20d4c35f07a610840a8401d835200741008b0d102e2bc450b8033045a1a8c2298a8d01162b4a117c053063e257a100c1a904022bc422986b7142d08067ac801c835306a44f38319164d06a61838897003b2c0c00e830d164d0146019822c803b0bac355805114ea1a7c00e81b7157a007c11b401d85d6014453a8465089608bc00e81950d6a) (q (ReplayFast.packedGroup 6 0x55a0d5c313184506a66138c1b17162fcc229897681f30c845a28c1f09da155c2a0844d184205240d482f9074a268c0dc80f9036a2fb20d4c24d1ab20e6a0c6c24102ad062e2ca85970201055e0c5818d1066055c42981a91f8506360ee81aa82af06ac3fc815706b611fc41e418b8356062c427815707620ebc0c641ab8ff2055c29c8e4c835306ac0d4881c8357055c12987f8835306a40ad8832835308ac0ab418b831620f40ab847f0ff1062e12481b282af055c12381bb10aa06a420b885700b2098c13382690ff2207440788330dfa079434a884f0cf6008c0e3818b1005055e0d481bb10aa105c42b87f903be20cc0f2884f03de06ac40e8525049e1bf434a86930cf6197c7588157034208b20d5c85703be20cc3fc81d910ae20140f781bb10aa06a420b81df106601643d68d870a1a1ce410083e1107a338449e88591a7e160c40181ad03560874084806f0245071e0dd81a901ce149412786fd038e1a540dc8dca83df01640d481bb082e0d920efc74d10ad06ee0ee81ef107a06ec41981df0f5a06a40eb87f9100601941ba41ef83de0d4c42641bb83de213441981bb04020d4c41e42018352215c1d68237109d06ee0f7884d096220cc0d48857048e0d4c41e83ad0376213a0f7c1df0f5a06a441988570ff207bc02f82011b0e1a4c32f810704c620747f082228403091c1278f3f0a5620720f7c857012606a43b5824703b30954563880e8353215c0d48852838f1eb442a85dd0f3221320d4c1a910aa071c10a8832838f06a40e381ef1099071e0d48201109e21542ee80590f5a06043fc8fdf103a093c7e387990d2a06e434e41a98ff201643d6835b06ae20f442680650432200c0ec8833163e189431386c10d2e06a412781c6835301643d6818101260afc0d485a51c3a213a10cc357109a0d6c41e87f9043207744194219895601643d680650b6e0f2415d881c842b1d3411d41b3906606cc419821510ae0864100421590660854115c25b0ff108562ec853900b21eb40c082bf0d321b1c10a82e705ea08ac4268dff10a908562ec80590f5a060415f86990df6085442980f10e6a3a4c30d821910aa36ec1f08d3f06460e1c6f7424983ba21543be823b90ae11ec3fc41b38ff206cc123825b10ae08de5e18200836701643d6806d00be06a442682f51d6a01643d68181035221340d982bf0d3218a4374822d813e200a10cc35b10a603c408381031b7e091c0c788330e720d6c5a680f107c2398469f82190a2e1424766817704d508ae42b85d900b21eb40c082bf0d321b1c17382f5109a3924111c1d7100508662f180a105c6166210ac0590f5a08541ab835b109a20f410c81a900ca1fe210cc24704a209c440e42158aa6215410a835108f220f210ac0590f5a091c0c880f1109a3d2c0d4420190aa07fc0f2c7a305ce01643d680f110a60804426875503ca20f2100c1810bba024c2538dff1aba1b14364869b0f2a1f24123858f1afa21620ffcfed0a521e0a0f7c351107a21540f2c47d0ff1071e7ef881c837714a41ab85e910a6040439c8e510f5e34fa0d9c5dd0bbe21541ab88528353060404987990ea61e142d2862510ae1b0473a87a2831b214c1ad883c831708ac04f81a111063ac43d1884e8313059c21d822882cf05740f7415b831e03bc53241558de61be4341862702aa09ea08dc5d9023505461e28ac2829701341a74141965e08541d683b3132d04fe4498046803b158400e411f8f5a29fc3ee40f3903203cc3fa828d110d03ce149827c8177350c734401d803a34e2057c01d1f45028e00e8ec4811300740ad407d803a182a03cc01d0c59017600e8704808b063c72d401d80f20074079807c803b02bc02e801d0846108403c82d7068e06341e980450282071c0a8407d95f228f403e801d01120d447ff82a715e9022600e813f00b901f6189807880bb01e402e8a4b062601f4044840912d101f603c805d14960224057801d081a102c189811f147a028c1a3897280bb007403e835706b2017203ec07905ae0a9c1c5405d811200740578363068e3afc02e801d081622740a5807d109d0226057801d081a102c1a882a70112261202ec05d00f200cc204840716562c8c05d857b00e1047e03c80f3889e0174019830b046e0b7a057c0af01e601e402e8409080e2c24520813b07da1bbc3528404815f01e4057805c81e700741f880f3003a01e42068409130e0d44189813e81e7017403c8b07015f113c11d401d81e6103420389890816264c057811f07c2007427685ab0b4e06240b3834d05f60e147238d611266246c1fa89a7052216443a286830222079448085190a0e111c2b9849282cf047c00e838502cd0626203840d1312047c1e6834702cd05be02c836882cf101c2058264828f01643d840af880e02bc429411f84f201e416b838a80fb017409d807d15f902ee02e8a5302762caa057c18b02990226206840901120d1c4c380a38ca216cc0574089874627f41d2407d80ba01e4019830b055101e602e8089014601e405d8307003a115c1c48a5b070e01f43c68dc280fb0c1c18c830d138a275403e824880f3007422b83070712296c52589dd163a01e41888b07102e2be205dc40b080e264c051801d08ae022418382e500260e241c380bb0b76171c07983db07b2059c197828281e71024203899a8177028c00e83871b85) (ReplayFast.packedGroup 6 0x13c02c80731492225412f8128820300dc6b3804d00d200f405f819f087236d476b804f00b201cc524889504260444080825f04aa04a61c6838f15960f441d4812b0b762a1a088c0371ace0134034803d017e067c21c8db51dae013c02c8073112a04443408aca822307746b3804d007a016403980af84d63a545654069806e02fc0cf84391b6a3b5c6b3804f00b201cc1098d91026208041698191022204a40578069004a090a094c20102ce02f40fe81b3080226f2088c21300b2040205fc059042600040988201032202fc080ccf506cd02fe00081310322059c10082d303b2084c08089d7167a09fc30e89d7000200dc02c88950426145c05f8385022222dc6764111914213a40dd8ca319b2317c5668cd6817f02fc45084e918f6090466a8cdf09d62ed205fc059017e33b410e883912761ff41d9825282030004098819102ce187426184c5008e00dc6b3804f00b201cc44a819d02023a54271813c820300dc6b3805900e62924733814b06bd02be02c88951b6a0732034c55700b202fc14a847f136901460348b37020e2dd46e0869f1aaa02bc0198b5300ee122c76c81bf097601440e1831d115d02be59b8b750066113c6e086a30e262dc42a085450a7a00345a985f91db213ac80984bd027602ba028c44b0916065c23e847500a20404034c12916d5014625f84bd08fa112c24589cd00a2133426b84d109aa2ddc5b7805d0e8a00340d480b700d204441c38b6a82231d2450d859080d3080c0f38db50bf22daa028cb5b08fa112c03b848b020e007c0258b6b16a200cc0288749078205f434f855f02f635547958ee5038a01a40884129803e041a080c2c71b02014207dc5711a8902f60ee894100b21f5405e85e5020202f415780fb04ba23e4131896f12e223d427981810bde377c04a83e1026625a2080c1eb017b02f44b540fb817a03ec1ab896a81f708cc1af40bd817a0b4c07d40bd84161ce41f080bd055e09dc0a6825d095a178c20b83c502020d542b7812884ef082c39c83e11ce602f207dc20b1f861ce41f080bd1ce63a141f085e31c7616d4080856f01f63a547018513045a0e3a105c2af048e3a1445040bd817a082c05e89710e720f8c1f08e3112d102f613b89711caa105c15788a1017a1ce47e183af0bfa3a3c420427784fa091c4b88e55082e082c74282af04ee093c40d427d92e2105c157873907c209f4718881e84fb1ce41f1896884f717941af42798ade0fd46d54277913e223c5a588ef1ca509d60eb823e84db269413687dc84e3269c75987e284df060c7408752817b251405e897e84db23543c24253988a04ec3fd423386b6064409841cd80ae33b20b2c165080502f605e8e3f1091041602c83648073007c01c81070036073201cc059020a041c02780388423007c52b42078042005427c40079a96001a0bec0331ed105d62a6854f046605d40be41fb866a0cdc21b88e0818309bc06041f588f211f445740c1818227ea0f4c2730019076e2e880df1222085c605413d83ea04f20e3c297026506de02c836282d712440b5418981e21d520b2cd9f1bd62c3c72241098f521ef41f487be80eb01b4037807481b303ac06740d79dda04240b240cb86660d9205ec945052e212203dce6d0f8e099c16940699f3202aa029c23f1d9100c60e981c70e9a063c0e981db006e014c0c4802f003e000403d82c304be10e405e80cb017e319c5e48d01191201a423080311b820b1c24584eb0bf231943a4869f04da12f425f89ef03f602bc26889108197014c01780bd0872007c03d800101ae032c5f187471939035e05e8c8f17a200c406b808b0c65035e05e80310272036406b80df016207f448840cb817a014c18988bd00e21a7c35486a30d5618e4311871303d22e645d2848b0a162f9c065822f17a9032e21c84351a7a3d943d28391067a2f7429b84b904ee032a0c4c18f1b2616cc71d81890b6200dc0cf8439148e24446da835d04020c1c3a680bd036602dc4828ded036d06260c784db1b2616cc71d85b1031208041148321088506de690854919d5014e10380371ace014c695821318da34dc18681b7005e01ec7cd8d1117d2328405e813900ee0f020dbc2530aae33cc0db88ae840f081c1388307089e33cc05e8d1117d208447574271817a000403d8271122234441838be902721ddc18f803b1a6909c603d80bd060e02dc6f680df1a21081e1908d22809700040258013125d06ce0d9820684cb0d947ea8368836306c477f420f81be083c00642558232095212cc47b121509560ee81eb02dd094e7558861037505de5a6817706f63b3417180a0849b060c28e41d980022b1a0d9c1d910b504de28481b2819704dc06541158592045207dc41701f5092615782b8847f03bc11f423b83ea08de0f28108845b1874083422b989211a2111ceb9124508765478bd2843317a46274215830204ce2e982bd026503de49580f6842701647f242019b5a17c40b7414b80a6052a098c20100b2041c0b38130840300dc08341ef9c1a24120f2c06d00de172a0efc1850bf620d20ecc213042202f20e3c15b1d9106ee6928b690c3a2eec6738033089e34945b4822f19e233b463f897719b506d60c88e5a836717845c041ab858617d20d4c031005a2cda07cc1b3035230741c181ed18460e2418d80f9017906a65c58033035606a20d9c241029a)))) (q (q (ReplayFast.packedGroup 6 0x440f5815701b61d4c31286c1068a16b4089807d01ce010c489409d803a250423e8890803b2244008835b12a2007423d8952803b00441ad809d043e25544a881eb02ae036c015894b01aa17ac7ef83511226252415180e70a4a024c25382a1129a044c00e409d8bca0042045c5cd0ac20f9c2c88745097a0172040c5790a01010e7ef847f12a500ae00881ff12a622446ed801106b611ec4a8401180560004045894f0102254c2eb801106a6252406a81830486041c702805f063e0b4c078875302ae186c313894d0df22a62015c94f0102254c2eb808b00220d4c4a480d5030600ac02f831f0ea63dcc3138e050df203c474a841d0c3609ac1698d468057041c040808b1986055c4a789530bae22440088353129203540218aef00563dcc0dc86f30cbe384c2d740438022020439688ed129e022c0bb8e8f0085020600881d70022022c1a9894901aa253c0c188cb0102384c33186670cf618a436387531c92017c17383230f4608b44a5824704c63ac448940818342201470f404392aa24946d3894c805703544a78a89013a254a008c105011602044a981891296253c06a89510bb6060c021841f0dee19ec01588cb0022099c13188ed1226039c04f401181160044083408192a211ec44840438116004401588cb129e25442ed80d50306020470280f11f9e055c08282f500861cd42d1861b083a0dac192894d078e1bca040c1050116004401588cb129e25442ed80d5030606244a5900f11da029448980e70102107437b867b013d020604583e101010296045801104c6041a04fc8910a4a092c11a81a1013d022e0b7894101aa022c10e8955129e060c0c281571d361be4313889100ca0294055408b929e03544a089531122022c12640a5812216ba04ec0d5129e060c1dc841912aa0f84112408b8122232c0eb816e8057254425480d50122253c0c1877f0f0200ac7c682190e4a02ec3798e59089605bc32f8683060e0272015c9510952035404881c3129e176c0c1877f0f0200ac02f810502de0c1c0458043083a36dc26086f31cb2112c32f8683013b36a4231846101330104033408b9f9e041c18e8e04805700ac4a880d5129e060c38e864707c225240b78081829a010e4a780a51a8e04dc70280f105ea186a015c2e7008600ac082404381aa1e043bf894f12a2010c1738187061a250400880390645010e04881831f1a086439280bb0de63964021844b08be0c4432f868300ce36a2015c33d01aa02444a78951030602047c682190176396401581b0810325444a780d5010214e404583e1044a0292045c4a90122176c0c1841d0a5a36dc2608e59146d02060b7830702ae035404882a5129e25442ed81830efe1e044a98e0501e2079c30d8913129a351c23d8a99022614b46db86f300fa00ac021808500ef038c1954067891601dc015806b0656183c3098d550c96022c350882e80232244037894f12a2176c02f80d503061dfc3c0808102ce02640138205187e02c40ab809d083a02b429686f3010e021404780930d06181c00887170d7e019c087894d01720fd44aa8ea3019e078c75c8f431245043e0c185db083a1bcc37283cb1c6616a42b384c108ee127a033c0671e1a128c26040b986fe033c24e8ebd03c6088c4aa409d840e253a040c06f00da254402f894f01aa03f405c80fd01fe253c4a885db00be03540c1877f0f02055c04080b102d2082401e812d024225346a3892304e62a64056852d0e3a15a40438085011e043c0aa4081810201bc4a8894f004e049401e809d020904960ab805f01aa049c092894d1a8e248c296871d0ad2024c46586e71292027c2d1836b1d0e21ca040c951129e0354192815f0412009c040825380fe00f2104c15701fa03fc4a789510bb6017c0b4803d025a04844a68209124505a64a780d5011a05a4296820787c202947258d4682bf03f4037806d00be02e605c808d0a5a0f840a6409982c2059c448895100be03544a78183020a0c7c04c815f030e081c2d1834f11960ac44368912840f055c2ed8325066225341e585610ad225546e9892281330c7c190810502c2059c448895100be03544a781830aea0434489886d119612dc2d1820701320c941998ddd129a10fc236833b04a638141c582891d76100a129c0d5030606ec7c688b70de60a2475d86e502ae38cc4aa42438bae03546928f72844b1ebc530407580ea1f9a10ec5091561083e276820e83b314146f340dd842e0372001c217000506a61838185809a39e2064cdbd019102ee05d8e06828f06a40c2814703b108661128e6880f30a940488078828f06040a341c18b6a0702109c0bd0e59016602c8cf48417016413641fd80b209c2065c0590195042602c810883cf016413241df80b208620ecc05903bd073602c8f9481eb016407a41af80b206ba0e2c059128d047e02c811e837f016447241a980b217ea0acc05902b1065e02c87c482fb01643dc414b80b21eca09ec0590f5104ce02c87b4826301643db412b80b21f52094c0590fb9045e02c87e0822301643ec410180b21f0a05fc0590f7d02be02c87e280e701643dd40699336045c499404f87be0f72026c0370426016444a8d67149201cc027804d017e3b5c6da819f087201a401e810103d604440578805025102be6da80ae822304040f580371ace0134034803d017e067c21c8db51dae) (q (ReplayFast.packedGroup 6 0x922050c00b1cbd027e0058812813b002c0614095801620da047c00b1239022600581b68103002c082407b8016234203ac00b135101be005890280d3002c4c5406187f6002c082816f0a2e0e2476b88ba8077002c18e4021801605ba00ac28f1209002e01080010042007c005804d143a0282005c021003e002c0508021003e002c19184c3098a005409a8a5108b23b3c00b803b0e5a058c4958150807736fc0108a510052005c00f800b06463b3c73c835b03ba12ec1318509007623c413f8eb711b22f2c76c814e8017077401082470022002c1ab8061042625ac10e827c80c3002c2618021003e258401080610e5a06a401d406186ae018401081a904c61da41398c5b0281002e010801f00c20d7c034800b03a101a60088021048e04ac05e896503ae01a44668b1317b501a60108213043a01ec47c40618042091c0ee801100c2098c133806906ae0d6c0f581911fd201340ab803b1cb6084400580db056e078434a889b123223d44b3867b03ae008c46640698042018413381dd00d20254455806f009a06144b5803b00ca0142037c061012a01a410e802103ba0044133890104c6246c1a989891156060412389a70e461a4c32f8fe11ac501a601081dd0022091c034406180420774008824700ea0d6c03080699f8604a2030c021048e0774008807506a60d6c04e806f053e060452c86990d26197c04a88ab0f221e4c4c480690102024c078808f0236017c7d680610eae055c097808503ae022446780b3169203a204ecfc31349020601081dd0022060403a835b048e176452c86990df601a4759899280d300840ee80110302091c52c86990df6176403a835b06a601bc28a84ed010207f42f1809506de2e0434986830d32060414f8989133624cc03480931e82022448080e704ba246a040c02103ba00440c0824714b201d42a580810232055a040c6930cbe01d41ad802103ba0044123841b120209740eb80ac80eb01bc01081dd0022091c25d804d030a055c06d809f013a0acc15f86990d2618a432f80a506ae06d403a889b025625bc4b2897112ce075c28a88cd09e21ba47098b490c9d01d603a817d08fe045a03ac04d00de008412381dd002206140ab809f013a036c15982bf014a06d41ab86990c52020405780750a9611fc453409d80de00840ee8011048e06140ab809f04f60d5c04e896a80eb00840ee8011030a055c06d8247009a0d7c03a82bf0d3218a405780a708fe2292053c02103ba00440c2815701b6091c15f86990c5201341af81b5163e21e405381d7074102be4578b1f131901d60da85a50bb2045c4b7898d132e24141ce80a7123d01be0ee801100de177c2ec82b30bca2692037c0750bca00840ee8011048e01d40f5815701b60afc34c862906b60d5c006829700de38ba040c98f163e22c203ac1d7004207740088247010206140c3811d00ea04a44998b910d26197c056825d12020a1c006407587860f8403a408183ae00840ee8011048e051c15f86930cbe020412e8fc3015b04a445589a5119e246c7f0847f13120d4c4b540958042077400882471f850206006815700420774008824704e61da414982ff01f501be45880af163e263a01dc21d0ed1008608382d3046607740a3804d002a13140088157004215642ab879b1b8e149c276806f00da00ec2598d3f012a394c1398769046e020204ac9a7038e266a010c2d302ae077400881d7009a0d4c119805f0042025410587390eba047c137898e812b00840ee801103ae013418f82d3046622dc12b8e95047e07cc13980ed04b602b44d2402183ba00440eb804d06a60c7c169823300be00841f080fb04e602e445b82571d2a025412d80ec81730774169805f0466013418f835303ae00841f080fb04e615fc18384bb0012113c16c86a30e2610a466f40218022008439c820a8043004445b82571d2a0a0413980ed1ca6008201dc5570f36371c01d8402812b02ec4cf402184b6269200ac095002a0d4c0104095803e00541a981dd030a025410e834706ae01340f0881e813b00447e188ab0252019404e4095800200541a981ed009a0d1c0f082128043013408340158042000400a8339086e067c009843d0172007c04a835f014205b4592874f02ee1cb204ac021000202540fd4015804200040fd801f002a29444ad40b9805e10dc19c836104a5008605c81fb066e00840eb8df3020e08cc169861d019e0634201851702f1033e563804d063e0b4c119819d03ba07643af8e95116d02ee2f188248173041c7a181dd009a0b4c18380b9001209cc25d8c7b176a3b7c66f40b983ba3d0c05c84c50c3a02ec06789d704ea22da067c04d060e0b4c1198b811486266458784bb190e33f470d8d0e81770b4c13940b98aae14446c840ad9ee2266472940a5934a25ac23f88aa813f1994711409d802204a404780911ac5023e4d287850251013e04780aa8077048c027400b832206d43834009845a041c5db8ce919aa31f40058ed713ae080c07c80091949002e66a804d03760c7c6718ceb0aae150404e8905041a3294005803b0292339204ecce919d6162c0dd8541176e080c27b87ab01f101f66ff86c90cd211ec48f81d31b1e234a021c03f00823ab2015c54110763b8a00ec0d708d61562008c09d12a200441ab8949003a02544a6401d803a2504015894b05d20354049889100ca) (ReplayFast.packedGroup 6 0x1a429081d300f6068c255822101c2346200ec0150bca007414c89ac803b005403a806302f600544c6891f0f2e024c0e988d30c82363c03e80d10cc6199c33d81430046021408a4005802a0014005889b08f625ba002c065002a0352001c06f10f2000c00288ed002a1e9a002c06f000a24142ee801d000604040c88fdf00720d4446d88fb10f2093c0f88e770f310016012806f004e1764002801d053e0abc08080030bca23f43b4815706a2089c71588fb11fe1a4c253856107ce085429d805c804f000c2f28906804b000c2f28907000a055c001801d00de147c2ec829f02020a5c71c86990d261dcc3ba86c706a223ec04984a70e4e230c02e8497092a02142af85610685007643c806f08fa23d2002c1eb00070404012809d00de1d34482847919f2095400e80050005007623d87ee800b0074480818300de0f846dd8e5910f1000e0018279031e179c0128255058a097c0b9824700de24040c1874d120a11e46d585a10b6a15b427685130e76069c01740038e9a24140018004803b00943a6890500de11ec4354003804a01bc00188f310d5000e12a801d012201bc3f7847d004e20343338d8f08f6201c482826100050076480818300de12a41f48e9b1c021c7426086f31cb2112c32f86830ec61d846d4846308c20104033818f060e07d418c8311062e17b413480390efa0074689402780de240437d8dbb07c2066c7b1856f1b550096073821d0062009c012403183360092013c7e91a51009603789011b761bfc34d802703a623b46c48795048e009469982d305290096480806f03a623b46c48dbb0dfe1a6c01280270f2a091c0188dc7050a05746c2403191da02d43c44027920201bc6dd86ff0d36009c0e988ed1b121e5410e8d33047203cc0b38dd2804f24040378dbb0dfe1a6c1238795004d00960e980311202009446e88ed0e72087402b4025806224040378dbb0dfe1a6c4808025100e395401340259cda095401288d6806324040378dbb0dfe1a6c0e988ed1b121ce437e8251120a08740188e55051639b43f74031920a087443d402f80de24040cb877b0ef2230401f8908804f074c47640038006041a012c78f11d900561348dac8013000c0264007869a249a001c307000600540188a1d00123b5c101800701f21a7c085802501f2113c428824102720e145ce8ba701822ee2012c00904063a5c65140158006116450e861d060e00bc018803304060584012806d05a6059c0ad823f167a15d40fb8e4315aa09fc0d68191045616cc49580cb004e03641c28e73006a24ec0068549002900d601a825b0a92160423d8094806b15242c087f501ae388a012c003143a0b4c0128dad058a063c26d803702c22c140b3810d0106020430e881480673b5c001403193ae000a017c00313ae000c01b8ed50a0e000c50e8167006e0584017818f160a020c6c981d300a636b422c8031045e245a018c0cb088d00be00180371daa116450e861d060e0b4c0b380251be203bc2978e4304fe378c07b80cb004e036401780611ce500be0588203107200341bf813f10ba0392012c8b71b36000a00accaf1d2e33ea003c009089e382c07c40038c3a000a002c0c310f5000e036803701c603f400080031e8617142df80cd03f2109a001c0e3005e10dc0198015011a0e3400082470232017c1838751000e000c0378879020211ec027890504d20042001c00106ba00dc0188003004a02c404b803b01cd000e000800303d21d34073400386ba27a40018004806300c413940038006162c06e8ba0804b24440128ded19760a7465b4025982e2e245f88abf1815001e071802f086e00cc003801580fe2432003c0e300020e343a8882d00660234123805f000e14e42a085450062004471280b8800f038c000838d0ea220b40ed838f07c2091c08c8307000e00c445e82730022360c168400781c600041c6875103b600bc21a803300aa10e41c780fd060e083c00a857f004a08741fa842711720e040e981cd067a00d410b8c17000e303a01ac00d15da0f5c637401581c600041c68751105a076c01784350066015421c838f01fa046401b8307006a091401e855503a622bc00a8c5d123e068c469403d80aa000402c88b903be154201ac5c3007a07a405980351d46105c168403d8e9a056c00a8537001a0e440ab80d3059d00ce017843900da0e341c7800101fe03f41ae8119060e00f406381e5159603141c884270b8608f40128529017637ac018841701ce076c416820f0a82005480280331751039e482887908f601ba071c11900da00dc2ab80e3045217147108435087206cc0b089051486039c7218da301d2063c3a584e7017503a60b08167071a2c143f684db03aa020a073c5b3004a18343a540e3819a009c08c838f071a059c0b084430106256c1c0855301e205940128426809f060471382b68087010c02740998016228c100826908f6260a03cc099039500fe2ed8a990df21c8431386f30d06197c37f811307ca060c0488079039636a4704871d1cb23b1c01f84610896019a06dc13108f6044206bc23b105103560fa80ce800f12246af80070e91002e005896c80b3002c02c40cb8016032a067c00b1159030e00582588063002c01840bd801606aa054c00b015102ee00580f48173002c0d740b380160712057c00b108d02b600583fe814f002c0df40a58016))) (q (ReplayFast.packedGroup 5 0x6e468a8c66801b007c19180030002080c0068059013a38f405d8787096a3e4c02d8ed508b2004c53b8304801b016400082030045001e000800705860b0400f8e3d04d2011400d879f001a39cc0b5400d8406058c1c74007813a000c00082031c7a1e1c006800f0a9e007c05d8ed508b20c8c2de8013034a001a007c4ed1b7e0004101880b001e007c6dc400f848e00440a380a50d2a19dc1018e731ba622e40f1821b013e239c23d80f2801b007c1c74003803e0c8c5bf81d3003e0c8c5bf81c31bea08f40e7846f00960004101800307c20c1c12380110e72003c10e800d1daa11640a280170ae60e147f6809b0ebd003610e898111be0034028400f803e0004101880b1b7e09fc4088051001a062c05e8162801b00340168aed03b620b4038802b0d3e2f247c38c888007007c1918b7f03a6007c191888304c6007c1918b7f038611bc02580010022007c1838203048e202c6df814704fe029434a8677071e000c101801f08b220042bf8ed5005213b4123800d043602dc281800d08b2111c2438025089e1d240078770804b2efc67e8c81027626e2001c287052602a2000c0010005008e4058080803b027412a8157004600940ad88ab005e1d34457817d04aa00c406784a9060e024445883e91d3600742608e010e3a1bcc24a8087008201ac32f860f1f160722018c17f019e12a418380310122118c33186670cf61bec3148e691d36382405585490a7a1dbc3b68885010a021c11a804300ed00c606785db09520a9405f81090296148401a86f30146017409985611e8601ca012c02311563844162825f004600bc12a8031027a00cc1f083e5004900ce3a688af0296148405785e7019e33bc379803304f201ca01acda5019d00ce06784a9054a01742ae85690b3603240994031858a097c123874d115e00bc04880330ece00c2019c0cf032a06643b281cb0ce608c2018c18f04aa179c162825f02e6091c3a688af005e033c254830700660f847008031098100ce067857f0c56060c3a688af0bce36ac2d0856d09da144c76681c10e762a0417382f71c9222ca018c0911b761c74379844b08e6197c34180791b51008e2f98ddf07c207ac0ab80150bca0d0445788b1004636b2017c09d0e9a21bc469847b00f500160058051015a001406d4027860e0282012c1591b55007674d86f50e361bcc34183e90ac60a443048eb91b8a000c0f184ed008d00160c983e104be00542f28247000a0d4400e88af1162008e12f80031102054c12f8003019e220429082a309e60a640e9888b10de008c0458f431151008e2ea85930e3e3b1a00ec00303260f8400e847b03260f8400e805f011e) (q (ReplayFast.packedGroup 2 0x41018007001b000c01040079c7a36fc04e85e5036a064440581030aea006404485eb056a03ac0b880a7037a09fc0ba4003801204640068269001a001c0018001003e0c8c16182c1040638f412f80450206006c3cf804903a600740078163026a29a40c5400f801e037c488821719ba06e45a1400f80a2) (ReplayFast.packedGroup 1 0x48107001200040038269004d00060038255001a001c00180010bca026400a800b040600140f7829908f61fda003c01f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20578 : (runProg 6 (evenMask 217) (s20578,get4 s20578 0) p20578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s20578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5090,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1287 u81 81),(R Z6067 u70 70),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2393 106),(R (R Z7078 u74 74) u85 85),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3322⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6310 u85 85),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u52 Z2668 52),(R (R Z7434 u85 85) u94 94),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3579⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z5555 u38 38) u102 102),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1814,(R Z6596 u118 118),Z1814,Z1814⟩,⟨Z2995,(R Z7696 u94 94),Z2995,Z2995⟩,Z3765⟩,⟨⟨(R u15 Z766 15),Z5786,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2135,Z6873,Z2135,Z2135⟩,Z3182,(R (R Z4519 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5126,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1316 82),(R (R Z6112 u74 74) u85 85),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u104 Z2494 104),(R Z7112 u74 74),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3378⟩,⟨⟨Z349,(R Z5275 u84 84),Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6416,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7488 u85 85) u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3633⟩,⟨⟨(R u79 Z656 79),Z5653,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1857 104),(R (R Z6682 u108 108) u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z3025 63),(R Z7762 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3829⟩,⟨⟨Z917,(R (R Z5810 u38 38) u102 102),Z917,Z917⟩,⟨Z2235,(R (R Z6936 u70 70) u85 85),Z2235,Z2235⟩,(R (R Z3228 u94 94) u118 118),Z4693⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5151,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1390,(R Z6139 u74 74),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R (R Z7135 u74 74) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3455⟩,⟨⟨(R u1 Z426 1),Z5425,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 Z1649 88),(R Z6495 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7603 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3680⟩,⟨⟨Z694,(R (R Z5708 u38 38) u102 102),Z694,Z694⟩,⟨Z1990,(R Z6730 u70 70),Z1990,Z1990⟩,(R u52 Z3085 52),Z3866⟩,⟨⟨(R Z1048 u22 22),Z5915,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2300,(R (R Z6983 u70 70) u94 94),Z2300,Z2300⟩,(R u127 Z3256 127),Z4808⟩⟩,⟨⟨⟨Z147,Z5188,Z147,Z147⟩,⟨Z1427,Z6248,Z1427,Z1427⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z7343 u94 94),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3538⟩,⟨⟨Z512,Z5522,Z512,Z512⟩,⟨(R (R Z1737 u38 38) u42 42),Z6548,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2947 113),(R Z7642 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3730⟩,⟨⟨(R u79 Z744 79),Z5751,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6812,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u63 Z3127 63),(R Z4197 u84 84)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6022 u118 118),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2348,(R (R (R Z7029 u70 70) u108 108) u118 118),Z2348,Z2348⟩,(R u127 Z3291 127),(R (R Z4874 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5103,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1292,(R Z6079 u70 70),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7096 u74 74) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3326⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5248 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1503,(R (R Z6330 u85 85) u108 108),Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R (R Z7443 u85 85) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3598⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z5572,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1820,Z6615,Z1820,Z1820⟩,⟨(R u106 Z3003 106),(R (R Z7723 u94 94) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3774⟩,⟨⟨(R u79 Z787 79),(R (R Z5792 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2179 106),(R (R Z6888 u70 70) u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3194,Z4576⟩⟩,⟨⟨⟨Z35,Z5134,Z35,Z35⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6122 u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u49 Z2510 49),(R Z7117 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5280 u38 38) u84 84) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6432 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2815 63),(R Z7578 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3641⟩,⟨⟨(R u79 Z660 79),Z5661,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),(R Z6688 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3050 127),(R (R Z7789 u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3837⟩,⟨⟨Z941,(R (R Z5814 u38 38) u102 102),Z941,Z941⟩,⟨(R Z2240 u108 108),(R (R Z6960 u70 70) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3238 63),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5155,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1395,(R (R Z6150 u74 74) u108 108),Z1395,Z1395⟩,⟨Z2541,(R (R Z7147 u74 74) u108 108),Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u65 Z449 65),Z5453,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6503 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2914 49),(R Z7621 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3688⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5717 u38 38) u102 102),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u104 Z2006 104),(R Z6738 u74 74),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u52 Z3091 52),Z3875⟩,⟨⟨(R Z1153 u24 24),Z5968,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R (R Z6991 u70 70) u94 94),Z2318,Z2318⟩,(R u127 Z3261 127),Z4833⟩⟩,⟨⟨⟨Z164,Z5192,Z164,Z164⟩,⟨(R u76 Z1439 76),Z6256,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2633 113),(R Z7372 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3543⟩,⟨⟨(R Z536 u12 12),Z5531,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1770,(R Z6562 u118 118),Z1770,Z1770⟩,⟨(R u113 Z2956 113),(R Z7650 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3739⟩,⟨⟨(R u79 Z748 79),(R (R Z5756 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6824 u108 108),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u63 Z3140 63),(R Z4240 u84 84)⟩,⟨⟨Z1254,Z6028,Z1254,Z1254⟩,⟨Z2364,(R (R Z7036 u70 70) u118 118),Z2364,Z2364⟩,(R u127 Z3295 127),Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5111,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1300,(R (R Z6094 u70 70) u118 118),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7101 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,Z6402,Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R (R Z7459 u85 85) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩,⟨⟨(R u15 Z621 15),Z5597,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u52 Z1828 52),(R Z6655 u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u106 Z3007 106),(R (R Z7732 u94 94) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3810⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5802 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2189,(R (R (R Z6896 u70 70) u74 74) u108 108),Z2189,Z2189⟩,Z3200,(R (R Z4605 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5138,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1363,(R (R Z6126 u74 74) u94 94),Z1363,Z1363⟩,⟨(R u49 Z2522 49),(R (R Z7122 u74 74) u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3413⟩,⟨⟨Z406,(R (R (R Z5284 u38 38) u84 84) u102 102),Z406,Z406⟩,⟨Z1618,Z6454,Z1618,Z1618⟩,⟨(R u127 Z2840 127),(R Z7584 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3647⟩,⟨⟨Z677,(R (R Z5674 u38 38) u102 102),Z677,Z677⟩,⟨Z1912,(R (R Z6713 u70 70) u74 74),Z1912,Z1912⟩,⟨(R u127 Z3061 127),(R Z7817 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3843⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5855,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2250,(R (R Z6969 u70 70) u118 118),Z2250,Z2250⟩,(R u127 Z3248 127),Z4764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5160 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,(R Z6156 u74 74),Z1401,Z1401⟩,⟨(R u49 Z2546 49),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3505⟩,⟨⟨Z465,(R (R Z5478 u38 38) u102 102),Z465,Z465⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6528 u94 94) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2927 49),(R Z7628 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3703⟩,⟨⟨(R u15 Z727 15),(R (R Z5722 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2061 104),(R Z6768 u94 94),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R (R Z3118 u108 108) u116 116),Z3881⟩,⟨⟨(R Z1181 u85 85),Z5991,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2328,(R Z7000 u70 70),Z2328,Z2328⟩,(R u63 Z3267 63),Z4854⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5222 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1455,(R Z6286 u118 118),Z1455,Z1455⟩,⟨(R Z2645 u116 116),(R Z7413 u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3560⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5539,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1789,Z6567,Z1789,Z1789⟩,⟨Z2976,(R (R Z7680 u108 108) u118 118),Z2976,Z2976⟩,Z3756⟩,⟨⟨(R u79 Z752 79),(R (R Z5760 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2104 u42 42),(R (R Z6834 u94 94) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3154 127),Z4364⟩,⟨⟨Z1260,(R Z6038 u70 70),Z1260,Z1260⟩,⟨(R u106 Z2375 106),(R (R Z7069 u74 74) u85 85),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3299 127),(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1309 u18 18),(R Z6100 u70 70),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2476 u40 40),(R Z7106 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3372⟩,⟨⟨(R u79 Z341 79),(R Z5267 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1519,Z6410,Z1519,Z1519⟩,⟨(R Z2775 u22 22),(R Z7478 u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),(R (R Z5608 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u52 Z1838 52),Z6672,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u106 Z3011 106),(R Z7754 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5806 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2205,(R Z6931 u70 70),Z2205,Z2205⟩,(R Z3224 u118 118),(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5146,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1370,(R Z6131 u74 74),Z1370,Z1370⟩,⟨(R u113 Z2527 113),(R (R Z7127 u74 74) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u1 Z415 1),(R Z5301 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1628 u24 24),(R Z6486 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2855,(R Z7592 u108 108),Z2855,Z2855⟩,Z3665⟩,⟨⟨Z688,(R (R Z5679 u38 38) u102 102),Z688,Z688⟩,⟨(R Z1920 u102 102),(R Z6721 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3071,Z3854⟩,⟨⟨(R u52 Z980 52),Z5868,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6976 u70 70),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R u127 Z3252 127),(R (R (R Z4775 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5164 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,(R Z6234 u85 85),Z1409,Z1409⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7172 u74 74) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3522⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z5510,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6536,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2935,(R Z7637 u94 94),Z2935,Z2935⟩,Z3725⟩,⟨⟨(R u15 Z739 15),Z5746,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2065 104),(R Z6792 u85 85),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R (R Z3122 u108 108) u116 116),Z3886⟩,⟨⟨(R u88 Z1217 88),Z5999,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2342,(R Z7015 u70 70),Z2342,Z2342⟩,(R u63 Z3271 63),Z4866⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1470,(R Z6298 u85 85),Z1470,Z1470⟩,⟨(R u52 Z2664 52),(R Z7422 u85 85),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3572⟩,⟨⟨(R u79 Z556 79),Z5550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,(R Z6583 u108 108),Z1799,Z1799⟩,⟨(R Z2989 u42 42),(R Z7691 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3761⟩,⟨⟨Z758,Z5779,Z758,Z758⟩,⟨(R u106 Z2110 106),Z6839,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3165 127),Z4397⟩,⟨⟨(R Z1282 u81 81),(R (R Z6058 u70 70) u94 94),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2384,(R (R Z7073 u74 74) u85 85),Z2384,Z2384⟩,Z3318,(R (R (R Z5064 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5093 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1288,(R Z6068 u70 70),Z1288,Z1288⟩,⟨(R Z2398 u102 102),(R (R (R Z7080 u74 74) u85 85) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3323⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z5245 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1496 u94 94),(R Z6311 u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 Z2670 52),(R (R Z7436 u85 85) u94 94),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3589⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R Z5556 u38 38) u102 102),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1815,Z6599,Z1815,Z1815⟩,⟨(R u106 Z2997 106),(R (R Z7700 u94 94) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3767⟩,⟨⟨(R u15 Z767 15),Z5788,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2167 106),(R (R Z6876 u108 108) u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3185,(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5127,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1318,(R Z6118 u74 74),Z1318,Z1318⟩,⟨(R u104 Z2495 104),(R (R Z7113 u74 74) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3380⟩,⟨⟨Z353,(R Z5276 u84 84),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6425,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2808 63),(R Z7567 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3635⟩,⟨⟨(R u79 Z657 79),(R (R Z5654 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6683 u108 108) u118 118),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u63 Z3030 63),(R Z7768 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3830⟩,⟨⟨Z922,(R (R Z5811 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2236 u108 108),(R (R (R Z6944 u70 70) u85 85) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3229 u94 94) u118 118),Z4716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5152,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1392,(R Z6140 u74 74),Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z7136 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨Z429,Z5431,Z429,Z429⟩,⟨(R u88 Z1650 88),(R Z6496 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7607 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3683⟩,⟨⟨Z695,Z5714,Z695,Z695⟩,⟨(R Z2001 u40 40),(R Z6735 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u52 Z3086 52),Z3868⟩,⟨⟨Z1129,(R Z5955 u70 70),Z1129,Z1129⟩,⟨Z2312,(R (R Z6986 u70 70) u94 94),Z2312,Z2312⟩,(R u127 Z3257 127),(R (R Z4817 u38 38) u102 102)⟩⟩,⟨⟨⟨Z153,Z5189,Z153,Z153⟩,⟨(R u76 Z1430 76),(R Z6250 u94 94),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2609 49),(R (R Z7348 u94 94) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3539⟩,⟨⟨(R u15 Z524 15),(R (R Z5523 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u106 Z1752 106),(R Z6551 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2952 113),Z7643,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3732⟩,⟨⟨(R u79 Z745 79),Z5752,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6813 u108 108),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u63 Z3128 63),(R Z4199 u84 84)⟩,⟨⟨Z1235,(R Z6023 u118 118),Z1235,Z1235⟩,⟨Z2351,(R (R Z7030 u70 70) u108 108),Z2351,Z2351⟩,(R u127 Z3292 127),(R (R Z4875 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5104,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1294,(R (R Z6082 u70 70) u108 108),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7097 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3327⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5249 u38 38) u84 84) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1504,(R Z6346 u85 85),Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R (R Z7448 u85 85) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3601⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z5585,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u52 Z1821 52),(R Z6623 u118 118),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z3004,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3004,Z3004⟩,Z3793⟩,⟨⟨(R u79 Z788 79),(R (R Z5793 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6889 u70 70) u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,Z3195,Z4584⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5135,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z6123 u74 74),Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R (R Z7118 u74 74) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3399⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5281 u38 38) u84 84) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6442 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2826 63),(R Z7580 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3642⟩,⟨⟨Z669,Z5662,Z669,Z669⟩,⟨(R Z1894 u38 38),(R Z6695 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3051 127),(R Z7796 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3840⟩,⟨⟨Z960,(R (R Z5815 u38 38) u102 102),Z960,Z960⟩,⟨Z2241,(R Z6961 u70 70),Z2241,Z2241⟩,(R u63 Z3239 63),Z4757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1396,(R (R Z6151 u74 74) u108 108),Z1396,Z1396⟩,⟨(R u52 (R u49 Z2542 49) 52),(R (R Z7161 u74 74) u118 118),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3465⟩,⟨⟨(R u65 Z450 65),(R (R Z5455 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6512 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),(R Z7623 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3697⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5719 u38 38) u102 102),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z2007 104),(R Z6739 u74 74),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3094,Z3878⟩,⟨⟨(R Z1154 u24 24),(R Z5970 u85 85),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R Z6992 u70 70),Z2319,Z2319⟩,(R u127 Z3263 127),(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5208 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1442 u84 84),Z6260,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2634 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5532,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1786,(R Z6563 u118 118),Z1786,Z1786⟩,⟨(R u113 Z2958 113),Z7651,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3742⟩,⟨⟨(R u79 Z749 79),(R (R Z5757 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z6829 u94 94),Z2083,Z2083⟩,(R u127 Z3151 127),(R Z4248 u84 84)⟩,⟨⟨Z1256,(R (R Z6030 u70 70) u74 74),Z1256,Z1256⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7055 u74 74),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3296 127),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1301,(R (R Z6095 u70 70) u118 118),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7102 u74 74) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3353⟩,⟨⟨(R u15 Z309 15),(R Z5262 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1512,(R Z6405 u94 94),Z1512,Z1512⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7460 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3614⟩,⟨⟨(R u15 Z622 15),(R (R Z5599 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u52 Z1832 52),(R Z6656 u108 108),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u106 Z3008 106),(R Z7736 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3813⟩,⟨⟨(R u79 Z794 79),(R (R Z5803 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2191,(R (R (R Z6899 u70 70) u74 74) u118 118),Z2191,Z2191⟩,Z3203,(R (R Z4607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5139 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1364,(R (R Z6127 u74 74) u94 94),Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3415⟩,⟨⟨(R u1 Z408 1),(R Z5286 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1619,Z6455,Z1619,Z1619⟩,⟨(R u127 Z2847 127),(R (R Z7586 u94 94) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3649⟩,⟨⟨Z679,(R (R Z5676 u38 38) u102 102),Z679,Z679⟩,⟨Z1913,(R (R Z6716 u70 70) u85 85),Z1913,Z1913⟩,⟨(R u127 Z3062 127),(R (R Z7835 u108 108) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3845⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5857,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2259,(R Z6970 u70 70),Z2259,Z2259⟩,(R u127 Z3249 127),(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5161 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1403,(R (R Z6163 u74 74) u118 118),Z1403,Z1403⟩,⟨(R u49 Z2547 49),(R (R Z7166 u74 74) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3506⟩,⟨⟨Z476,(R (R Z5479 u38 38) u102 102),Z476,Z476⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6531 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2929 49),(R Z7632 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3706⟩,⟨⟨(R u15 Z731 15),(R (R Z5723 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2062 104),(R (R Z6782 u85 85) u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z3119 u116 116),Z3883⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5992,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2329,(R (R Z7004 u70 70) u108 108),Z2329,Z2329⟩,(R u63 Z3268 63),Z4855⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5223 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1456,Z6290,Z1456,Z1456⟩,⟨(R u52 Z2652 52),(R Z7415 u85 85),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3561⟩,⟨⟨(R u79 Z550 79),Z5541,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1791,Z6568,Z1791,Z1791⟩,⟨Z2978,(R Z7687 u118 118),Z2978,Z2978⟩,Z3758⟩,⟨⟨(R u79 Z753 79),Z5762,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2105 u42 42),(R Z6835 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3162 127),(R (R Z4385 u38 38) u102 102)⟩,⟨⟨Z1262,(R (R Z6042 u70 70) u85 85),Z1262,Z1262⟩,⟨Z2378,(R (R Z7070 u74 74) u85 85),Z2378,Z2378⟩,(R u127 Z3300 127),(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5117,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1310 u18 18),(R Z6106 u74 74),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2477,(R (R Z7107 u74 74) u94 94),Z2477,Z2477⟩,Z3373⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5268 u38 38) u84 84) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1526 u22 22),Z6411,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7481 u85 85) u108 108) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3619⟩,⟨⟨(R u79 Z646 79),(R (R Z5621 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1845 104),(R Z6674 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3013,(R Z7757 u118 118),Z3013,Z3013⟩,Z3823⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R (R Z5807 u38 38) u102 102),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2212,(R (R Z6933 u70 70) u85 85),Z2212,Z2212⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5147,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1371,(R Z6132 u74 74),Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R Z7128 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3427⟩,⟨⟨(R u1 Z420 1),(R Z5307 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1629,(R Z6487 u118 118),Z1629,Z1629⟩,⟨Z2859,(R Z7595 u118 118),Z2859,Z2859⟩,Z3666⟩,⟨⟨Z689,Z5704,Z689,Z689⟩,⟨(R Z1922 u102 102),(R Z6722 u70 70),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u52 Z3073 52),Z3860⟩,⟨⟨(R u52 Z990 52),Z5869,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z2267 u12 12),(R (R Z6977 u70 70) u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u127 Z3253 127),(R Z4779 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5181,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z6242,Z1412,Z1412⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7296 u85 85) u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3524⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z5512 u38 38) u102 102),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6539,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2940 113),(R (R Z7638 u94 94) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3726⟩,⟨⟨(R u15 Z741 15),Z5747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2073 104),(R Z6807 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R Z3123 u108 108) u116 116),Z4044⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6007,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2344,(R (R Z7022 u70 70) u108 108),Z2344,Z2344⟩,(R u63 Z3272 63),(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5234 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1471,(R Z6302 u85 85),Z1471,Z1471⟩,⟨(R u52 Z2665 52),(R (R Z7423 u85 85) u94 94),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3575⟩,⟨⟨(R u79 Z557 79),(R (R Z5551 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,(R Z6584 u108 108),Z1808,Z1808⟩,⟨(R Z2990 u42 42),(R (R Z7692 u94 94) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3762⟩,⟨⟨(R u15 Z760 15),Z5781,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2112 106),(R Z6843 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3166 127),Z4399⟩,⟨⟨(R Z1283 u81 81),(R (R Z6060 u70 70) u94 94),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 Z2386 106),(R (R Z7074 u74 74) u85 85),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3319,(R Z5070 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5101,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1289,(R Z6071 u70 70),Z1289,Z1289⟩,⟨Z2401,(R (R Z7081 u74 74) u85 85),Z2401,Z2401⟩,Z3324⟩,⟨⟨Z249,(R Z5246 u84 84),Z249,Z249⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6314 u85 85),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u52 Z2671 52),(R (R (R Z7439 u85 85) u94 94) u108 108),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3591⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z5557 u38 38) u102 102),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1817,Z6600,Z1817,Z1817⟩,⟨Z2998,(R Z7704 u94 94),Z2998,Z2998⟩,Z3771⟩,⟨⟨(R u15 Z768 15),(R (R Z5790 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2168 106),(R Z6883 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3188,(R (R Z4556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5128,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1323 82),(R Z6119 u74 74),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2503 u108 108),(R Z7114 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3392⟩,⟨⟨Z354,(R (R (R Z5277 u38 38) u84 84) u102 102),Z354,Z354⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6427,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2811 63),Z7568,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3637⟩,⟨⟨(R u79 Z658 79),Z5659,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R Z6686 u108 108),Z1871,Z1871⟩,⟨(R u63 Z3037 63),(R Z7771 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3831⟩,⟨⟨Z936,(R (R Z5812 u38 38) u102 102),Z936,Z936⟩,⟨(R Z2237 u108 108),(R (R Z6945 u70 70) u85 85),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3234 63),Z4724⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5153,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1393,(R Z6147 u74 74),Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R (R Z7140 u74 74) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨(R u65 Z446 65),Z5443,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1655 u94 94),(R Z6498 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7610 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3684⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z5715,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R Z2002 u40 40),(R Z6736 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u52 Z3088 52),Z3873⟩,⟨⟨Z1141,(R Z5959 u74 74),Z1141,Z1141⟩,⟨Z2313,(R (R (R Z6987 u70 70) u94 94) u108 108),Z2313,Z2313⟩,(R u127 Z3258 127),Z4820⟩⟩,⟨⟨⟨Z160,Z5190,Z160,Z160⟩,⟨(R u76 Z1432 76),Z6254,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2610 49),(R (R Z7351 u94 94) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3540⟩,⟨⟨(R u15 Z525 15),Z5528,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1761 u102 102),(R Z6552 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2953 113),Z7646,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3733⟩,⟨⟨(R u79 Z746 79),(R (R Z5753 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6816 u118 118),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u63 Z3137 63),(R Z4201 u84 84)⟩,⟨⟨Z1236,Z6026,Z1236,Z1236⟩,⟨Z2352,(R (R Z7032 u70 70) u118 118),Z2352,Z2352⟩,(R u127 Z3293 127),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5105,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1295,(R (R Z6083 u70 70) u108 108),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7098 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3328⟩,⟨⟨Z300,(R Z5257 u84 84),Z300,Z300⟩,⟨Z1506,(R Z6347 u85 85),Z1506,Z1506⟩,⟨(R u49 Z2719 49),(R (R Z7451 u85 85) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3603⟩,⟨⟨Z618,Z5587,Z618,Z618⟩,⟨(R u52 Z1826 52),Z6627,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u106 Z3005 106),(R (R Z7726 u94 94) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3794⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5794 u38 38) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R (R Z6890 u70 70) u74 74) u94 94),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,Z3196,(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5136,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1343,(R Z6124 u74 74),Z1343,Z1343⟩,⟨(R u49 Z2515 49),(R (R Z7119 u74 74) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3408⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5282 u38 38) u84 84) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6448,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2834 127),(R Z7582 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3644⟩,⟨⟨Z671,(R (R Z5663 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1896 u38 38),(R Z6711 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3056 127),(R Z7803 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3841⟩,⟨⟨Z961,(R (R Z5816 u38 38) u102 102),Z961,Z961⟩,⟨Z2247,(R Z6962 u70 70),Z2247,Z2247⟩,(R u63 Z3245 63),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5157 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1398,(R (R Z6152 u74 74) u108 108),Z1398,Z1398⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z7162 u74 74),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3467⟩,⟨⟨(R u65 Z452 65),(R (R Z5464 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6514 u94 94) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),(R (R Z7625 u108 108) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3699⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R (R Z5720 u38 38) u102 102),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u104 Z2009 104),(R Z6744 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3101,Z3879⟩,⟨⟨(R u88 Z1161 88),(R Z5985 u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2326,(R (R Z6996 u70 70) u108 108),Z2326,Z2326⟩,(R u63 Z3265 63),Z4844⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5210 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1447,Z6272,Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R Z7397 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5533 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1787,(R Z6564 u118 118),Z1787,Z1787⟩,⟨Z2965,(R Z7655 u108 108),Z2965,Z2965⟩,Z3745⟩,⟨⟨(R u79 Z750 79),(R (R Z5758 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2099,(R Z6830 u94 94),Z2099,Z2099⟩,(R u127 Z3152 127),(R Z4249 u84 84)⟩,⟨⟨Z1257,(R (R Z6031 u70 70) u74 74),Z1257,Z1257⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7056 u74 74),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3297 127),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5114,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1304,(R Z6098 u70 70),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7103 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨(R u15 Z320 15),(R Z5265 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1513,(R Z6407 u94 94),Z1513,Z1513⟩,⟨Z2755,(R (R Z7466 u85 85) u118 118),Z2755,Z2755⟩,Z3616⟩,⟨⟨(R u15 Z630 15),Z5606,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1833,Z6659,Z1833,Z1833⟩,⟨Z3009,(R Z7743 u108 108),Z3009,Z3009⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5804 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2198,(R (R Z6900 u70 70) u74 74),Z2198,Z2198⟩,Z3209,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5144,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R (R Z6128 u74 74) u94 94),Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R (R Z7124 u74 74) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u1 Z411 1),(R Z5290 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1622,Z6460,Z1622,Z1622⟩,⟨(R u127 Z2850 127),(R Z7587 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3651⟩,⟨⟨Z682,(R (R Z5677 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1918 u102 102),(R Z6718 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3063 127),(R Z7842 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3847⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5860,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2263 u42 42),(R (R Z6971 u70 70) u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3250 127),(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5162 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1405,(R (R Z6164 u74 74) u118 118),Z1405,Z1405⟩,⟨(R u49 Z2549 49),(R (R Z7168 u74 74) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R Z480 u12 12),Z5484,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6532 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2930 49),(R Z7633 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3719⟩,⟨⟨(R u15 Z732 15),(R (R Z5724 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2063 104),(R Z6783 u85 85),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R Z3120 u108 108),Z3884⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5995,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2330,(R Z7008 u70 70),Z2330,Z2330⟩,(R u63 Z3269 63),(R (R Z4859 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5224 u84 84),Z194,Z194⟩,⟨Z1464,Z6291,Z1464,Z1464⟩,⟨(R u52 Z2654 52),(R (R Z7418 u85 85) u108 108),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3563⟩,⟨⟨(R u79 Z551 79),(R (R Z5542 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,Z6579,Z1796,Z1796⟩,⟨Z2987,(R Z7688 u94 94),Z2987,Z2987⟩,Z3759⟩,⟨⟨(R u79 Z754 79),Z5774,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2107 u42 42),(R (R Z6837 u94 94) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3163 127),(R (R Z4387 u38 38) u102 102)⟩,⟨⟨Z1264,(R Z6050 u70 70),Z1264,Z1264⟩,⟨(R u106 Z2380 106),(R (R (R Z7071 u74 74) u85 85) u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3316,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5118 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1312 u18 18),(R Z6108 u74 74),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R Z2478 u40 40),(R Z7108 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3375⟩,⟨⟨(R u79 Z344 79),(R Z5271 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1553,Z6412,Z1553,Z1553⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7482 u85 85) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3620⟩,⟨⟨(R u79 Z647 79),(R (R Z5622 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1848,(R Z6675 u108 108),Z1848,Z1848⟩,⟨Z3018,(R Z7759 u108 108),Z3018,Z3018⟩,Z3826⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R Z5808 u38 38) u102 102),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2214,(R (R Z6934 u70 70) u85 85),Z2214,Z2214⟩,(R Z3226 u94 94),Z4680⟩⟩,⟨⟨⟨Z88,(R (R Z5148 u38 38) u102 102),Z88,Z88⟩,⟨Z1376,(R Z6135 u74 74),Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z7129 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨(R u1 Z421 1),(R Z5308 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1630 u24 24),Z6491,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u52 Z2860 52),Z7596,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3668⟩,⟨⟨Z690,Z5706,Z690,Z690⟩,⟨Z1977,(R Z6727 u70 70),Z1977,Z1977⟩,(R u52 Z3079 52),Z3861⟩,⟨⟨(R Z1045 u22 22),Z5871,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6978 u70 70),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,(R u127 Z3254 127),(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5185,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1423 76),Z6244,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2594,(R Z7321 u94 94),Z2594,Z2594⟩,Z3525⟩,⟨⟨(R Z484 u42 42),Z5520,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1735 u38 38),Z6546,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7639 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3727⟩,⟨⟨(R u79 Z742 79),Z5749,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2074 104),Z6808,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3124,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6011 u108 108),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2345,(R Z7026 u70 70),Z2345,Z2345⟩,(R u63 Z3273 63),(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5235 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1492,(R (R Z6306 u85 85) u94 94),Z1492,Z1492⟩,⟨(R u52 Z2666 52),(R Z7424 u85 85),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3577⟩,⟨⟨(R u76 Z599 76),(R (R Z5553 u38 38) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1812,Z6587,Z1812,Z1812⟩,⟨(R Z2991 u42 42),(R Z7693 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3763⟩,⟨⟨(R u15 Z761 15),Z5783,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2115 106),Z6847,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3175,Z4464⟩,⟨⟨(R Z1285 u81 81),(R Z6062 u70 70),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2387 106),(R (R Z7076 u74 74) u85 85),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3320,(R Z5071 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5102,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1291,(R Z6078 u70 70),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7095 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325⟩,⟨⟨Z258,(R Z5247 u84 84),Z258,Z258⟩,⟨Z1501,(R Z6316 u85 85),Z1501,Z1501⟩,⟨Z2700,(R (R Z7440 u85 85) u94 94),Z2700,Z2700⟩,Z3595⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z5558 u38 38) u102 102),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1818,(R Z6611 u108 108),Z1818,Z1818⟩,⟨(R u106 Z3001 106),(R (R Z7707 u94 94) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3773⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5791 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u106 Z2170 106),(R (R (R Z6886 u70 70) u74 74) u85 85),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3190,Z4568⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5129 u38 38) u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1329 82),(R Z6120 u74 74),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u49 Z2509 49),(R (R Z7116 u74 74) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨Z364,(R (R (R Z5279 u38 38) u84 84) u102 102),Z364,Z364⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6430 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2814 63),Z7577,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3639⟩,⟨⟨(R u79 Z659 79),Z5660,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),(R Z6687 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3049 127),(R Z7787 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3832⟩,⟨⟨Z937,(R (R Z5813 u38 38) u102 102),Z937,Z937⟩,⟨(R Z2238 u108 108),(R Z6959 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3235 63),Z4732⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5154,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1394,(R Z6148 u74 74),Z1394,Z1394⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7144 u74 74),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3462⟩,⟨⟨(R u65 Z447 65),(R (R Z5445 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6500 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2912,(R Z7618 u108 108),Z2912,Z2912⟩,Z3686⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5716,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u104 Z2004 104),(R (R Z6737 u74 74) u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u52 Z3089 52),Z3874⟩,⟨⟨Z1142,(R Z5960 u74 74),Z1142,Z1142⟩,⟨Z2317,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2317,Z2317⟩,(R u127 Z3259 127),Z4821⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5191,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1436 76),Z6255,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2632 113),(R Z7352 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨(R u15 Z531 15),Z5529,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z6555,Z1765,Z1765⟩,⟨(R u113 Z2955 113),(R Z7647 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3735⟩,⟨⟨(R u79 Z747 79),(R (R Z5755 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2081 104),Z6817,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u63 Z3138 63),(R (R (R Z4219 u38 38) u84 84) u102 102)⟩,⟨⟨Z1242,Z6027,Z1242,Z1242⟩,⟨Z2358,(R Z7033 u70 70),Z2358,Z2358⟩,(R u127 Z3294 127),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5106 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1298,(R Z6087 u70 70),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7099 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3351⟩,⟨⟨(R u15 Z305 15),(R Z5258 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1507,(R Z6348 u85 85),Z1507,Z1507⟩,⟨(R u113 Z2738 113),(R Z7452 u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3604⟩,⟨⟨(R u15 Z619 15),(R (R Z5589 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1827,(R Z6654 u108 108),Z1827,Z1827⟩,⟨Z3006,(R (R Z7728 u94 94) u118 118),Z3006,Z3006⟩,Z3799⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5795 u38 38) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z6893 u70 70) u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,Z3197,(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5137,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,(R (R Z6125 u74 74) u94 94),Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R (R Z7120 u74 74) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3412⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1606,(R Z6452 u94 94),Z1606,Z1606⟩,⟨(R u127 Z2837 127),(R (R Z7583 u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3645⟩,⟨⟨Z676,Z5671,Z676,Z676⟩,⟨Z1911,(R Z6712 u118 118),Z1911,Z1911⟩,⟨(R u127 Z3057 127),(R Z7811 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3842⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5853,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2248,(R (R Z6966 u70 70) u108 108),Z2248,Z2248⟩,(R u63 Z3247 63),Z4763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5159 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1399,(R Z6155 u74 74),Z1399,Z1399⟩,⟨(R u52 (R u49 Z2544 49) 52),(R (R Z7163 u74 74) u108 108),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3498⟩,⟨⟨(R Z455 u74 74),(R (R Z5477 u38 38) u102 102),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6526 u94 94) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2926 49),(R Z7626 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3701⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R Z5721 u38 38) u102 102),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z2029,(R Z6747 u74 74),Z2029,Z2029⟩,Z3110,Z3880⟩,⟨⟨(R u88 Z1162 88),(R Z5986 u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2327,(R (R Z6999 u70 70) u118 118),Z2327,Z2327⟩,(R u63 Z3266 63),(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1452,(R Z6276 u108 108),Z1452,Z1452⟩,⟨(R u113 Z2636 113),(R (R Z7412 u85 85) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5538,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1788,Z6566,Z1788,Z1788⟩,⟨Z2969,(R Z7662 u108 108),Z2969,Z2969⟩,Z3746⟩,⟨⟨(R u79 Z751 79),(R (R Z5759 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2102,(R Z6833 u94 94),Z2102,Z2102⟩,(R u127 Z3153 127),(R Z4251 u84 84)⟩,⟨⟨Z1259,(R (R Z6032 u70 70) u74 74),Z1259,Z1259⟩,⟨(R Z2371 u42 42),(R (R Z7057 u74 74) u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u127 Z3298 127),(R Z5059 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5115,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R Z6099 u70 70),Z1307,Z1307⟩,⟨Z2454,(R (R Z7105 u74 74) u118 118),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u79 Z340 79),(R Z5266 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1516,(R Z6408 u94 94),Z1516,Z1516⟩,⟨Z2764,(R Z7467 u85 85),Z2764,Z2764⟩,Z3617⟩,⟨⟨(R u15 Z634 15),Z5607,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u52 Z1834 52),(R Z6667 u118 118),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u106 Z3010 106),(R Z7746 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5805 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2204,(R (R Z6921 u70 70) u94 94),Z2204,Z2204⟩,Z3215,(R (R Z4613 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5145,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1369,(R Z6130 u74 74),Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R (R (R Z7126 u74 74) u94 94) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R u1 Z414 1),(R Z5299 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1627 u24 24),(R Z6475 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2852 127),Z7589,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3661⟩,⟨⟨Z683,(R (R Z5678 u38 38) u102 102),Z683,Z683⟩,⟨(R Z1919 u102 102),(R (R Z6720 u70 70) u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3068,(R (R Z7848 u108 108) u118 118),Z3068,Z3068⟩,Z3848⟩,⟨⟨(R u52 Z979 52),Z5864,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6972 u70 70),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,(R u127 Z3251 127),(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5163 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,(R Z6168 u74 74),Z1407,Z1407⟩,⟨(R u113 Z2575 113),(R Z7169 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3521⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5509,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1712,Z6535,Z1712,Z1712⟩,⟨(R u49 Z2932 49),(R Z7634 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3722⟩,⟨⟨(R u15 Z735 15),Z5743,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2064 104),(R (R Z6791 u85 85) u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R Z3121 u108 108) u116 116),Z3885⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5996,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2339,(R (R Z7014 u70 70) u118 118),Z2339,Z2339⟩,(R u63 Z3270 63),Z4863⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5225 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1465,Z6292,Z1465,Z1465⟩,⟨(R u52 Z2660 52),(R (R Z7421 u85 85) u118 118),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3566⟩,⟨⟨(R u79 Z555 79),Z5547,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1797,Z6580,Z1797,Z1797⟩,⟨(R Z2988 u42 42),(R Z7689 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3760⟩,⟨⟨(R u79 Z757 79),Z5776,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2108 u42 42),(R Z6838 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3164 127),(R (R Z4388 u38 38) u102 102)⟩,⟨⟨Z1265,(R Z6054 u70 70),Z1265,Z1265⟩,⟨(R u106 Z2381 106),(R (R Z7072 u74 74) u85 85),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3317,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5125,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1313 u18 18),(R (R Z6110 u74 74) u85 85),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2479 u40 40),(R Z7109 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3376⟩,⟨⟨(R u79 Z346 79),(R Z5273 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6414,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7485 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),(R (R Z5623 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1851 104),(R (R Z6681 u108 108) u118 118),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z3024 63),(R (R Z7761 u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3827⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5809 u38 38) u102 102),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2231,(R (R (R Z6935 u70 70) u85 85) u94 94),Z2231,Z2231⟩,(R (R Z3227 u94 94) u118 118),Z4688⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5149,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1388,(R Z6136 u74 74),Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u1 Z423 1),(R Z5310 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1631 u24 24),(R Z6494 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u52 Z2870 52),Z7599,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3670⟩,⟨⟨Z691,Z5707,Z691,Z691⟩,⟨Z1989,(R (R Z6729 u70 70) u118 118),Z1989,Z1989⟩,(R u52 Z3082 52),Z3864⟩,⟨⟨(R Z1046 u22 22),(R Z5882 u74 74),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,(R (R Z6982 u70 70) u94 94),Z2295,Z2295⟩,(R u127 Z3255 127),(R Z4783 u84 84)⟩⟩,⟨⟨⟨Z141,Z5187,Z141,Z141⟩,⟨(R u76 Z1426 76),Z6246,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z7332 u94 94),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3536⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5521,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1736 u42 42),Z6547,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2946 113),(R (R Z7641 u94 94) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3729⟩,⟨⟨(R u79 Z743 79),Z5750,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6809,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u63 Z3125 63),Z4184⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6015,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2347,(R (R Z7027 u70 70) u108 108),Z2347,Z2347⟩,(R u63 Z3274 63),(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5236 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6308 u85 85) u94 94),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u52 Z2667 52),(R (R Z7429 u85 85) u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3578⟩,⟨⟨(R u76 Z608 76),(R (R Z5554 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1813,(R Z6595 u118 118),Z1813,Z1813⟩,⟨(R u106 Z2994 106),(R (R Z7695 u94 94) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3764⟩,⟨⟨(R u15 Z762 15),Z5784,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2116 106),(R Z6851 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3177,(R (R Z4517 u38 38) u102 102)⟩,⟨⟨(R Z1286 u81 81),(R Z6063 u70 70),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2390,(R (R (R Z7077 u74 74) u85 85) u108 108),Z2390,Z2390⟩,Z3321,(R Z5072 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20578 ok20578)
