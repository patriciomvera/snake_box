import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 7305739390291907379208) (lf 57349)) (node (lf 1315106070263562244) (lf 927820693310373904) (lf 1044936275868319800) (lf 1315106070263562244)) (node (lf 127556839325832) (lf 1080987063388209192) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 1098953083654496264) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 3408241) (lf 882806686598234132) (lf 684626317392527492)) (node (lf 1966254) (lf 837753097467297816) (lf 115454627168336) (lf 1966254)) (node (lf 16309248211) (lf 123153356161068) (lf 16309248211) (lf 16309248211)) (node (lf 139104664461493) (lf 1098983323579875366) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 113260637044776) (lf 846767995316830246) (lf 12013723795)) (node (lf 31339772813337) (lf 1134990677303558168) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 1080973874214862906) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 107758515519556) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237069845) (lf 123156241842240) (lf 1044928579018293290) (lf 51129237069845)) (node (lf 68723570745373) (lf 9298239962830412316700) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 8855446074954330406990) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 122609640079442) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3457359) (lf 846751503984590856) (lf 1204363)) (node (lf 1035927981061849222) (lf 1008885487811166224) (lf 1044938474622943292) (lf 1035927981061849222)) (node (lf 5436432453) (lf 963869282075574316) (lf 5436432453) (lf 5436432453)) (node (lf 16040911023) (lf 111057050353684) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3187075) (lf 103361341259796) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 900818891721572376) (lf 1044956067077619804) (lf 6863008549520194945170)) (node (lf 48934106587207) (lf 6863008549512073887796) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 1004411580500721714) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691192343) (lf 13423370284) (lf 91266713518118) (lf 3691192343)) (node (lf 66524816023577) (lf 927827290380140572) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 13422755904) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 1098986069003329604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 13423108216) (lf 9002893911361545863218) (lf 270359)) (node (lf 516143) (lf 1008901980485435432) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 8855446081551400173658) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 134153237332056) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 74772696924168) (lf 2617319431)) (node (lf 10994520702001000833034) (lf 8855401004873196158992) (lf 8560199085085080240196) (lf 10994520702001000833034)) (node (lf 44535523106831) (lf 1080966172666970156) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255348851) (lf 7248535572) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 89620398538776) (lf 7248478228) (lf 5301723147)) (node (lf 64325524299797) (lf 927825091357048856) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 927840487338524724) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 101161445752888) (lf 8255135803) (lf 8255135803))) (node (node (lf 31338296188949) (lf 981880387217866798) (lf 828755795293700138) (lf 31338296188949)) (node (lf 103916399648939) (lf 837755300651417628) (lf 103916399648939) (lf 103916399648939)) (node (lf 70925010280529) (lf 131949449314368) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105473) (lf 1099000917913403462) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 846777890921480248) (lf 1826971)) (node (lf 1728707) (lf 102258876825640) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 122609640030271) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391789) (lf 846751500763037704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666164743) (lf 3162467) (lf 846767993437601812) (lf 22541666164743)) (node (lf 7315365933) (lf 9297861658262689251352) (lf 990900776921169990) (lf 7315365933)) (node (lf 62128917192783) (lf 13422755884) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 891817740720455718) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784712) (lf 89620667170844) (lf 801731998506172454) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 8855364980474223640600) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 8043708257722201391158) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329366077) (lf 103360469008444) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378251) (lf 1008906383028650038) (lf 8560172049193664806954) (lf 1946378251)) (node (lf 35738222026781) (lf 8265069172313467502620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 119860190183514) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 122609640030288) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 702640709391581200) (lf 909828285704781880) (lf 6509830161)) (node (lf 118210990497927) (lf 131954818023464) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1004411577682149384) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 6936741458422261956616) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 8117396129536604045320) (lf 155655)) (node (lf 30239724199943) (lf 1134986279256424464) (lf 882808886426894396) (lf 30239724199943)) (node (lf 58829979639883) (lf 1135039055815114792) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 122606955347988) (lf 7584210991) (lf 7584210991))) (node (node (lf 900803498022609028) (lf 3539313) (lf 945857082320945172) (lf 900803498022609028)) (node (lf 1466419) (lf 963853888912719896) (lf 127550328864848) (lf 1466419)) (node (lf 8929206034056095482002) (lf 138546787581996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 909820589593149482) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 123156241842216) (lf 7453367402570055188518) (lf 14161436819)) (node (lf 66524816023607) (lf 109961632088092) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 9298086856935755857978) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1004418178778546244) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020239958042) (lf 138549404860480) (lf 990885383758381098) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 100059182366760) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 9298239990318203011150) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1044957723190165586) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3244369) (lf 882780299661443080) (lf 1089541)) (node (lf 7046766631) (lf 981894679593959440) (lf 1044938474623008828) (lf 7046766631)) (node (lf 7315480645) (lf 1135006070465789996) (lf 7315480645) (lf 7315480645)) (node (lf 62129856913489) (lf 14965932052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537279621) (lf 3441021) (lf 107759387836436) (lf 10537279621)) (node (lf 8929061901273685835922) (lf 8855247886883911794712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103366625961301253300994070) (lf 837768491032854580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66527500640313) (lf 105015306551346) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893319) (lf 119857706909740) (lf 1044926379995103270) (lf 10268893319)) (node (lf 101717040857240) (lf 1080949679992438812) (lf 101717040857240) (lf 101717040857240)) (node (lf 794719) (lf 1008919572671742016) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 122608834707526) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1008919577168183374) (lf 97862441107506) (lf 221199)) (node (lf 11806208975238779568160) (lf 109963242799144) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 1080987063925211232) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1044957723861254236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 1098953083654373384) (lf 4765048839)) (node (lf 102816082649227) (lf 1008885489422041104) (lf 990899676335702084) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 113254932676652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332435) (lf 134155384815636) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 109964250251288) (lf 1099005860212703252) (lf 9731956875)) (node (lf 134702859460787) (lf 83570937298968) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549304248956297302) (lf 8855446060660679245876) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980598971) (lf 105015709204536) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846089) (lf 98966985769012) (lf 828755797172748330) (lf 48932092846089)) (node (lf 138001394393259) (lf 963856087936139292) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471083827036192) (lf 981897981886939214) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067521) (lf 111057050468426) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 123158389522528) (lf 9002857885863061717048) (lf 1564815)) (node (lf 13490495621) (lf 1135009369000722472) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040680) (lf 122604673466376) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457327) (lf 1098953083653881864) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 828755793682972692) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 83567179005976) (lf 990902974870585418) (lf 61026049777679)) (node (lf 6510223377) (lf 1080977167783411756) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867061) (lf 122606687223846) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389081661512728584) (lf 981874339434151964) (lf 7231952430489609371686) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 8265105198911463276568) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 1008906380142968886) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 103360469073980) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 927843788759089210) (lf 891806190077001770) (lf 10537361555)) (node (lf 33539064438813) (lf 8043744272225569259548) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 1135030264822464608) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 120952655151184) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 819734300642836496) (lf 990893079265935416) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 1008919572671741992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 945860934235734024) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 765686708812726280) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7231970428395444469768) (lf 1138821)) (node (lf 10847144907794660253702) (lf 810727105817378832) (lf 882808888305942588) (lf 10847144907794660253702)) (node (lf 120410416439435) (lf 109962840096812) (lf 120410416439435) (lf 120410416439435)) (node (lf 110620845065368920025317422) (lf 122607894986772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885902347) (lf 3309941) (lf 101162317971476) (lf 2885902347)) (node (lf 11289920813158069854226) (lf 83570937135128) (lf 120953527566416) (lf 11289920813158069854226)) (node (lf 16443482309) (lf 1135002771931004974) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 990896932791222314) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 95668450738220) (lf 882796793678037030) (lf 29138736029701)) (node (lf 35737953542185) (lf 1080949679992406044) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 9298140900131284402234) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 990899682979577924) (lf 1056879) (lf 1056879))) (node (node (lf 14832345243) (lf 113263121031246) (lf 828760193877082162) (lf 14832345243)) (node (lf 1135011022429913244) (lf 113254932512808) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 958565) (lf 981902374564741206) (lf 958565) (lf 958565)) (node (lf 3490073) (lf 120959097602136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 172037) (lf 3227987) (lf 891787498916200456) (lf 172037)) (node (lf 3825541129) (lf 1135017066924834832) (lf 990895279363031100) (lf 3825541129)) (node (lf 7315628113) (lf 1008906378532012076) (lf 7315628113) (lf 7315628113)) (node (lf 13577312605488510992464) (lf 6376062996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10470162570) (lf 3383707) (lf 1044946171204288532) (lf 10470162570)) (node (lf 3557187605) (lf 8264961083723387158552) (lf 3557187605) (lf 3557187605)) (node (lf 135804116164807) (lf 98964100087860) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 1098983324385181746) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 10939727916) (lf 1044926380263669798) (lf 14429642899)) (node (lf 12416630936) (lf 6862999529118679597084) (lf 12416630936) (lf 12416630936)) (node (lf 1843423) (lf 981902372551442496) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 122608834773062) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 981902379597906006) (lf 945853784188928050) (lf 1319067)) (node (lf 11806492703664705568800) (lf 1080962874132037672) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 122604673818632) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 127550597431391) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 990866690986934280) (lf 13355786375)) (node (lf 837765199679471754) (lf 702645109048705048) (lf 990899676335767620) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 131948912050220) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 1004400584578973734) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 1008913529116033048) (lf 7231889380094826070054) (lf 11745222795)) (node (lf 134153036538034) (lf 981894680130830360) (lf 134153036538034) (lf 134153036538034)) (node (lf 1794139) (lf 837769590544482358) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 122607895412792) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 1008905283517022260) (lf 846770193803214890) (lf 101715631349897)) (node (lf 7010609527555859234970) (lf 1134992876326354972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1135020369217814606) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 1044946171204460618) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 684626310882066448) (lf 8117450199120411656248) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 123151745286184) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789388489) (lf 1004400582565707784) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195187) (lf 7231871349203642138632) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740061028098951421956) (lf 3309929) (lf 93463857414164) (lf 9740061028098951421956)) (node (lf 11745452175) (lf 981868287690604568) (lf 945866979670638666) (lf 11745452175)) (node (lf 1728595) (lf 1080981565829988396) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 122606687289382) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10805715081) (lf 10939105320) (lf 7748461264554416341030) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 8265123213309972791320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 963872580610555962) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 103361341546556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 909820589123387434) (lf 12550627475)) (node (lf 35738221977629) (lf 8265123215508996046876) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 8043744299713359953998) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 12818677840) (lf 3227913) (lf 3227913))) (node (node (lf 1008894837687255184) (lf 963849490866176016) (lf 945857082723811384) (lf 1008894837687255184)) (node (lf 128106595147973) (lf 1008923970718318632) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 122604674023432) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 765686710691774472) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7748479262460251439112) (lf 1138823)) (node (lf 127005875364007) (lf 8264979093723850162192) (lf 909830484728037436) (lf 127005875364007)) (node (lf 981897982089117834) (lf 819754091852234796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 107764957872148) (lf 16175194287) (lf 16175194287))) (node (node (lf 1400971) (lf 3424633) (lf 103359462211604) (lf 1400971)) (node (lf 133602945179827) (lf 8264925054926368129048) (lf 134148204101712) (lf 133602945179827)) (node (lf 16376283332) (lf 8265105211006091182126) (lf 16376283332) (lf 16376283332)) (node (lf 16577781943) (lf 1004406082942500914) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 10939269164) (lf 909818391442309158) (lf 10182836929063844724740)) (node (lf 66524279119913) (lf 810733698323677212) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 113263120072768) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 107764958199876) (lf 1007711) (lf 1007711))) (node (node (lf 121508719763613) (lf 123158725681248) (lf 9002857882564526833714) (lf 121508719763613)) (node (lf 1564735) (lf 131948911886376) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9298167937122211463254) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 127558314950744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8117477194329896861704) (lf 13221568645)) (node (lf 1400875) (lf 8855364976076177129488) (lf 891820485607211076) (lf 1400875)) (node (lf 1495254456089575492) (lf 102258876825644) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16175194345) (lf 122610311200788) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 89619861667856) (lf 127550328799252) (lf 1140973575)) (node (lf 3825639445) (lf 8264979098121896673304) (lf 3825639445) (lf 3825639445)) (node (lf 999917328870719638) (lf 1080973873812209716) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615723) (lf 882806688410271800) (lf 8389615723) (lf 8389615723))) (node (node (lf 7896026202252887867526) (lf 837765199141748782) (lf 9002812842170206535722) (lf 7896026202252887867526)) (node (lf 33539064422427) (lf 837755296893321244) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 1080983764853276736) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 1044957722384859206) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 117658683899990) (lf 1098976173398786098) (lf 1826977)) (node (lf 680003) (lf 1008906378532012072) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 122607492390962) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 134148204101727) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 990866692060708872) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 8043483061248158040088) (lf 1098986069003436100) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 117661166649388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1004406082137194534) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 85766403588124) (lf 765703202024013862) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 1135017067461705752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 1135007169977516086) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 882808887433527356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101165338640520) (lf 1135006070465912884) (lf 7453367404769078444074) (lf 101165338640520)) (node (lf 9224227823600260169882) (lf 1080973872201596956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 117661166927958) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 122609103372362) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214797329) (lf 7600743184681767469072) (lf 8560181064089500958776) (lf 2214797329)) (node (lf 118211393167559) (lf 113263120072744) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542600) (lf 1004406080123928584) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359031) (lf 8117315064743311228936) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432581) (lf 3260781) (lf 882803388063301652) (lf 84122371432581)) (node (lf 16040452239) (lf 1134990677302902808) (lf 990902975944425546) (lf 16040452239)) (node (lf 12470512453668770955282) (lf 1080983764853276716) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 1044957720237375526) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 102265520603176) (lf 828753598149492774) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1008889887468552216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 102262634971194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 1004411581708681284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 113260637044800) (lf 9002920928561263624234) (lf 14698373275)) (node (lf 68723839311901) (lf 8855446047466539712540) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 8265123242996786741326) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 134148203995216) (lf 3375377) (lf 3375377))) (node (node (lf 3557138473) (lf 810727101253910544) (lf 101162318233656) (lf 3557138473)) (node (lf 127556839325892) (lf 1008926169741606952) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930605) (lf 1044957718224109576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 801715507710803976) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 7453313342881852227592) (lf 90117)) (node (lf 1315106070263595012) (lf 1008885487811002384) (lf 9003056044246666379320) (lf 1315106070263595012)) (node (lf 127556839309448) (lf 123153356161064) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211051) (lf 1099000913752653832) (lf 7584211051) (lf 7584211051))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 891813885987192852) (lf 7379382255801213173892)) (node (lf 16107552912) (lf 83567179038744) (lf 1044950569250865232) (lf 16107552912)) (node (lf 14698569875) (lf 1135030259721961516) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 1099000915765919782) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 117658683621416) (lf 8117414160427787976742) (lf 14161207443)) (node (lf 66524279136309) (lf 85764860084252) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 109963646009402) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975676) (lf 122608700489796) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569877) (lf 123158389325888) (lf 93465736773674) (lf 51131384569877)) (node (lf 95507501207548606221221916) (lf 1134992876326813724) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852597349) (lf 1008919574282502222) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 990907373118521426) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3490127) (lf 9002857859474782650376) (lf 1335435)) (node (lf 8486322024707295297670) (lf 79172890787856) (lf 103361341423676) (lf 8486322024707295297670)) (node (lf 6241787979) (lf 1008905279020367916) (lf 6241787979) (lf 6241787979)) (node (lf 16040714415) (lf 122609103093780) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3219847) (lf 1098981670956531732) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 7600869289869380583448) (lf 1099005860212736104) (lf 8929061901273753084066)) (node (lf 65426915254343) (lf 819754092523339828) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077753) (lf 105015306485810) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 113260637044780) (lf 1098969576328790054) (lf 5838675991)) (node (lf 66524279021593) (lf 963856087935975452) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 138551887888448) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 1099000917779185732) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 13423370360) (lf 9002902918560800620594) (lf 270351)) (node (lf 1564859) (lf 95665565057064) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1008926171352268890) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 134148203995224) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 990866690986868744) (lf 4764803079)) (node (lf 10994736881380318609451) (lf 963849493148254224) (lf 909834884116725828) (lf 10994736881380318609451)) (node (lf 61028197556295) (lf 102262634922028) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 14966161428) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 89620398571544) (lf 134148203937812) (lf 3154239495)) (node (lf 7852171285) (lf 963853888912883736) (lf 7852171285) (lf 7852171285)) (node (lf 53332287348761) (lf 8265105214304626065460) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 122607895183416) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 1008901984982138926) (lf 828755795830571050) (lf 31337759285257)) (node (lf 103916399648923) (lf 9297996768450533867548) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537232) (lf 1135039055815114816) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067577) (lf 111057050402890) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 8117414170323392626744) (lf 1237135)) (node (lf 1613893) (lf 109963645501480) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 14965997631) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 74772159561736) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 91264834125844) (lf 13745036271621)) (node (lf 1351139265865949226) (lf 83565836828696) (lf 1044943972449714246) (lf 1351139265865949226)) (node (lf 53331750412305) (lf 138551887888428) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1004411579695415334) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728584) (lf 107212853215260) (lf 801732000385220646) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 927825094175735832) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 8265069186607118663734) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 122608163618876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 882798992701292586) (lf 3959660571)) (node (lf 68723839311931) (lf 8855364982673246896156) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 1135026966287581274) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 12818514000) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 702640709660016656) (lf 8560199078488010473528) (lf 6510092321)) (node (lf 127008023109831) (lf 13422755880) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 909801897895477256) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 7231889363602151653384) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8560117987306438590472) (lf 155659)) (node (lf 56628540203047) (lf 810727102059282448) (lf 882808886963765308) (lf 56628540203047)) (node (lf 50033081278475) (lf 138546787581992) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 105015306240020) (lf 7449960527) (lf 7449960527))) (node (node (lf 1138699) (lf 3178869) (lf 101160975794196) (lf 1138699)) (node (lf 32439284441139) (lf 981868287690637336) (lf 7248478288) (lf 32439284441139)) (node (lf 14832787653) (lf 6715425586424339398702) (lf 14832787653) (lf 14832787653)) (node (lf 8121147495) (lf 105014769614890) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788618670227) (lf 131952334995496) (lf 882796791798988838) (lf 945853788618670227)) (node (lf 31339772715033) (lf 963856087935942684) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 8265105217603160948794) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609204125884) (lf 107764958036036) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10478164998020038606868) (lf 138546787147840) (lf 1044928579286925354) (lf 10478164998020038606868)) (node (lf 139100905971869) (lf 102258474057768) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 1135020364117508174) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 115455969452114) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 31338833174537) (lf 1008916277358231568) (lf 103361341489212) (lf 31338833174537)) (node (lf 7315628107) (lf 837769590141796396) (lf 7315628107) (lf 7315628107)) (node (lf 62129722695761) (lf 115455096930324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771571773572) (lf 3506557) (lf 1098986069003108372) (lf 85771571773572)) (node (lf 1482805) (lf 810731503863889944) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 837768494790950964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 122607492595762) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 123156241842220) (lf 91266713583654) (lf 12282175639)) (node (lf 12416630964) (lf 85769960390684) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 1080977167783411776) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 945864779774967878) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 1008919579315667022) (lf 1044932977064804402) (lf 778267)) (node (lf 11806492703664705601592) (lf 927840484519739432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 9298240000213807661152) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 120953527591004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 945830694444744712) (lf 9597689991)) (node (lf 129205167055019) (lf 9298167898639304491024) (lf 1044942872669454404) (lf 129205167055019)) (node (lf 131405532717255) (lf 117653516058668) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 860280998456541222) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 963859940656201752) (lf 134148204101652) (lf 9731956871)) (node (lf 134702859493557) (lf 1134990677303099416) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549291054346977304) (lf 1008905280631341108) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846315739) (lf 122607895248952) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210772) (lf 109964250480692) (lf 7231970447087142141994) (lf 84628054252200188107210772)) (node (lf 138001394393243) (lf 1008892084880932892) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668572) (lf 1008919579651211342) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034801) (lf 122609103208522) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 1135030262339436640) (lf 7453367412465659838520) (lf 1826959)) (node (lf 1026930679425286276) (lf 13422297128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004648) (lf 860278797419986952) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506479) (lf 6272640657369000624136) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 846770192460890132) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 109961363652632) (lf 1044946171204337738) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 113257751363628) (lf 7583965201) (lf 7583965201)) (node (lf 66528306044981) (lf 945860936248999974) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1225023081257508872) (lf 1008895937198424092) (lf 7305739406784581795878) (lf 1225023081257508872)) (node (lf 135801968418983) (lf 8855401009271242670104) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1080963974181027894) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 122608163684412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 963872585778118714) (lf 8560181056392919564330) (lf 10537361547)) (node (lf 68723570860077) (lf 8265105201110486532124) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 131954818089072) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 122610311200848) (lf 3350935) (lf 3350935))) (node (node (lf 10805780625) (lf 79169132494864) (lf 1044936275599687736) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 1080977167783411752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 945830694914506760) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 765686709349597192) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 7305757404690416893960) (lf 1204357)) (node (lf 10847144912192706764806) (lf 819734301314039824) (lf 891816085681651772) (lf 10847144912192706764806)) (node (lf 129206509461643) (lf 1008901980485435436) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 105015977410580) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3252619) (lf 1098979471933243412) (lf 5033517067)) (node (lf 11289920815357093109778) (lf 1134990677302935576) (lf 1098999263142838352) (lf 11289920815357093109778)) (node (lf 134155184259268) (lf 963880283097710638) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880279) (lf 1098983323848310826) (lf 16577880279) (lf 16577880279))) (node (node (lf 83417800140907063963435012) (lf 98966985670700) (lf 891803991053746214) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 85769960357916) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218715) (lf 1008908579166224442) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 990899676537126980) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730843) (lf 117661167542358) (lf 828760195219259442) (lf 121508719730843)) (node (lf 138551150198940) (lf 117653515894824) (lf 138551150198940) (lf 138551150198940)) (node (lf 827461) (lf 9298140915524447191126) (lf 827461) (lf 827461)) (node (lf 3522841) (lf 120952655151192) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 891787500258377736) (lf 4630683653)) (node (lf 7046897705) (lf 7896134284241535614992) (lf 1044938474891575356) (lf 7046897705)) (node (lf 7315628101) (lf 1080963973643681836) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323242064) (lf 14965997588) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10470113412) (lf 3408255) (lf 1098989367538040852) (lf 10470113412)) (node (lf 7852171315) (lf 819738703118647320) (lf 7852171315) (lf 7852171315)) (node (lf 118211661586583) (lf 927851486481334324) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 1099000916571226162) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159239) (lf 13087211564) (lf 1098969576329019430) (lf 12282159239)) (node (lf 12416614552) (lf 810733699129049116) (lf 12416614552) (lf 12416614552)) (node (lf 1827035) (lf 1008923970718318656) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 990900776048754758) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1098976173398622258) (lf 1319063)) (node (lf 565315) (lf 98964099989544) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 105012488036360) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 127558314983528) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1044909887320686600) (lf 11208351879)) (node (lf 1053944579064422562) (lf 900805697581842456) (lf 107759388000324) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 8053588012) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 860288695038050342) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 89620399194136) (lf 7305676356389798494246) (lf 13892706443)) (node (lf 134153036562613) (lf 1008916277895102488) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398278219) (lf 109963377115190) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 1098983324787834936) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 98966986227764) (lf 846770194340085802) (lf 828750302635278472)) (node (lf 9224227824150620029098) (lf 927851484870721564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668512) (lf 981902379933450326) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969217) (lf 1044957722653294666) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 684626311150501904) (lf 8560172056890246201400) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 131948912050216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080992019110461640) (lf 860288693024784392) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 7453232278088559411208) (lf 3227955) (lf 3227955)))) (node (node (node (lf 84122371432583) (lf 3342697) (lf 1098971775351734292) (lf 84122371432583)) (node (lf 16040452267) (lf 1008889885857480728) (lf 1044946171204403274) (lf 16040452267)) (node (lf 12470512453668972421186) (lf 117655797940268) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 990896932522786854) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187977) (lf 4496654376) (lf 828753596807315494) (lf 1187977)) (node (lf 9076653869361651925158) (lf 981868289704280088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 981886979388473402) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 122608163848252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 8117477213021594533930) (lf 14698111123)) (node (lf 68723839311925) (lf 8855419025868775440412) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 8265105228598277226574) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 7248535632) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 1008885487810969616) (lf 945857084065988664) (lf 1368227)) (node (lf 110514274869385) (lf 1080981565829988392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126030764498567338) (lf 990866691188293640) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375425) (lf 6936777487219280986120) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 846751502642413576) (lf 1204359)) (node (lf 819750800901554310) (lf 9297996761853464100880) (lf 8117477222917199183932) (lf 819750800901554310)) (node (lf 1053955576127045770) (lf 837768490630152236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 107758515421204) (lf 16040943823) (lf 16040943823))) (node (node (lf 1663115) (lf 3449251) (lf 945859281344233492) (lf 1663115)) (node (lf 133603213615283) (lf 783709906099617816) (lf 1044956066809086040) (lf 133603213615283)) (node (lf 134155184259268) (lf 963865985822670894) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577650871) (lf 882810542271004722) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 4496818220) (lf 91265371340838) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 819740897712635932) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 119860189937728) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 107759388057668) (lf 974959) (lf 974959))) (node (node (lf 14832607389) (lf 131954818441328) (lf 7453367409167124955186) (lf 14832607389)) (node (lf 532543) (lf 8053424168) (lf 532543) (lf 532543)) (node (lf 134155989721284) (lf 1080981566367072342) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522845) (lf 12818677848) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1613957) (lf 3424599) (lf 8560199052099731406856) (lf 1613957)) (node (lf 32438747504683) (lf 927820696129224720) (lf 909834882237677636) (lf 32438747504683)) (node (lf 1695823) (lf 109963645501484) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 127550328922132) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 107212047908880) (lf 7248412692) (lf 3154255887)) (node (lf 7852204085) (lf 837753101628162072) (lf 7852204085) (lf 7852204085)) (node (lf 1108007568553951382) (lf 109963243356212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 1004410481391730744) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 95668450885678) (lf 6936804527508742930474) (lf 1253401)) (node (lf 67624059232299) (lf 900822190524940316) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555800657) (lf 1080987063388209216) (lf 53332555800657) (lf 53332555800657)) (node (lf 1958111) (lf 108858899685446) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 117660831383638) (lf 7231970454783723536440) (lf 1269911)) (node (lf 1614019) (lf 1080963973643681832) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 105015709261880) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 134155384815724) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1044909887589253128) (lf 13356032135)) (node (lf 4094009387) (lf 8264843990133075312664) (lf 909835981749305414) (lf 4094009387)) (node (lf 6510223439) (lf 119860189937708) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 882810541465698342) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 89620667007004) (lf 8117333095634495160358) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 7896134288639582126104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 963880283634581558) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084797) (lf 1004410481660166204) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 828750302635278472) (lf 837769597188259894) (lf 882798990822244394) (lf 828750302635278472)) (node (lf 1548349) (lf 109961632743452) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 1135024767264325718) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 1098989367538212938) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346521) (lf 7895891089861657165840) (lf 891813888537444408) (lf 4362346521)) (node (lf 127007486189767) (lf 117661166649384) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957033582792) (lf 882810539452432392) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424567) (lf 8560036922513145774088) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499205) (lf 3211631) (lf 97861903990804) (lf 110510650499205)) (node (lf 8781505959233624260750) (lf 783709901133545496) (lf 1044946171472969802) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 119854821228588) (lf 14698602707) (lf 14698602707)) (node (lf 139104664576181) (lf 105014501408806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 10939269160) (lf 9002839861568947552294) (lf 3422724115)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1135009369000771642) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 909834883244310596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 113262784528448) (lf 945849385739747370) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 1008892086491807772) (lf 33538661785629) (lf 33538661785629)) (node (lf 1597603) (lf 8855419053356566134862) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 134155384815696) (lf 3408145) (lf 3408145))) (node (node (lf 1315079681447624708) (lf 837748699420786704) (lf 1098979471933505592) (lf 1315079681447624708)) (node (lf 110514207752328) (lf 1080983764853276712) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584194605) (lf 105012488142856) (lf 7584194605) (lf 7584194605)) (node (lf 3506497) (lf 9002812823478508863496) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 828737103596027912) (lf 155653)) (node (lf 1368103) (lf 1080943082922672144) (lf 1098979471933669432) (lf 1368103)) (node (lf 1663051) (lf 1135030259721961512) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 105014500835348) (lf 7584211047) (lf 7584211047))) (node (node (lf 900799099506311300) (lf 3482023) (lf 909828284765110292) (lf 900799099506311300)) (node (lf 16107552912) (lf 109961363685400) (lf 115455969345616) (lf 16107552912)) (node (lf 16309182611) (lf 131949449314348) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 1004406082405629994) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 117660831105064) (lf 8560136018197622521894) (lf 12013756563)) (node (lf 35737953558569) (lf 810733698323644444) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 1135017069743407162) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 945863686705791044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478020867438799962132) (lf 131952334995520) (lf 1098971775352045610) (lf 10478020867438799962132)) (node (lf 103916399665309) (lf 95660598984744) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 9298167932724164952142) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 1004423677276291154) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3539279) (lf 7453367386077380771848) (lf 1597579)) (node (lf 3825541159) (lf 1134986279256588304) (lf 1098981670956695612) (lf 3825541159)) (node (lf 7315529803) (lf 1080962874132037676) (lf 7315529803) (lf 7315529803)) (node (lf 1974385) (lf 12818448404) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3391869) (lf 909834881834975252) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 7896017195049270280216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 819754096281436212) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528305946681) (lf 122607492530226) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 117658683621420) (lf 945847188461338662) (lf 5838921751)) (node (lf 94300641405253634983526424) (lf 981870486713892892) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1135030266232520860) (lf 963883575726948416) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 1004413780866187334) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 138551888207996) (lf 909824988512075826) (lf 778273)) (node (lf 1564855) (lf 819754091852234792) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 9298167939321234718810) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 134155384815704) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 1044909887320621064) (lf 2617368583)) (node (lf 10994736874783114616842) (lf 9298122862643030704144) (lf 945863679390908484) (lf 10994736874783114616842)) (node (lf 43435743043599) (lf 1135009369000722476) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 134153237331988) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 107212584615960) (lf 1098999263142838292) (lf 5301723143)) (node (lf 103916265447603) (lf 1008889885857677336) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882073) (lf 963869284357554228) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 945860937456959544) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945329673) (lf 1135002774548742190) (lf 8117396148228301717546) (lf 48929945329673)) (node (lf 138001394393267) (lf 109961632284700) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 138546787582016) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 122609103142986) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 1080987066810892384) (lf 8560136028093227171896) (lf 1564823)) (node (lf 1459221259480481796) (lf 1008908577555300392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 12818677855) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 1044909887320129544) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666164741) (lf 3260771) (lf 91266713174036) (lf 22541666164741)) (node (lf 1433647) (lf 810731499300388888) (lf 1098987168515063878) (lf 1433647)) (node (lf 62127843434513) (lf 963883575726948396) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 1004413778718703654) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250851336) (lf 109964250284060) (lf 9002812839971183280166) (lf 1225023080250851336)) (node (lf 135802102669479) (lf 9298086838244058185752) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 8855401025763917086774) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 1004418178241675324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 102265520652346) (lf 9002893906963499352106) (lf 6107144219)) (node (lf 33539064504349) (lf 927827293198991388) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 1080987069293920352) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 6376063056) (lf 3285391) (lf 3285391))) (node (node (lf 10805813401) (lf 7895909104260166680592) (lf 909828287046959160) (lf 10805813401)) (node (lf 118211393151111) (lf 138551887888424) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 1004413776705437704) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 7305676339897124077576) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211591) (lf 828737105475076104) (lf 9518817189505810874372)) (node (lf 10846928735012546469894) (lf 900818891184701456) (lf 8117450201319434911804) (lf 10846928735012546469894)) (node (lf 99740291233317385788735498) (lf 837765192095219756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 122607492284436) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885804043) (lf 3195253) (lf 990893079265738772) (lf 2885804043)) (node (lf 11289668611578937106450) (lf 1008889885857513496) (lf 134148203937872) (lf 11289668611578937106450)) (node (lf 16443482323) (lf 810743598491795502) (lf 16443482323) (lf 16443482323)) (node (lf 8121147479) (lf 93464864358442) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 10939727912) (lf 882796792335859750) (lf 29139004465171)) (node (lf 66524279136297) (lf 981870486713860124) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 963872582892437562) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 107758515585092) (lf 1056891) (lf 1056891))) (node (node (lf 10478164998020239958036) (lf 138551552344128) (lf 6936804531906789441586) (lf 10478164998020239958036)) (node (lf 103916332548252) (lf 4295327784) (lf 103916332548252) (lf 103916332548252)) (node (lf 893029) (lf 8265123247394833252438) (lf 893029) (lf 893029)) (node (lf 3326229) (lf 1098993765584724050) (lf 3326229) (lf 3326229)))) (node (node (node (lf 73733) (lf 3162451) (lf 882780301003620360) (lf 73733)) (node (lf 57728185999399) (lf 1080973871396290576) (lf 1098981670956761148) (lf 57728185999399)) (node (lf 6241787973) (lf 100059853537324) (lf 6241787973) (lf 6241787973)) (node (lf 70926084153425) (lf 122609640030228) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 85771571773572) (lf 3539325) (lf 108858899480596) (lf 85771571773572)) (node (lf 3825639475) (lf 9297969744653746339864) (lf 3825639475) (lf 3825639475)) (node (lf 103367511432038939215052822) (lf 9297996781644673400884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 990896933328093234) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429659287) (lf 123158389325868) (lf 8560280133385698639910) (lf 14429659287)) (node (lf 101717040857240) (lf 1134992876326191132) (lf 101717040857240) (lf 101717040857240)) (node (lf 778327) (lf 113257751363648) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1004418178912763974) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1080977171206242382) (lf 97863783284786) (lf 188431)) (node (lf 96718788228421268288241696) (lf 963869282075574312) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 1135030259722158176) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 122610311331932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 8117513223126915891208) (lf 10134560903)) (node (lf 129204361715851) (lf 702645107438092312) (lf 107759387934788) (lf 129204361715851)) (node (lf 113813078204559) (lf 119852807749676) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1004396186532397094) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 963877532842246168) (lf 6789167522324991524902) (lf 11745239183)) (node (lf 103366442524850) (lf 927851484602286104) (lf 103366442524850) (lf 103366442524850)) (node (lf 1549304248486510616) (lf 1080962874669400116) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315707) (lf 1044940129259290680) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 927840490224205876) (lf 7305757423382114566186) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 1080949679992602652) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095008) (lf 1080977173689270350) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034785) (lf 990902975072010314) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 1135039058432458864) (lf 882806687403638840) (lf 8191210140627507527822)) (node (lf 1630279) (lf 113254932676648) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028456) (lf 1004393985495842824) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522863) (lf 6789149491433807593480) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 882798990016725012) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 927825091356852248) (lf 111057922818122) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 1135020364117164076) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681444) (lf 1004418176765280294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187983) (lf 89620667629596) (lf 7453313359374526644262) (lf 1187983)) (node (lf 135801968418967) (lf 963853891194765336) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 109963645550650) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 990895278490615868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 891806191956049962) (lf 12550643867)) (node (lf 68723570860061) (lf 8855401011470265925660) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1135039060915486832) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 127550328922192) (lf 3178761) (lf 3178761))) (node (node (lf 15100813465) (lf 109960826781712) (lf 101162318168120) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 113257751363624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 1004418174752014344) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 8117333079141820743688) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7453331357280361742344) (lf 1335429)) (node (lf 10847144912193109417990) (lf 819734305072136208) (lf 891816087560699964) (lf 10847144912193109417990)) (node (lf 129207314768011) (lf 95665565057068) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 103360468844564) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171595) (lf 3375481) (lf 882808885621522452) (lf 1171595)) (node (lf 102816619602099) (lf 6641611576436974796824) (lf 127550597431376) (lf 102816619602099)) (node (lf 14765670596) (lf 1008916279371497518) (lf 14765670596) (lf 14765670596)) (node (lf 16577880247) (lf 1004403883919212594) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 100066497314860) (lf 891803992932794406) (lf 10182728842672787832836)) (node (lf 66524816023605) (lf 1134992876326158364) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 9298167921729048674362) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 1044942872669577284) (lf 1007735) (lf 1007735))) (node (node (lf 12684894365) (lf 119860190797914) (lf 9002839868166017318962) (lf 12684894365)) (node (lf 1135011022429913244) (lf 119852807585832) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443580645) (lf 8855446079352376918102) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 122610311200856) (lf 3375389) (lf 3375389)))) (node (node (node (lf 565253) (lf 3293523) (lf 909801896888844296) (lf 565253)) (node (lf 7046766601) (lf 8043708236831480463376) (lf 9003056046445689634876) (lf 7046766601)) (node (lf 1495254456089575498) (lf 100063611633708) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 13577380161132323209296) (lf 120959097602068) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10470162564) (lf 3506559) (lf 5906235412) (lf 10470162564)) (node (lf 64324987412501) (lf 837753097870065688) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 963880283500363828) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1004406083345154104) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 138549404860460) (lf 7453286339975785627690) (lf 14429642887)) (node (lf 1531963) (lf 810733702887145500) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1080981565829988416) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 1004423676470984774) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 1044932977333436466) (lf 1319055)) (node (lf 581699) (lf 100059853537320) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 122606687084582) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1099005860212703327) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 74774039166984) (lf 13355835527)) (node (lf 1053937981793255562) (lf 7600761203478323494936) (lf 990899677409542212) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 138546787123244) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 1004403883113906214) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 107212585238552) (lf 7453250308979743342630) (lf 11745222791)) (node (lf 1499191) (lf 1080973871933161496) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 1008906378532094006) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 1099000916973879352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87971199107208) (lf 98964100112436) (lf 8560136020396645777450) (lf 87971199107208)) (node (lf 9224227824150620029082) (lf 981894680399265820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1008923977697722454) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 111063493083210) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 6641512492847125954576) (lf 882806689282687032) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 8053588008) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582820) (lf 1004403881100640264) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309875) (lf 747672310303211528) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110510650499207) (lf 3195245) (lf 828760191729549332) (lf 110510650499207)) (node (lf 11745419407) (lf 1080947480969150488) (lf 111057922883658) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 1135024762163740716) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 1004423674323501094) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1319057) (lf 95668450738216) (lf 8117396146029278461990) (lf 1319057)) (node (lf 9076653869361651925142) (lf 9298140881439586730008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1008908577555349562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 1099000917242314812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 102265521111098) (lf 8560199070791429079082) (lf 12550627467)) (node (lf 35738221912093) (lf 981870488727535644) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925283) (lf 8855401038958056620110) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 14966161488) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 79172890591248) (lf 990893079266000952) (lf 1400995)) (node (lf 128106595147913) (lf 117655797940264) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1004423672310235144) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 801715505831755784) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 8117414143935113560072) (lf 1335431)) (node (lf 1035927981531652258) (lf 109960826978320) (lf 909830486070214716) (lf 1035927981531652258)) (node (lf 1053962173196812426) (lf 98960341893164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 122608700391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3506553) (lf 990895278289027092) (lf 11476787339)) (node (lf 133602810945683) (lf 6715425574329711493144) (lf 120953527566424) (lf 133602810945683)) (node (lf 16376365252) (lf 8265123225404600696878) (lf 16376365252) (lf 16376365252)) (node (lf 1112522164304265398) (lf 882803389875388466) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182836931263069331460) (lf 13086752812) (lf 990883183661285414) (lf 10182836931263069331460)) (node (lf 35737953443865) (lf 85766202294300) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 123158724870208) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 122608700719172) (lf 974943) (lf 974943))) (node (node (lf 990895282853224602) (lf 131954818023491) (lf 882803388868755506) (lf 990895282853224602)) (node (lf 516155) (lf 138546786959400) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 9298239994716249522262) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 7248535640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3490135) (lf 909801898767892488) (lf 1105927)) (node (lf 25841543503883) (lf 8043744265628499492880) (lf 909834882774548548) (lf 25841543503883)) (node (lf 44535523139655) (lf 927843783054671916) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541480) (lf 127558314950676) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 134148203872276) (lf 5301739535)) (node (lf 4094074901) (lf 9297996766251510611992) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553853078) (lf 7896134304032744914996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 1004411580903374904) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301653) (lf 107214061174830) (lf 7231952432688632627242) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313305) (lf 123153356161088) (lf 70925010313305) (lf 70925010313305)) (node (lf 1958079) (lf 122608834936902) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 1135024764781297750) (lf 7453331383668640809016) (lf 1269903)) (node (lf 1630403) (lf 100063611633704) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 122608700391487) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 765686706262409224) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 1098953083654602760) (lf 7305658333200028598407)) (node (lf 7315234859) (lf 8855139800492854706200) (lf 909835983628353606) (lf 7315234859)) (node (lf 7583965263) (lf 123158724870188) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 882796792805621798) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 819744752848519196) (lf 8560054953404329705510) (lf 1187857)) (node (lf 101717107957927) (lf 8043708241229526974488) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1008916279908368438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 1004411581171810364) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101165808427144) (lf 100066497396790) (lf 882798991359115306) (lf 101165808427144)) (node (lf 35738222026805) (lf 1135017067730141212) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1008926176720978010) (lf 942187) (lf 942187)) (node (lf 141304157569248) (lf 1099000918181838922) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 6509830169) (lf 8264825971336519286800) (lf 9002902921859335503928) (lf 6509830169)) (node (lf 113812943986823) (lf 119860189937704) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957033566408) (lf 882780300131205128) (lf 131957033566408) (lf 131957033566408)) (node (lf 3473719) (lf 747672312182259720) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 1098976173398310932) (lf 110511187370117)) (node (lf 16174669969) (lf 810731499300421656) (lf 9003056054142271029322) (lf 16174669969)) (node (lf 16309215443) (lf 1135026961187029036) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 91266713640998) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 13423108136) (lf 7231970444888118886438) (lf 5570207763)) (node (lf 35737953558581) (lf 1080947481506611224) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321755) (lf 981894682412531770) (lf 6510321755) (lf 6510321755)) (node (lf 141304224522429) (lf 1004413780731969604) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 119857706909760) (lf 93464394596394) (lf 1286173)) (node (lf 68723570810925) (lf 9298167905236374257692) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 981897976518230094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 115461539430482) (lf 3440913) (lf 3440913))) (node (node (lf 1315106070263595048) (lf 79169132527632) (lf 8560280143281303289912) (lf 1315106070263595048)) (node (lf 1044945627757707400) (lf 119854821228584) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389500973) (lf 74774039224328) (lf 8389500973) (lf 8389500973)) (node (lf 3522881) (lf 6936804508817045258248) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 828737104132898824) (lf 90119)) (node (lf 30239724216359) (lf 79172890624016) (lf 7453367414664683094076) (lf 30239724216359)) (node (lf 6107553867) (lf 131949449314344) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 122606686879764) (lf 7584211023) (lf 7584211023))) (node (node (lf 900803498022609030) (lf 3506545) (lf 101160438923284) (lf 900803498022609030)) (node (lf 1966224) (lf 927825091356885016) (lf 120952453791824) (lf 1966224)) (node (lf 133605361377491) (lf 1135039055815114796) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 882810541734133802) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161240211) (lf 119857706909736) (lf 846767996659007526) (lf 14161240211)) (node (lf 35737953558553) (lf 85766202261532) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 8265069188806141919290) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606779068) (lf 945863680263340100) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280084) (lf 131954482479168) (lf 93465736839210) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 98959536521256) (lf 139100906021045) (lf 139100906021045)) (node (lf 860261) (lf 1080977168320561230) (lf 860261) (lf 860261)) (node (lf 3195157) (lf 1044950569250971730) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 882780299124572168) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 927851484065415184) (lf 8560235109484052758588) (lf 2751782921)) (node (lf 6241738821) (lf 98964099989548) (lf 6241738821) (lf 6241738821)) (node (lf 62129856946281) (lf 6375997460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279627) (lf 3416479) (lf 107757508788244) (lf 10537279627)) (node (lf 8929061900174174208146) (lf 8264952076524132401176) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 9297978767246163886132) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621024345) (lf 1004418177570586674) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10268893331) (lf 117660831105068) (lf 990883183661350950) (lf 10268893331)) (node (lf 101717107974297) (lf 1008892084880769052) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 981897974504865856) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 108858027147334) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 138551888470140) (lf 9002920932959310135346) (lf 221207)) (node (lf 1564847) (lf 98960341893160) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1080983765390327898) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1044956066809110620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3342681) (lf 74774039101448) (lf 4764917767)) (node (lf 10994736881380184383498) (lf 8855446040869469945872) (lf 107758045757508) (lf 10994736881380184383498)) (node (lf 100949364644900102929465358) (lf 13422297132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 134148203995156) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 109962102767640) (lf 127550597431316) (lf 5301985295)) (node (lf 134702591025331) (lf 1080947480969347096) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526963769369) (lf 981883682867068980) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599003) (lf 1004418177973239864) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846101) (lf 837768497676632116) (lf 8560118005998136262698) (lf 48932092846101)) (node (lf 103916399583387) (lf 927827290380304412) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 963883583377424462) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 1004418179181199434) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826967) (lf 123156242038880) (lf 846777892263657528) (lf 1826967)) (node (lf 15369576645) (lf 1080966172666970152) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044900) (lf 105012487421960) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 74774038609928) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 1098969576328445972) (lf 22541666230281)) (node (lf 61026049810471) (lf 819738698689347608) (lf 111056580640842) (lf 61026049810471)) (node (lf 7584096337) (lf 1008919572671741996) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867109) (lf 105014501179430) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1225023081257508878) (lf 963877533110681628) (lf 6936804525309719674918) (lf 1225023081257508878)) (node (lf 135802102669463) (lf 8043744270026546003992) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 8265123229802647207990) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 105015977639996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 107214866481210) (lf 7453376411968333201450) (lf 6107389979)) (node (lf 68723570860085) (lf 9298086840443081441308) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 123158725066848) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 14965997648) (lf 3293443) (lf 3293443))) (node (node (lf 10805813393) (lf 79167790317584) (lf 101160975990840) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 963883575726948392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 74773166686216) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 7453250292487068925960) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 9002839845076273135624) (lf 1106053)) (node (lf 10847144912193109426215) (lf 8264952072126085890064) (lf 8560172059089269456956) (lf 10847144912193109426215)) (node (lf 129207314800843) (lf 95661806960684) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 105015708942356) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033287691) (lf 3277173) (lf 1044936275599491092) (lf 5033287691)) (node (lf 11289920815357227335731) (lf 1080947480969183256) (lf 1044956066809086032) (lf 11289920815357227335731)) (node (lf 16443400389) (lf 9297969756748374245422) (lf 16443400389) (lf 16443400389)) (node (lf 8121147447) (lf 105014769680426) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 138549404860456) (lf 8560172046994641551398) (lf 29139004497941)) (node (lf 66524279136281) (lf 1008892084880736284) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 981886981401952314) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 122608700555332) (lf 1056887) (lf 1056887))) (node (node (lf 12684861595) (lf 113263120769102) (lf 828760193340211250) (lf 12684861595)) (node (lf 138551150198964) (lf 13422133288) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852564549) (lf 8855419057754612645974) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 1099000918718709842) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 891787498379329544) (lf 4630585349)) (node (lf 57727112241161) (lf 109960827437072) (lf 8560280145480326545468) (lf 57727112241161)) (node (lf 7315529797) (lf 109963377033260) (lf 7315529797) (lf 7315529797)) (node (lf 13577380161132323242088) (lf 12818513940) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9664807044) (lf 3359103) (lf 1098987168514752532) (lf 9664807044)) (node (lf 4094074931) (lf 819738699360550936) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038389123694614) (lf 109963242897460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643491687329514818043960) (lf 105015306715186) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 131952334995500) (lf 990883184735125542) (lf 12282159251)) (node (lf 101717040857240) (lf 900815593455075356) (lf 101717040857240) (lf 101717040857240)) (node (lf 778319) (lf 1135020364117164096) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 108858027212870) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 1135020366734786638) (lf 1098976173398556722) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 1008905279020367912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 1135039055815180400) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1098999263142862940) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 945830695786921992) (lf 11208302727)) (node (lf 129205167022219) (lf 702645107706527768) (lf 1098986069003206724) (lf 129205167022219)) (node (lf 131405532717199) (lf 123151745286188) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 860285396503117862) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 1008895936929988632) (lf 6936741474914936373286) (lf 13892722831)) (node (lf 134152768102578) (lf 963880281621315608) (lf 134152768102578) (lf 134152768102578)) (node (lf 1549304248956297240) (lf 1135006070466347060) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250203) (lf 101162318291000) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462601) (lf 963877534721294388) (lf 7453331375972059414570) (lf 101715094462601)) (node (lf 138001260109979) (lf 85769960554524) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 113263120416846) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 1004423676739420234) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 138549404860536) (lf 882806687940509752) (lf 1318945)) (node (lf 47834057990151) (lf 117653516058664) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789404873) (lf 860280996443275272) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 6936723444023752441864) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 909820588183601172) (lf 9740061028098481635332)) (node (lf 11745452199) (lf 963853888912687128) (lf 8560235117180634153034) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 1008923970718318636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 112434676557187077582389300) (lf 105014501244966) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956873) (lf 1134996726765027356) (lf 828753596270444582) (lf 9731956873)) (node (lf 135801968320663) (lf 9298122867041077215256) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 927843783054721082) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852565098911132447113276) (lf 1044938474623066172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698127515) (lf 981886984287633466) (lf 909820588586516522) (lf 14698127515)) (node (lf 35738221977645) (lf 9298122869240100470812) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892547) (lf 138551887888504) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 127558314950736) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 927820693310341136) (lf 1098979471933440056) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 981902372551442472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 74773166751752) (lf 16846250155) (lf 16846250155)) (node (lf 3277117) (lf 8560054936911655288840) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 846751502105542664) (lf 1597573)) (node (lf 100617059360903) (lf 837748699823554576) (lf 909830484191166524) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 1135002771930857516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 122608163454996) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269899) (lf 3408249) (lf 909830483788398612) (lf 1269899)) (node (lf 100617462112403) (lf 7895990173451506008088) (lf 1099005860212703312) (lf 100617462112403)) (node (lf 16376365266) (lf 1080973873409556526) (lf 16376365266) (lf 16376365266)) (node (lf 16577781975) (lf 860290894866645042) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331474) (lf 102265520603180) (lf 909818389563260966) (lf 10182836931263069331474)) (node (lf 31339638497305) (lf 783712100156801052) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353243) (lf 9298239979323086733370) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 1044957722250641476) (lf 1007727) (lf 1007727))) (node (node (lf 14832378013) (lf 123158725419104) (lf 846774593728774194) (lf 14832378013)) (node (lf 138551150149788) (lf 123151745122344) (lf 138551150149788) (lf 138551150149788)) (node (lf 15638241477) (lf 1008923972329013334) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 127550328922200) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3342675) (lf 909801897425715208) (lf 1122437)) (node (lf 57728185999369) (lf 8265069165716397735952) (lf 891820483728162884) (lf 57728185999369)) (node (lf 1495254456089526340) (lf 1135007169977434156) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13577380161132188991568) (lf 120952655151124) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1171471) (lf 3539327) (lf 120952453726228) (lf 1171471)) (node (lf 4094107701) (lf 7896044216647034552344) (lf 4094107701) (lf 4094107701)) (node (lf 1108007568553951430) (lf 1008916279774150708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615731) (lf 882810542673657912) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 810743601377476654) (lf 801734197529428010) (lf 14429905047)) (node (lf 33539064487979) (lf 819740902141902876) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 117655797940288) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 1044943972181205062) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 1080981569252753494) (lf 9003056040948131495986) (lf 1564833)) (node (lf 614467) (lf 109963377033256) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 105014501302310) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 134153237332076) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 8560280116893024223240) (lf 11208417415)) (node (lf 1053944578863022218) (lf 7895909108658213191704) (lf 1044942872938086468) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 113263120072748) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 860290894061338662) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 89620666974236) (lf 765703201487142950) (lf 13892706439)) (node (lf 31339772796967) (lf 109961364307992) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 100063611715638) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 882810542942093372) (lf 2072701) (lf 2072701))) (node (node (lf 101165808427158) (lf 107214464286772) (lf 846770195682263082) (lf 101165808427158)) (node (lf 9224227824150619963546) (lf 1008916278163537948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 1080981571735781462) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 111057922941002) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 684626312492679184) (lf 891813887195267128) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 138546787123240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461640) (lf 860290892048072712) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326259) (lf 747672310840082440) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110511187370119) (lf 3244397) (lf 846774590507466772) (lf 110511187370119)) (node (lf 16040452263) (lf 83570937102360) (lf 8560280153176907939914) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 1008926169741606956) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 1044926379995160614) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10805715081) (lf 100066497314856) (lf 8560118003799113007142) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 8855446045267516456984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1080966172667019322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 891820484734795844) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 909820590465564714) (lf 14698111115)) (node (lf 68723839311917) (lf 9298140883638609985564) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990851) (lf 963883578008715342) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 134153237332048) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 1134986279256391696) (lf 1044936275599753272) (lf 1466531)) (node (lf 128106595131529) (lf 1135024762163740712) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 1044909887320743944) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 8117369107938839773192) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 8560136001704948105224) (lf 1597575)) (node (lf 1035923583015338118) (lf 927820693310537744) (lf 103359999246396) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 109963242799148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 122608834625556) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3539321) (lf 1044938474622779412) (lf 13624270987)) (node (lf 133603213631667) (lf 810731500105793560) (lf 127550597431384) (lf 133603213631667)) (node (lf 1761367) (lf 1008901982096457774) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 1004410480989077554) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 13423108140) (lf 1044926379995037734) (lf 1237015)) (node (lf 66524816023593) (lf 109961632120860) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 131954818023488) (lf 15101304989) (lf 15101304989)) (node (lf 909407) (lf 1098986074036666436) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 131954818703472) (lf 882803389405626418) (lf 270363)) (node (lf 516151) (lf 109962840096808) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1135024762164019286) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 14966161496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 945830694042075144) (lf 1006706695)) (node (lf 58827026571307) (lf 8265105194513416765456) (lf 8117477227315245695044) (lf 58827026571307)) (node (lf 61028331806791) (lf 1008908577555300396) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 12818677780) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 120952453791764) (lf 3154239499)) (node (lf 7852236853) (lf 109961363849240) (lf 7852236853) (lf 7852236853)) (node (lf 9076798001593970114710) (lf 8265069185507607035956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 1004413779926663224) (lf 8255332443) (lf 8255332443))) (node (node (lf 18143619751945) (lf 927837191689322542) (lf 7453313361573549899818) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 8855274910680699322396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 1135030259721961536) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445859000902036996286) (lf 1098987168514957382) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 846777890384609336) (lf 1564827)) (node (lf 1663171) (lf 1135007169977434152) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 107764958093380) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375405) (lf 828737101985120264) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3539297) (lf 828753594659684372) (lf 1122313)) (node (lf 59927477723179) (lf 702645112806801432) (lf 108858899562566) (lf 59927477723179)) (node (lf 5436465169) (lf 131954818023468) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 1004410480183771174) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 837759151358033948) (lf 765703203366191142) (lf 44531361898505)) (node (lf 101717107957911) (lf 8265069170114444247064) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 109963377573942) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 909830485197799484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 981884785264377910) (lf 8117450191423830261802) (lf 1269787)) (node (lf 35738222026797) (lf 8043708243428550230044) (lf 35738222026797) (lf 35738222026797)) (node (lf 13060808272824844976194) (lf 1080983770759037018) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3162371) (lf 115455096930384) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 684626316250775568) (lf 909828285167910968) (lf 4362346513)) (node (lf 127008023060679) (lf 123158724870184) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1004410478170505224) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 6789167505832317108232) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 846777889042399252) (lf 110511187435657)) (node (lf 1425552) (lf 819738698689380376) (lf 1098989367538319434) (lf 1425552)) (node (lf 14430134419) (lf 1080987063388209196) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 122606687453222) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 13423370280) (lf 846767994779959334) (lf 5570453523)) (node (lf 31339772813353) (lf 9298239960631389061144) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 1008916280176803898) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 107757508788287) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537051025429) (lf 119859854393408) (lf 990885382684540970) (lf 33537051025429)) (node (lf 68723570810909) (lf 1080949680529866780) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 9298140911126400680014) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 115455096979538) (lf 3457297) (lf 3457297))) (node (node (lf 1315106069726691332) (lf 109960826814480) (lf 990893080339775544) (lf 1315106069726691332)) (node (lf 1044945627757707400) (lf 1135026961187029032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630956) (lf 1098983321566609416) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3547567) (lf 7231952413996934955016) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c3ed53f780664fd633983c5100e22429f9c0fb17794fc63c58890a7df016c2dc83ee81ab03540688026878b0ecc1e2401f8ade007c9b053ed8a521d542a2454f8a3a153a9f5c12d27a54fa60ea836102c6061a3cdc7ff0f354f2e0f193caa7cf1b241a945498a5215229f2c5af0bb14f8e30a86130af94f861d2812b05e12ed60b48026955f215c44cc89b1131299e5578bb514d20c245334bb586420c3c5da4aaf86460c3418f8aaea7bf16bc2ea53dd94be2aec1b48a90a7b709dc31c8280a7b31f3c40053d78e4a1cb43804bbd876600cc08c939107892ace5de8ab2a7ab0f041dd8498a7774eec5a78b4106be2caa9e9c5350d2e0f7c25e53d183da055a9e7cad700ce28ba9e6c757267e4efc2be53cb8a521d542a2934925714f261df85f10af94eee9dd8c5306c2310a9e3c56f003e08821aac3a306a9335e0f6854e977b335c18e83071779335e5ea830b19ad2ace5598a77060a2b229e2c2a9004e09240ba8356a7871c9c38353c1809e08829dfc5b70b661cfa9dec1e502a54eee1b4837519f14ee63648354a67f1d5c99f53b790e21dd64288774a76b07ac0ad53b383e616bc10e53b1817609b28eed1dd257643ea1abc3a306ad4ebe1d186c906ad4eb62f880a504ad4eae3a186690dd54ea62c285caa74f188430e857c899b128426645538eb6154a9d2c4c50986359a9d1c58507894ad67ef9069028a450a54ed2b5153a4e8c651832119494e8e183830f19612a7695a8aab153a0c2454f53a1825a12ea9cfc1b1037605529cec093048d201e4288806a73706c40dd815aa73303f401882c325fe4e5e97b81188f1721443c553958c7618e439f539383ee04a408082210ada0a929c8c8090f1b1fc43c6538f8ad615b436a52bb8b724aea22ac531019e11529c6c7450d7617dc28186ed0c6622944538880875f1d1c1cd81e306ee0eba9c5c74907594e26294875108da151a9c3c589005a4c429c2c7bb0f4d4e0e32280fb02320a443e78784a7030ef429b853507dd4dfe0a28118a6fb024c12247cf91421f3a9bdc5fb0bee320a874c231044e43a29bcc5910b1a49620aec15d249a163c94c415d8b12162c927415982b206cc0ae53778212122216cc39f05b14dd63b78802a68f0e6c9a35373877a015406c83ee843f07cc02d8277043d4dc616e92baa6df491c2199286a6db026c20c536b82de05ac20c53698a6a4b14013816903994d9e3f987c591621f129b2c8550f2f229c3cb5363825a056a05ac6c50d8615f2058c0b1002202d29b0c1f3043d4d7e04d841aa57707cc95d535d8bda106c20b80230d9615f29add027208e10a481a53598b2a17529abc1a901cd4d56363851b0e0d4d4e0b284dea6a3182431a52df8a6e036496f534f813610729a6c6cb090213d29a5c52903c64d1c2a393498ff6216e42e885aa68f078c1d8534583d605529a1c22722154d061d186d1267f184c39f533d8a62147c2a7533b8cbe04241525339856a03ec08d53378b0e080299ac5a700920f5a999c227265f07fc995c06d26531ea43b7c8a30edd4c4615f826104051d8e3b191f70b2e4c6a3b1d329200e00b48fc876326564782983c43d23cd4c1606e8282a3e31b2439f486d833602ca3b1c09b0ace158c3b183b923e247e420e84e323ea10c48f3476b8eae1c023b1d329200e4c1c8fd857f260a473c8fc823500764c443d8876b106e479c31585670ac6026c20e84d10afe15a43d4876310da17242ac85a10b46475c879805b004e03e421891f509c64cba998c0dd015d4cbe23c91f0a65b08d40ff5329a3f24ca4995c42523cd4ca68f0932781364c8a992c6df0ce94c8e01b930ca64305f408d531f83ca055a98ec34703994c6e8e79305a60a47e243bc89310ed4c6606e93178c4a0a0a98ac0f301554c4e0ca80f101554c46100930f8586422a986c0f3015d4c2e15f93098dc219d2983d1f90b32473c982c42f23cd1d963b2888f0ce94c0e34d813705e94c0607e811aa5ff16441618202a5fb1a6c09b84baa5f70ee432180fd08f14be608d92f78f5a1e2643e87888f3f06bc42488a70f3d4bd601d83caa5e7048c346814d0d624bc63c8885d11394bbe1cf81210d1e0b6c976c6b10fb222c444a52eb8d8e13d2044c0990155021e044800f010d4ba62988552a5cb0efc97252e78b5e0b8c02b8220a5cb17c4052841aa5c702641378254a5c312d434e52d78f9e228444547b3a5ae1eca96fc62308a91c2e29b862308b11c2638487230e154b7602c8026a5b704ac193815290ff14dc22a47b98ed61ee2408c851102120563908635115e22c443f480b914220523b0c76110154b6640592d7914221aa3ddc8a10f754b5609681cc90671d9441952d38b420f52968c76310d94b3e2e585590cd9203632282928fa31d8c40647b58f6a228c3e852cd91461ed2965c74b0d591f4e45087b28f7b1f4c44987bca59303ac963c8590eff22143bf52c5826204d401352c3826604bc01352c18252049c01352bf8d8e05bc27a52bd8bfa10d295dc05b04414ae61cd83aea56f4adc18a82fd06222ef295bd2b719ae0bfc5ea52b786060c645da52b5a56a4adc18d8303155d4ade95a8cd706022b2295ac31505fa0c4c55952b38866410a958c12b02b54abe0b5816f08394ab6395872302da0d52955cd6508d228b2954c46708ba352a953c05300ae0732952c1e30759) (ReplayFast.packedGroup 6 0x51862578cc4a8bf05e436984f6a8bb0f64229463787b2115c39a84bc8c6318dc3888630a8b7075c2a3545583aa51623bdcccd17660d6c3bd8ccb0ea2119ca2a8ccf28ae2cd46588c270736078ca2585fb288e1fdc3fd87f909fa1f6c42d8883198e152431986370a664afc0b7847b0c0e18241198229198a330464684c3074e036455581e5194b32940e6545786b6075c2859448a8ab119c3a8835b0bee1424a2a854703c632c2a2ac85510b221f444194548ef733345d9877b28ae509c59a545786b650ac50881d308d6515c3bf87f9196251663a992b8a8af4f34075806715551dee9f78ccd199e17dc3a28bb306b62cd428793cd15560744a298a1108d6019c075877b0f0221f444394558dda1c5c319545383de4ba2a28c7810ff5513e29a847b257d509e2909426a89b1f0c3fc544b8eaa4ae2a24ccb1288f1d54a1f92b8a88b01fc9a2944382b25106095832aa87f4d242a3543d8b2a1762a1dc8830c6950e604d80b2a86f0d6ca018cb10eaa0c7445a540388b6119c6608ccd019e185c22b8cb107b2500c9e554358d8e13daa19c7fd111150c627d854aa85f07bc2a8542d863a0ea2a15c1ef0a9d50a6a0e8548a84f07a42a847918f221feaa12c04d0109508e9f78396a843181c31a541f8a8e507642d8886a837183c13654198b5e4f02a0bc8331009505635d84dca827171ca08c625050d503e376940990fa21529e6c1ed25d14f160958156a593078423492c90a8d0136025804d03994ec623692c927114e8e0d788668f07039c319878311114e4e30b8456a71706a40c4537f81564df600c8080a6bb163c9fa455f8b0619cc2df887b0abd4d4e0f28154a6970794a02533f8c2e18f299cc3d909794cce05e80e8a64b1d1c989c50d0a894c2e084865f054d4bfe0f993cca5e707dc9e252cf8b064b3a977c1f328114b8e0169332a5a7131497952a580564dfa559c30f25dd299e2c49324916f164498548b587364d2a2a7c5310a9d22ce01793a291631b1499f48af87424ec2453ca6715652296095939291470e6c9c548a18bce4df244dc52b26a5224e1da92d2911f00c497f4885806e4c4a42ec3bf26b921460199338909b07d497143b187360ec2135c3a104d510361db840c8a8f14a42a343d1876a0f421ebc3b507ad0b6e1cf82da84db0e8413647ff87364a921d6c39b07590eae1cd83aa87530e6c1d44477877211da1e9c3b507a50f561da83d488e70ee42394475877211d226dc52b09b5137e29584de888f14bc223479d8ffe1e723fec7ff0ff91fb63ff87ec8fc31ffc3f047cd8ffe1f323c9c7ff0f251e0e3ff8782835f21740d7479990ba1e6240dc85d1035208e42e88228fe32174426478190ba1e023c8c85d0f2100363f8800c8f631fc43d847778fe21dda3ebc7f10fad1d9e428876690572144415483590a220d2441c8851105208644288208f9322143e447c3910a1f0a41dc89b107521f645388a49093229c4244819914e20623f3c8a70fcd1f0645387c090cb22c4432476991621da241cc8b110712076458881c8fcb22c43f247d991621f6243dc87d111d211643e88448fdf21f43f747e390fa1f8a414c8931051205e44988168c23228c30848439146210a413c8a3104d218645088608ebf22843af482d914220b2390c8b70e4121a6459872090cf22d43904865915e1c82308c87b0c21157e432855e90c7218c2af486190c2157a3d2c8690abd1e8e433855e835f1e8c0d747a18f4206ba3cec7a5035d1da63ce81ae801b1da400647678ece00323afc75f00194c462c49310867b0e7419e433f873a0cfa270c52b09c1137629584dc895714b425544af8a5a12ba254c52d095112b629684ac889314bc2244479877211e22a2c5290a89150e2948542a7db078c9f653e787464f9a975c53325d5154e298855299af14c466b53c38e5e4f0a9e0c1f327814e8629a93a0a79307d49e453b987464ee29b8c5b926e14e260f09388a68f1d549a3539d8bce4e729b5c3bf26d54db61df936ca6ef197c9bb534f877e4d3a9f7c1e926794d7e1df935ea66b0ed499a52f587764bd29a6c53326994afe28d92be84f70e9c13d44598a6e1162128c1f504a109560fa825484a707d412943cb87760f2a278c53309e1107e1df841e88330efc20c4417877e105a229c53708a5114629b845088af14dc22b42f3874a0bca17bc3a505ed0be61d282f886b30e8c1ac435387460d4a1a8c3a306a108860f98220843b07cc10e422383e6088a12bc1f504ad0a860fb82a0854b07dc15244898782122210dc1f304350fb61de83ec897f14d425f44bd8a6a12f225dc53509750bc61d282f085eb0e9417a42a983ee0aa2151c1f705450a9e0fb82a684b307d412c43ef877a0fba1f5c3bd07d50f9e1de83e687d30ef41f4441b877e106a20ec3bf083912de29a84b6897314d425c44f98a6613e227ac53309e913ce29984f289ef14cc27b52af877e4aba2a6c5310a99152e298854a8aa314c42a853c7877a4fba9d6c1f5275915ee2bd93c6a5fb14d497e533b83ee4cea981c3a526054b9e0f992e6a81b1654343540b8296501e42b878f91361e3a652c11f025604b4a038ca4a8134aec11085af07fd501e662869105b550160958154843f16e410f540389863312a00c03307894ffe9c883c4a7fb03f45de53fb8b2a17549fcc56d0d0d20f642e883c8fb7)) (q (ReplayFast.packedGroup 6 0x53e61ba94f4a9d74ec401484672891537e3c787f707614ec627d8b35196207542af8ccf06f21d24a1687fb0f324ec466694f5296e057c0b28cab198e1b4c1ab94db0a22332aa6dc099016200a422d8cc104fa03b430b825529a317c443f54cf8b6a0fb2a31c1ef0aa54ec659a8cb103aa333c3a4837909f600a423385f7199652a435d93b0a893147466554478eb6152a9d8c511198d4af68108cc5844e441a555d2bb080100a60148cc503ce157c65880f3257a509c6658bb3155651243aa9043046222d2555c029176632c466292bd284e332c3aa80f30152029c4ab895309f622d417d831d15564b049de52bd9962309c2af8ccf06ee1e0a662ccc5166a00a461380f5257a52e466552bd83ae53ac6584ee383de52e2662cb35199e157c61383810f0717f491144a9999609260f7854c8053284461380b1257a509c66581e1196200a40b7816d198e32ac27e835f288d00a66588249257a309c2af8029199a1d5c25494cf244512a695e87571962284405894271996078461394db04c2511a014d4d101624af4a138ccb19621d541248a1103c2309c2af85fb0f063b8c1af8cab0d920d5c04c8273015e00a401d819d037207945558cbb2762518c27e8cc1198e115c95f83cd07b211c466284c30246152425494619076215a771ca1101624af4a138ccb03c253446588755184e17ec3c1855f1dc6512ca2394a30fee1fe427e81ad017a20ec4418cc7198218cc95f862308ae1c6c238847b079a5182a68c0b1257a509c6658cb10eaa092450881e129a20a12a6ac3dd08ad521612e9150a89313f4a6a8cc6a86f09848c14249849232c2646c7570e0d092605892bd284e332c3aa8a1103c2309c2af84fb0a36511c2a3835f10b232ac3bf94df02da1b241ab80e7191a092c12480bd083a4b7c66052bd8162309c508855f199e32c40ef8377290a332c0f492bd0aa21d6ca7c8ccca57b333c6588a1103be309c1bb8749286e02f46609449191a4b7c20292b90ff6206c27d92bca9f741141148fd4a9f317e491154f79092215299ec1e90eb64cf2a7ad2b929e70624a78c7990ff553be05e80e6a93352641e254ed9072214c2a446598cb21a72a75c50b06ea511aa74c16d03394da60549368a9cf05a40b58026a9cb04840a654e3839a0ba413d47a18efe1e82a70c849103d537e0f0855f0176039c3bc877f0f8a21642a387110e8e09ac6678239047632aca6ec16d275d536e2af850909fa333c9aa8cc6a9b3009c0b4819ca9af1c943968706a9ab05bc0ce54d38e920ddca515465903a111a3c1c0b701b251943c154d18eae309c2af8c8d2892533e1af8cab0d921c1aa66c6930e7d532e20394c98c1e111aa63c6cd06aa531632c873ea983183c13553b18bf61d449c493b110aa216440c8883087218cc31882350b26181410094c12751530e2e594c1a5a21ea2a5fc7fb10b61522a5ec6d106ad52ee23d84f50e5a12eaa5cc7590a9d52de0b18361031150b61bc942ca96b02ec07354b38a1a4d463a38546915f2164441877f10a61f1405d860926a222bc11780e8a9630dd4613548386f2520aa57c1630d7a0cfaa56c75b0aa14b5629a92d4a9571d24a54d2b9294f1bb4a52c87d0fe9528e0ef9436a84f1d64a1354a183c6511aa4fd4290c6552762a494070299526e0d49436a9331ec44045497a58e1522a4ac7c50ef1524e360840709bd52461d6948f8f220532a46d2c305ed520e0ea850d2905522e36984f8a91311ec27c548388da511aa40c12b05e9512605d9437a572508ea2880e6a80750cc319479b8f3622b2652c1670d820cfa2afc55f2906508c6658bb306b6255c4a99437071232c41cd875503c6512c65d87f70ff61f6c42d87812806511c2a484fb09fa331c29986c7257e05bc23d84f7198a130c55581e501365124508827f01d6039c1d38231044e02dc652544983ca01fc0549480a807078ca2587f50f8232ec6138cab176611a422d8a11198209f430b80cf08ae21fc64683db07ba4eb411d9361280610c4131540388d2284465d9403155601fc2918fed21b7089c86d5437a846332c1ad8b3503ae142ca24942319962cd42858bb308d232ec5089437288a2aaaa43c6790e01520ea118ccb06b6333c65881e3290652162849446a9070e5c66794231996157c1ad895712a611a4284845b1976284466094030c2e033c555845700fe0f749a28127014e02a40135481a5820552a20d44102a951fe0da81c302a951f609582f6a8f716bca3b547987b615f2a3bc04f26c151d63a385090bfa503ea078546a6af4d5c0c45473833e0cfaa15c75b285551c630c863ca8df16bc9b0543182460532a16c7492571508e2af875b2846509c65894230abe1d6c5d98b3503aa0d6ca158a110a9e07b4555942d2862019c3fd87810f3251baa11c55f0eb6508aa37d38b01c151b60b784f6a8af16e41f6477b83d215322afc77b0e521d046668bb306b6157c66584670eba515c6588b3503c6511c65d92b909fa309c3fd87f9198e17ec42d8883257e1524318847b198a130c555828700fe51ae11a9046a8d313ec2a6455f976633343bd87410eb2157ca33c1e90a3e15324aac7f11155157e6588ccf0bee0d6c4aa8b350a1e51543fa87f910fa220c37886ed0e2e1ae435b855f0c5d51963038cc0a8c7078405e86070c66221c3c0882301d2112402f83cd07f5) (q (ReplayFast.packedGroup 6 0x395c1658e528187030c72d84331cf5030e27d8c8b038a0e8c39581b70e721664341848f1cde154473584bb1c9605f40614e61a72e080a725c0392b5600c464582ab02361e1441683cb07e6398473384a10a7611d42818d988ecf046c33a86d70ecd36de3508672992305f4acc498b86da30e2454c3a72af502fe05f87dfab1e392c12e8e7a817f55fc05f476782fa0e8c061c1830726395a05fce050062322c15582030f5e56a474088a90f16322c15580312b56046c08c81d11b6e0e8c1cc83a5074e1a0c6a2898b19f63364648953102c604843ef81af018602fc3b348a9ab523a0464582ab1c0a00c410187af0f1656ac1d18119023656b472b836d030622a473955ad99160b2c72981471cdd56a664582ab1c0a00c410187ad10f61ebc3c595ab074a565cad48c2cab2f1914acb8e4eab5703f407d8e6b2b42393aad4cc8b055619cc01881192b520c3c72955a98062322c15595a7874a0464ad2c13b0661568e3a18ab2ab430e8c1d2959f8212197c154559d87ee566e01c83caab331b5c1c9559787460e9431f864305520424735559590ee17fa001c003000a091c3de8292ab27098473d559181e609faac7c3a3074e5602ac6cc53060e30d2ac5c655054556263508028ab0f168402183d6ab0b00c408c92f70401560e2d093a8aaf300d4a9f55738c9a03fc23b4ca1828e0462645cca11c9e55cc645557790f61eb2650d57719170e941d3957919160e8c6508c190476392cac0c09904a155fe2c68e7aaafb1914339557b8c7a0a02abcd579074a00a41958e5306120c345d35579aae6393cabbc2b11c0955ce1d183a52ae555d60e281b702a955ce15186551c0a0b0c7405571809e086aaa0c4c52a8155be1b988a2873b0e7435e8864aadb1f643f954c58cba5312ab5c6bd0dd955a684382c323dd559e01881faaacb074c0c455638b324bd2ab0c75b285d557633c867f274d33c639284bc9953151455786b2915322a459c955d19521a0c678555f837613e2a64c0c7299155764548b3906f630e2aadc07f19e704b40aa4cf199f60e0461c48a989f6147c291851919ea33ec67986bb1152079467848a98a4633ec28c8cf30d76147c67a84fb115233c655a8c3903ba1d1c33185fd0dce22ac42d8cf9098e1512454c52319f6146467986bb09f622a461c955b03c233c2aadc7470cc617f437388ab10b6151c2348cf199da01fc50b48a98a4633ec28c8cf30d761d1c27d866302b2055417d812d19e230e42fe86e71152226467c84c12a31556601682310b220aecaabc06f2652080296ec1cd02064b72aaac1790da613d2a24c7472891554e06480cb004d55460b581692a9f01e40398026aa9b51441d8416182c20622aa5c1630d7a0cf2aa4c69905f1551e27e840708b649a2aa2c1e108c653baaa1c691024a0b6aaa0c1230d1a12aaa9fc593078954f6a0486f0aa774b0c013829705e954e6347830f0d5554de8068145212154bea97937b18fd54d66b584611a9d54ce26384c1096e2b3aa98c30f02421a3c16d552fa6f617f46d5552daa5a480435292a2aa5b1a843549204aa572b4ca94d3a51aa9549ea938c7d0a022cb2a93c4ff0a1a2c92a10c5c5284154962fc86f0aa4704dc25f549d83ba5272a90c4ff14c1503e35d940eaa3f07740a6551daa3635642638aceaa3713042618ad6aa331a343564103820e040c0e6551789061492a8ac5fb0bee32225bbc5090a1613f45bb5513952617dc5474aff8bf62bfaa88c47b096d543e284850b14c154363a681dd098e5272a85c1db06e61d2418983ac9477542c524845b1475542e234845f1b0554263a486bb0a0652a2a83c3a302da0732a6ac0d70c2e5352a82c16d06ad534612a861b29a1513631180d908ad332e0928cca994b0d7c11d8ca4a897078c11d835f0d82059ca25833f0fce1fd23dfd44d04c509ae304835f0476098c3df87c30f8a1fe413581a328b1540e9b3826aa9bb0e24a6e550183c6512a513c45b08d2289a2eec16d2771176e2ed85610bb94d5e0e987810f324d5aa7fd2c701cd1e863d080e6a9fb00dc05554eb88f612eaa6dc041042553662f78256a98f075c23394b2a9631aec3764b7b8a12143c5bd482190422162a56c1370979523e09684bca8931514a0486ea8fc31f84390540f8e8e503a9d7c47b0e5a13d2667c3c1077e13ca666c1ad01d1332e34882d8998f214c2a34cc18f32061a65dc7230e4e32ae27b8c27837a21fa3cdc79b03112846096933892af06f427b4953a5a2218a2afc47b25f912a69688802805312a46138cab0abe255c4a98a1103ce00a466080cf0c2e115c65d83dd014e02a4a6c4029895200a46138cab1962116c6654a11942200a42548c27195632c42348cca976b14dc22b81cd07ba2ed2658c1e9295932ae6668c27095232ac50881e71962119c0144cb18a9a332a655cc27095200a4236877b1995309e2548c27195632c2613c4a9184e32c62918cce984f309c65884a909f61d242fe93af1996078ca5486bb0a32331a9d8d48f07614ebe28f84a8995732c41bb8c2697670e8ca634b35809a0202254c0b1195612a465580b119622cd4014855f0a16119c22d8ccd19763304067861708ae0f741ed94b104fa03cc9b08bb322074074113910299574ec4a248cb1166a52c4658875529d633349d884fb166a07542af94f529b6057c0b193af1955) (ReplayFast.packedGroup 6 0x36ec10141fb8402084c0a0d2cd0f51023e04781fb02820b5c70c82af0562384a16bc593006a382c74b82bd29323b4a0a0c1fb011e05043da8cd1059e00d41d18ddb0f5e1e2c6e3873307461cac16b8701072205f408d80fb1d5a10cc75747b59c320aacae087b49c33373c6edc593006a3b4a6e7c593006a52620a0c1fb011e0502146c74f075a3b143564141851a050471f428d851a33446ed8dcf1f6e10bc7bb4dcf81f6164c01a86451b9e57241014dcf874e373cae64ddb9d5e10bc7514cd1ab8a382c1618eb08f6b1ed471f82b11d5d1ed616b82b12b850b5e71a84331c7d0a3616583a5065507ee0478e9b017e38640fd82d71d6e0ac4018828d19a23b4a146ce9b1c3203ec15880310f5e1e2cad341fb817e0e9c0fd82272b22376a0fdc0fb056200c4ae78f1f1e160a3476b87b5275207ea3dac0fb0f4e1ebc3e7878b0522046c32681831e0a1234788428d80620ac407d95cf1e3e02fc3da83a52b1e3a1c66882010f4e1ebc3e7878b051a046411d814718320b2c75b55cf8b22191410082911b771f3c3d347b59b761e9c10085570aaa0a443da820e9b771f4c3e78dbaab9b00c42c895c90401572e0ea94f4ab930e8cae3c7af0f5a1e2c43d811b192219d2ae2c2b3056239123d2c0ff0f49570e2198eacab830e8c0cd86ff07211e96326847884b3394c433420b817e0e8c1d3820b04121e943af85df01160962a61c3a3183630741b08b18a753096cac78e869e3305140374ed3874e08041018dcf9b9e09fa762c7fd113d1f5e14987d70f4938963a786ad1c1f227c3fe83b09bff1d3c1d84de986f23112022c08d008a00326e3c19b071936ee1078559052136ce1fa83ec811f023c2c98cd18b1a3c62047c08f2b551e560098021015d190600c80ae8733004c01080ac828310bc712408f873202fc04782251b8e02fc047822501ba0e6401a82b904021ebc3d6878b0eea21ec9d48141017e00d406e8225057208043d7877527521e2c15c803501e656841d183a51bd237fc07e865502360aa40be849b802600840594141ab420e8c1d280f31bd203f43219301023219cc33a8141061e0c8424d836d19a1126e33195a105120e8c1d2830f064233440b1849b09f606243ca87e5067a552c3208674811f0e647078db31b8e00d4ad083a3074a57046dd8ec5011e3b4c32a82a30556530aae0d5a126121262047c2c3011e08026e3c0dd017e03cc6e39329808256d26d9c0bf044e36cc0798dc6a6130e8c1d293289b6702fc1139309058636ca984c0f326114ca632a82c705454c261d28dd31bfe0b1c1954db3817e089c01a95a11b9e080c0798db3011e37a26e7d58f017e089c0798dce8733383cad08289017e36fc7828e1900624c24ad593292b86023c10082272b81023e32180fd077202fc1cc87a70f5e1eb4416878b10f611dc23c9301023219cc33a84c50d1a048c35d850702ca07443a186b125a6227402087f1035e1d7c04784deab87037401895c3017d4ca606e8289261200c405f93291e3e0b1c75b95c3844a08043d78775275257060798ddaa75301040a18068a6130aac16193289d27190c9844e818d4619ca707ce811d2600d41d980bf0b4608a41d295c11b8e010445988011012200c3e987770f624b44109806f266e4ea4181813b05560cb470755c1806a02fc2d18229078a200c96895c10b913a4e7408e93006a02fc1149499266d3a4e7408035017e168c11483a3074a0e9c15582c305420a8c010863f0ae6195412c8e932b8607fc12e8fb6ab870ecc3d388610bca3eda740c2891d020aac99482c31c313a0605f82291d024cdc0188e189d033a046ed83a72b21570631283a701e60a12740c7a925a21ebc3ba80bf0b4608a41d38041005a3a02454c5a100861724036846507a902fe39e872b017e22a2adfc62b0b9156f60368dfba76e17226e7cdcf04ba37ea001c337000556ee2d085c8ab7303f408c55b7a6ea0f12adac02f078a4dd403655b390221e8aad8c76110020f12ad7c765101d56b61878321185956ae1d3827eab534bc40a555998c4a1722acbc04300dd564e01881430462555aabfc5730d0d55ee01a94c3a9320802994c3a3074a3c7cac58e9aa63352640ff4e8180da4c642e44e7b8be2029412c495392a6172a725c5e510c102fe72580be9ce7003c1e54e6f898e3632727c583056a393a735c833101d399e2c394c3266d396e57984fd15f1368e2618da2949313142638a3e9487290c4ef84c31491395e99481fe9ca714bc06381ae9c9f19146db4a27944e352c22f8a2a9c970e941d393b29c0b006405640bf817e38126e5c14900dd322e2c380352932080a3efc5a107a11d9e271934e818701441f640bfab561d9c3d387cf0f5a21ec64582ab00621ebc3c5811b02321f7c05f80c31d0102fe05f81d519160aacacb86750ce60de43a483211cae0eb472987f7058a1f6c72795310521030e01895ab19160aac0618e730ece1ebc3c5811902361e9c3e780bf1cde051c72982cb058e395c7278361052619342468e6a8fbf030c73985930b22396c2488e808ecf1f7c0188c8b055655fc10140c381863a043b387df111d1d9e0618e812b2e1644ad5803119160aac3d787ad0f1621ec3b340c3ab5600c464582ab0186372c73387af0f16046c08c81830286392a733cdcb006255fc64582ab04060804ac982311c97)))) (q (q (ReplayFast.packedGroup 6 0x71c0dc8155064e57a49e08e629c871f542d085a30b7e38f435085550ab219cc448878b1e5a03f4b0347d58b7e2bc42d085a30b3a390c9fa81450faa1264afe95e92a43398c9fbc04f1c314fd62dd83b69e631a842aa855927e9390e29a85330b760f049bb83b70fab16842d185bf1c7a1a842aa85590ce6222c3e7859d028a57f43ea84d92bd2398c75093c101f654823eac6a10aaa15649fb45bf8b42168c2aa85590b3a14d429985bf1e5a0f049bb848f0ca63cc426c8489006603e400d83c5177a4e0440081451cc6378475087cf2c0916feb0185bf0276390c01445bf8b7e1f54b04560b8ede1e1ab04c5a30b4257f42aa85bb005a08d410087af0f161dd403780092c111f5657885a10b4615642ce85bb2bd2398c9e0804f1c320b5475080ff05221f543c59609876e581e0188118ac0716fc57885a10b4615542ac859d058e3cc401880fd2c0604643c287890f9e1eb410082352bfa57a47318ea12c0b54849e0560382760514afe95e90072398c645c04f2b2116fe57885a10b4615542ac85310a6a14dc26c8f3101fa00cc5de83c510022024416878d08ee046c26184c50b7e0b2c3418dad19160e0476e93c71cb116fe39d87290a6216ecb0285bf2c0558162988baeac0718f46644af18b762bc41db53f5806a4fd2b00cea1278e3942578c1c70372055c2d085a31e2e39540a386a90a6a2bb4299853715e24db429f4f2d8a6a14dc73693c71e5957fe9c0803d00dd57f629a85371bc24f1c6e655fb8b42168cac48f169d7b0b741954e558a6a14dc75e93c71ca957e63e9876cabef08a411a8dccabe7026412a559181e60202aabc777102552be02095569c8714c429a8aa5954a56445534aa58982131c55243b7876e390a71cc2dd05450ede29985372bee38e442585871c5252bc7988e492be60edc43192d10c56171c3508e32abeb14cc29b8416a95f178c2f294af1c4538e6afa8e2d091a123c71c84331c3957d6425873b0e5214c429995f51c3a124471c95d31c46134c31e8e290c56368429d8e32abeb14cc29b95f4abef4db471155f5a6da10a471155f38a6a14cc32186452be338b4a918e0cabdf21ac2e355ed887a3532725c5811c9557ae18995df82961e441d645f58bea171aae1c5a30b423c5aae0c6430ce54b8e02092e2a95f578c7045497887a2bd2996c4a907893ea62d18041045e08427ccc58726593e262c381fe9edf10f42508ada9ea7078c3aa83b126924fb279ccd9109862bca798c5350a6e168c2d08e07278e387a29fc5350a6e168c2d08e65278e3c9229ec463017a0784a4b80e889b314d429b85a30b42135e72f93c71df1110e29885350a4e14cc29b8d4f1ace35846ac8445088614fc29e84d909ae129425193a29e2f14d429b8e71278e3cc271ec5350a6e3a0c9e38f409bf314d429985371b22101c6bb4da38a6a14dc2d185a11cea4f1c79a4cd18b26334257ac0490b4e0f52570c64315ea4c02425c84b1e2e574cae1484b9ede2b8429a85330a6e4db47a984231f52122c4258f991b463e246fc84072bd23ce425095c1109f131c6bb484b95c23e640a28e3c8fdb1d34325c54509bb2abc35840458c8a1e342c783b3056a214407d86750ce607440b2864b05260a4428384dd06da0484425884f0fb61fb43ce9531008a52ba6d1cae10a6214d42998f991cde368c6c84e6f8a6214d429984c51cdd575609181dd09861d1ca058544a5a70c8c96955c3abaa3d4a7d9c05127012b867d98ae11e2e574caef4ae1abd63e2457095c3038e06e47cc8155094257a479c55eb9f66574c7a9848b08563ea2af4c5350a6e57a23b2c765100957a602883f307d1579e06e827eabcb15cc24455e38a6614dc05285f1083d578632a82a6abbb1b5c2925535aa6a359a578c5310a6657742038af0abbb14c429b95dc95c32b847b755df88523d4a570c73b0e5214c431e8ae108b6117457b4ae18a6214dc56f80c588ce2b82060c0c1018a1d7aaeecadf09822b8aaedd4a50dd14fc629a85332a452bc657884c115e52bd69f8867494b32964aed8af10a1a2bd2aedc5010a0e2beaa60c0c72981570629a85330a62363429b8d7326da5702aecd3910229575e26595cf9086200aae1d5c32b9d540e063860f2a0557562108f6eaba714cc29b936caba314c429a85372ba228fc22d8a32aba311a429885350a6e117c6b955cfab9e14c429a85372ba235cc22e8f6eaba3573c2338f6eab9f14c429a85371b2a35d422d8f6eab9b50ec1d855c9a83a18d2ae2c7530755570e39d87290c7950eea1d87f8ab83101c7a955298a6214d42639528ab4f0b741945591898a330aa91c3c126ed548616a8290a9eb0b0c10054a980a20fa2a4dc50f08d6074c3a28379293653d2a4cc6d302f20d5aa2bc7490d7652a2325c64b0d7a0a4a9d4c4c70a121ab45578544a59b016ca2b51f1870e4ee252cca592a42296a524c75723e1290e5248a429b6f160c6db48358f1620d408c84c508ed3ede02482109eef16bc70c4f1f84de4d82788c5ad07d53c2e2b982569e0b20d43ea4ed78e6a18f275bc6a109913abe36384f09d5b19b42fb85c69d471a842e34e9b84aa3a5e2b593609d0f17c420e4e3f8b42010c1ea4e3588f239ac4494e1985ba0882709c5a329b5382e0a293989bb7051481d4dc78d021c0a6ddc69b2a45334601a82028f6b03fc157829305af) (q (ReplayFast.packedGroup 6 0x36e604c8256998f1c9c397870098cb075c0c34ae183aa52da567c309060e2be23cfc74d2a311afe42f87fd268d1a9e01882c315c1134e3228290894b1d340ee94ed2a810f3e22d8c64808f011c247853f0b76574c24883cf2ac61a9c2528f4708463d82252c48f0922558c35383b72ba6128426984a51e8a10ac7ba44d3838e14c429a81b90a6605542698de5028a2b9c27e8ae889a714d429984d315ce39bc6fc46a79f0a12841e684011ed6129607995d0879f011c2488f952ba63d2c2118f66808f16ec02383b6821b1284ab940479d32161429f8443079a16ec01983c510121e343d884a51b820fe402393f10caa0f3c07c80fd0f3e043499b82331d8e0b7434fc2c705490f3e9f8858500660f1440192d1100a2114221853f079a13645de82ab079e560c26684cf0b8e07e47b085370c8f118462b43cfa7e2071c29881b90e6e331a023c53f079a16ec6e083f9094a0f3c74c858500660f14402884510121e344008647177a191c221804f0a7e0ac40238ea48c8f03e43238ace808f36e44168761076a136429a85270a66370c75384a1099a0f441eb84cb1aa611dc34f80c1008e14ec35f86a69b87191c0098e4c9b83129474c85851b8222a47554dc1894a110c74c858527e23e0407e8bbd05560ae475e8eca998f3af40ab953315a52b3e07e80fb1d4d22a607d8f248f3f047408a82ab01f203ec3238ea70caa0a9415c82dd1d8d191e29a853309b7194c24444a582760f3c6458442879f3a6429f858500660f1440487b10f1a0f342dd83ff079e129427d84950a6a14cc1e0937709b637c475582b115e1136e29986530a6a122407c83c126ee14c40a381451baa3744158811b03064e946ec82cb196912961e784a5091a3e540a28df4894b0f3c0dc81c702aa14fc1e685bb07fe3a642c28033078a200c96888090eee200441687610a6214d426d81451bda128407e84a51aa9136e3b080330b0a14fc6f8823511523d9a252c1dd079a136429387372a66051426185c71bda36c41e884770c0e11843a886470c92219466343cf8372071c0aa853f079a16ec1ff8e990b0a00cc1e288090eee1e3440085310a6a14cc29b8acf15a22b345698f2d1e6a0f3c07e951b1f010f3e1e783b50a4e0454060875f03ae059420584a51b8637c47c0806b094e118c3d044a58a4e12942508dc10f3e136a79ac1b9038e05542988ad30a6a2b3c246951b1f293cb629a853309f6140424a81150ca603e42444e998a7e0f340e385310a6a06e42dd8f0f27ea3a646ef83ff02aa0514567951b15a53a66221804f006e393429f83cd0b760fe273ac6550d0d39c601892f9040139a615c8b869ccb546441cc8391129396615c8200991700dc6454db585960cca3b4c2b1057a3a62221ce711cb21da42218e5e8ed316ec1db80350b0a396429f8db5076a136429885350a4e14dc1e28801101220144018761105a1e3443d884525a23cb473a8f351cca39b4250847708ea351c6aa83d70c8e1afc06080471cd21a9e08a84cd0d4e05940eb81af0ed2219c429843f0a8d399629a853307824ddc2468e649e6b14d429980fd01f639b4a918e509cd3396426c85310a6a14dca9485c71e6a351c6aa84611cd13cd629893a49e5b396429885350a663cb46a984fd1aa93cb629f85851cb214c429a8533094239b41e093771ca203ec9d28f2585622ef272cc53f079a16ec72c83f89cff00041e24e659ca2393c7414e59aba6399429f8e591cea124473f848b1e4a37e2221cf2d0886574c7324f2d8a7e14d42488e7f1ab2122c792c4a11cd9110e29f8db51cea110c7928e8288871a842214f25aba639942488e75084639a278bc88f270a228273fce830d4239c272cce7f2ba610ac7324e4388ba2fa229fc5bb0a7e0eda26bc5350a6e135a29fcf170a7e57f40a282350372071c0aa85310a6a29cc6d1ca6f098229da29fcda31e52368c29f856b2bea3c942128f3c9b4703cc29b8535278e39a472195e31b45390e39d81cb04f609fa6d1ce65084a39fa579c2bd1cb114fe7d98e630b7614fc57983b68a7f16ec1db853f1c864fc47968da31caa00c4119858704021ebc3c58f17194303f4650453f9f66398c9e0853f1cc63cc60278e5b806e393607980848a7f4fd401b803105620b54731804f0b763ca4079808102760fe49c195d31c7a3c9424884231e6913662dd859d0b46168429f95fd1f6613641db4da39f66548226cc5a30b4214fcafe84d90b3a398c579c2b10572390c9fb8e548a7f08d42d185a10a7e390c26c85bb05620eda29fd5c300be136415585a10b4616740e385310a6a06e429985370b7614fc72a815b02922bcc3548ad71c7a195472693c707fe124472d8da29c9b071c39b8e6305ee4e0400d82a48a7f570c02f85a10b46071c0dc93f5028a055429f8e3d0d4229da29fd3f509b2195415e85a30b424fd426c82ab0b3a14fc731855b85ba0a9400d8e188a7f168c2d093f11e5a03f4ae1814500561364155855b0b3a14d429b93c7270257fc72c803d00361db43af82a70682393404995d30a7d390e29a85372c012bce15d84d98b42168c26c8f1695e308d410047d580660f1440087cf01f60a44a988bbc8b7f55dc10044d98b42168c2df8e3d0faa3cc426c47d58b760edc3ea85a10b4616fc71e86a12bf62bc42ce8e432c06122c2998af30a622be427e8da2ac07) (ReplayFast.packedGroup 6 0x51d2129c5eb04a55bf641e87faadf71174203926cad931464b64564382421a3cb2156f98d061c0a48fc921123e15f2b7bd4dd17155bd61ae8b8aade7532c41187faade307541b883acaddf14bca4986c12dad56a6090868f2b515bb61898028add7145c9a656938d065a4ab74c2f505e604cc9b056e382ea09520c3c747021e14340c3429f8e5e1cd414f96e305f15b9e23e84baadcb06ec9755407a80e1512b71c1bb06b15b860b68385052a0d52b0bc6832c2d5b7e0f981f705e55b762f595f2adb71cbc3938702830f07442a2885710aa1e3c3cb818702955b66397872707161c0ab6bc84910d116a62d485d4adab0f64b5f4e998c3e3a62b69c66309315b465948379190d5b3e499857cad9b005c01280b2ad970dfc58e56c989023ecaaefc1db2bbd5b1e397873508fa19f433055df821e0dc4aef558d98a61304625493387820ef425b48c5ab5a563232fc1f70782197c2be48c3918623142be4931926224cc2be492d925624b42be56c5832202cab61c3092c255b0602c82f88e1f4b1425e46b388fa4e82357c6b30e1e1abab5fc47d096d5af623e92fcad7707b42a956b981b607323ffc1e306e21ffab5bc12d29d55ad604e8254a9c3524ca7094caad6713e40dd84bead63048ca4856af88b62b3268cc45b1a3158861909620ad5b5ab4190831514f95ab6541831b183939c607e8e70ad570de459356a998ba116c62b47e18d7a1f82a24c7430a12131c0ee94490e2a4ea2b53c51b28d956a6ad486acad4b0d0412956a38e9a1522b50c29526055a7e09b82f8ad3b07740ec89f2ad371d346034bf589862fd2aa1c05108a51f861cf86910fc2550ab4cc1b109e9591eb238d64ad2f079c79656958a1a0de4b0d56938a461c12b48c29523e15a3e0dd82f8a70304849c047ff8a161ffaa1fc7550fff50fc3ff568d9b0e116c6d4568b8d1a12b2b44c7510a915a1e3ed82daad0b228ca5294b0ad07043c0c556818b42399a9dbc043276e56eab3fc34d039959f6347830f0d6159ee1e386850b3559e608281ccacef131c3a6814d25e21ab2b3ac13705ed59ce01a82008107006c041567187121c1aacad5950f55038e96380e29f6f169c7db52eda5da550ab37c1b3097958deb1b8c72acdb0414b24566b83aa0de4451566990921fd2b33c461172d59960b2879b2961067e1a082ce8317062c0cf818cacc700c40ff4dc78e5e1c9c6e354b3891a4bf20c3c1a7030d502628694b328125492b30cda915fa130c6cd565f83360e5ab2ec74f2921596e1918ac6acb30e14059565780ae08825ddca7517a60c1c5dd549183b65242b19c0972c65595698582f89a5734ec22d8d2aaca7130c6ab565182f20d62b27c05b26c158be02b962eaadb168c7d487b38f661722523c74f03b655b251cca3908b6291ab26c1db2c970eb476286b0ac2f1cbc3939616ac930d0c1535647898e35aab22c1dd098e1a3c090874d0a92215cb21c78f0fb622649c0814b056a1ab2b20c76d00d958fe3a186690d5958f62638c7ea7471a3c09093a2ac771d340ee84c70a9138160078e04ac73116cb104a89951a13045445637898e13146374c73952232042618c72ac6b003cb145633831e02aab18c7b710224cd2b17c2e3044158b62629430ac57053c25e561983c65862b14c097031e02caab6d5312ada0eb2b13c30914fd58961a38256ac43076cb1056238bee30a2a05d40b0a9158862639618ac3f066c058561d8a4602c2b0dd3ed26921ffab0cc755297e1ffa9dbd3b700d9585e28e8700ac2b040c24444dd89ba1522b09c68f0d6158461fa80511e21583e2318c68ac1b2abc2a44c458cd20c548e4436786ce0dcc1ae8c4486cf30e41b38c54ac132e345ce83631715581604c80aeab271f64ac9560382020a92b00c02f00823ea4afcd5f900d957fe01b80aeabf72e642fe8c0897832f5c1b58bc0abeb01441f555e38c8a03ec14955c397ae0e0458355bf81f6134aacecb9d16060de45c65593912a1ab2ac1c01904a938662b2856105ba386400d82a88f6b19343da4e818b063a02aa5c5852af554f62c095be9d270b04749540f89fe503aa99c2b92b2554963a29524aa530c9c9e25383856a4e0a79ec1051e7923360eb88cc95e3161c578552181e653f2252c4c1094939660188e5894930e8c5244e538742394aa65c0c72995524e0b39492aa370dd4a2a4f99805a3e62709c22f1c2553e61b6954aa85b0754a1654b383ae52ca459c3b311651ffe3aa87fea57f033c9c94e798a664afa221c4431cf1237ea7c88df12ee0d8447748df86c60de446f54f992ca26241b688e0a9db0e3c1cb94c782da0d62a1cc03b287152de2c783c4a95b138c20e53f78d3652b29fac5a90b561cfa78fc5af1e3d4f062cb959ca74b165c97a53778a324dda9c0c68f05b1208628a8cb08893151c4108448a6ef11ec7d952f98ea217dca9e94c69f6705bc27a4f958b620faa7c2c05503993e060f380cb03993d1e7a382b1058646ba7a3d0bd056641ea766c0bf045208947664f3d838206fc79ad4c5054d3cb629b80cf0399271e0ed814a919b14042a248cb919623342be479f89821e7a4dcc9b90986271a792cf25086610a490d4f25a41a10ac9034eab8a5214b46cb4e998c3615f26fcc72f10fd37d60eb875529f122d63aa88b49bcb17e43a286329b8702f423286070891370605184eb0839))) (q (ReplayFast.packedGroup 6 0x185c39787350e7a1cec9ca827d0c2a19ec1c5970b26c20d6c1c387270e0213ecb4994fb1a325aa47ca976f0c264d7cb6e859b131e078c9e595010ff6145c23e971b0fe1263e8f890dd1fa519ee30b872f0e4e1c0c6e3867b2df24bfca7d97412c2e263c22d8996a5ff1cf4397873b0e6a007c97f56f991fa23fcb0b56efa856221ab49cbe317962c24bba8bc2ac2f1cbc39387031b8e54d633d93e2a8770d84bb94a5fa082089c88d4887850209dc311961701ea1cbc39386010e6a176c34196930e061c04b7c970b06b613ec28b8f9514be54a4a4796ef110e50ec954cbe317be13045ed48878bb6221c95494fa94bf13ecb4986010e6a297cb719762a87753eca1d971b2a695e56bca979aaf3b2e5c9e58b8caf2b08c4bca579ba1de089c802488797c22e3c2fd8886af330cc4162969eaddf5bbc68f57978c364d3cb9754fbaf2253eabcac2251fa950ee68e8d671aca2d5c2e2943aaf27116c6a6578f97c62f7c2638a6a911309dc140488797962f845ec8b8f08ba5d94443888910b61ff49f6951b17be509c58450dd846a089c86e4fd3a9f65e3c1148fd308423f42bc8c235044e447abc7d02b084240eabc6c04126555e2e0209786af134a7c89590550082161c99557878b1a4cae016932b04015e168b1825b24215e0e12d922aaf03010c0209114aeff00cc9ae577d8b1a0802038c02d00e15dee12e90dc99eb33d45a5571d84ba3f7a889c0430082444ab77c39b1ad633946a68d5f2dde340259dcb3b168a311c1b48cec94b7296cb8e48c5918a2a0aae4c7512b915de62338d1ca8774aa43a9943b28a95dde3e294c099eb33d41b48c4e96772cec1ba836118752cee58f835f16755dd63a7977382c6572ab7cc72f0e4e0e1cb7c5627918a589c54855a9861e56a2a4fc751293d5c9e0ed83212ecd5c76b93971caeb71d3cbad83b0aee31c9ca294c4198822ca41af8b3eaedf005401180b2adc75b8c69057639a4234746238abf1a3e1d340ee949f88ce17eca4f56afa552359252fca5b14be1fec42d87992eda1d549e594a12ec6131cb57576d96ae2b8467f576b88ce22d2b71d6e3157d297e52d8a5f0e9e4ae267ec1db03aa294a597c3a90ff61fcc3cc87f10fca1d3c59795cb15c2059467e5769887a2642bb3c753076134ce69984c515895d963a98632ad270e2c39787272d255076a0e8630a97f52fc9a356e3898e34729a4c1e324371d542a493492a012cf690d8b3d06be2c9a317c7530c5d59e60a2907ea7731d4c317943328b131061ba83611881486e1ba8361187d47c664a823b19fd2b3e9f396e32771297e52d921b05f6297c8f893bb2a0251646d44a5f94be2b3ca808375118a2a4290dc3a907621d4c90d4ca599fe35746528c94965f2d5459d8b2f194a2c7aa49cc5d098e2a1290dcb7f06ea3212906d20d085a108c903520da43610849064d0f877a0eec1fd4a5bae4e076c0ea8a5a96eb2dd41b1837916792dd668a836116f92cde084849894bf2cdc1838a5e968359e415447f18fe21e646878b651682524c5ba4d0f9a1e0622567cacf19d15d8e2a3976188ce5a32bafc1ed0e4e4ba2b67c6b32d9d58363a684c12c1a1e7abaec5170e015d6e76286aeaeb33b14b1f573d8092084a989c743098e4c4aaefc4c52bbd061e18d84c7030d46f68dd91c7085246f23eec74f2e791f263e487dc831b043c0c6575782ca53cabaac45f1b015d4e15e90bcaea347ac35091eeae9f479c94686a3251158e61909638ae9b41fc158918cae97078c2a44ca98cc613ec65447ff8eaa1ffa071c0e30a8d13763a6868d09821372ba4c19503e15d1ea78973685eb0a5417a8354acdf59bc97457458d1e0c24b254e579cae01bab6ac7352daa3a62ba1d247251610a49334c9b8986326a64cc4c7098a3262521c13b14855c9698584948cc34104b9291e685330a6433054878e5e1c9ca43447d8e6a12dc499847cae83266422d8990ad671cbc39a96b2ae7f0de4b3256afad5e2b4a5a9c45b16a55cf63a18d3eac931cf439d873505f20734b2496798e7a1cec0809678ae771d4c1d65739898e265ab9bc74f075959865a58cf506da34fa575d6612e6e2bac57b5737898e13146ca4aeb89822baab9ac5b107dd5cce2fb940e8fc314b43f057318caa0a92b97c0cf08a534ee3a6874f1a755cb622e8b60ac971d3cb25572b81960172997c02d265d59363a7964cae53347c6b5832115a93396346868f19c95c9e0f181d703ba2942b92c14321695c8e9fb951cae4316c41f3571f819604cc02e552b9a862d341b68cf6aa3b5474a95470f92661c3ab8cc74f2e315c7656281d11695577e09195deae131954b8456f193462664260899299271304649418d86e25bc4a78818cae37130422d8d469a5734ac233845d1a515c663a48dac9a1f05940b18d0eae2f19fc6634c4586e63112a79c1d506e253ccb7844858e5e1cd42bb8661090a009ab8ac5e908355bbe3a796eeae27025c04a81cc93df11a422d89eea63b1cf439d82532d6a4c72b88c10506860a82b15c5eb04a957d6afa962aae1f02840e6570d9ad613046ab4153a582054a8f8c29523e20bd60dd82f489270f041dd8492ae17003c00c80b2ae13197c24c4d199a323472b83c98308b625eab82c1370cbe0be2b81c1bd06b15c063a184c70a121512b7fc51f2ac11486290956088fb11f49f1547588b6) (q (ReplayFast.packedGroup 6 0x1ac2bfcc51d0a955fde1ec93392feb070c22b554d83be019c074d54d01d11e46a8f8791268d5a2e09184c52d155fc61ec84009c1f1d44bf8479f8e9a0c54707879eafe70f64a2646358e3618d2bf8c1e108da1522886c321268d2ed6011841c895f12bc067861710fe4afc29b81e7176a14dc30b97f10eae18f49d2808e976b1ce42da8bb5255e4d3c0e697ed1cf12ed63ab85631197176431e44af819e4afc1de861710fe14dc3ab852103ce0f641ed863d0ba20fd41f8827d2c9e029c05494d129ba023cbf884af0ae615d434e92c3176912be34483cd255e4d3c0e68e79023e11c432b92dd095e1a74173812b2f165e54465867b085e4432bf8c75711621cfcbf7c6c7269d12be47888fb11f20d7c47d890312125404b7e84aeafdb12cc02c83ecafd7311c18f8c60afd316d439f44db83e609ea1f4c49d09b6125202ac05507d153260ef92b89047183ca64882304d95f9eaa680e6a5ef00c410092f702255f961e08494afc7181c08e57e1810a012c0288456afbf014404257dd897a290abedc5230e115f6639797d78e4618f2beac5cf0ba202d2b2ac13727ee4bf4b279654afa7148cbe8c6830e115f3e0958332af9b5304a64882390461f2aa01d5032a01011e023884a823b1d4ca0183aa822f04740028116acc30d8c5c04b7596ea5982be5c02b07891a9e2c886a69d27162474947dd8e9a1f72b73c6932dcd34ee3a58d3aa7030c3c9c056bf8d265afa2a7c1ed0a9d5f2601794b695e300b457856c98d965b22b53c6c72d4d1ace34986b2aceb1a6cb3a564f8b72593a2eec3890bb94b761de92dca7531d0c9d4483581fa20d2a71c3a729c55ea634182d2ac6f188c30b8280ab935724b444cd3af5231ce639830d063e334a639ccdf060a3482544cc732c6e2a22886c225221943be8f5822921dd472e3a68544937310948e5492d84ba45aa469d6a92f41232e46589b911a5232e46588cf098a26ca465c4c70982232a461c57d118624b42618924af8f119c22e89a8af8b17a420b57c397c2119c5ef5705ae0a4bf2be0c14f03995efe6018bf1098a29cabdec3d927ed5eee2628d82af7348a41149100af6f43fc1149220af6b05343c883a8af67013cb0057b18e5e1cd425f97af837613d2b33d667173108560248214af5b442c114924a97d72fac721c4671c850a660798298a25b2e5c53184c7173533a618f8af899ab3354182831f19d13f667ec8235044e44b22d9c5b304395eae8808227203534ce6998d3ca83f1d44a0f8632af532f2c5f18309176d5e9e5e58be3064229aa6d1cda317eb131c5fa50fba1f65d9abd2c4c717a95e8e12e91468bc7178c2f2913e8c8f317c3238c5caf43311c45a8c5caf3f0b1c17c579b971a2e6c1848b88af1b2e3453183211735222680690f923aa2224900578baf1608c41128fdcaf17403411390f8af13414c1148fd6aeeb4484113904698d331fc22d8c6897d72fac22d8c00accf599c5c8577388ba360a67accf52262089c82d4cf5846a08a47ee4b3d967a33d2bb2cb112ec70dd45cc56d997a22c3c1ba8b96a8b343eca2c4cd59a7a0c3466a561997a22ee41848c02ac2f078c0eb8b06a3bb2e34b0c8b96a1f750ccbb250f1988231427eccfd90452415a82fc231044e43ea7edc0412bf1373e6e78cd09c173f6c198447d9182240c2618908853311f414c873d0e5e1cec39a80ed01ea4e54bb98683007611f430b873d0e5e1cec39396d90e0658a4b8581cd2f16382c9b197889c17585c39e873b00761cbc39387032c520734bc596d92e1650e430c96dd08fa0aac200861701ba0f34b9a81370966229c7059005201a10948014e0baeea5d8c8ee90f120be5a4c705578badb25c2c23e86172f1604b4bc4578b8e5e1c9c38196d92e16585c23e86170e6a5e64bc4d7350801585e01d83bb0c3207ccb00961700320e2c05957738e5e1cd439e873b272a100aba0c31f061a30b27efc2d31fb70b7416842998e5e1c9c7ed82990d031c0c248870685331a0c34085a91fb60eec1c587270e5e1c04b85976f091600ec059943908fa1004140829901320aac06e82650c464e9cba0973501ea5af467982c5114e5dccbba900f1fbe3efc801900d2e3a3c5abbad535165e16442c392a2aee74334876969321f63c5c82f57639b8e5e2459790f285331cbc39a85b30442580414c93a69fb71a042d48fdaae83188c9d396c72e693f6e201847c9b8f5d046e38233044a3f6a6e3cdc720155d061188235044e43dab8dd35b084210bc81e56f98b0e16342c99256addf108488c56018b664d826e3c2291f992d061148e668d0311f41e38680911308bcb0046818d020a0431180f5111203b46e383872db2159423e83fb2e165cd439a8cf316815a4e87c825d219954d6113978c96835e64167967516814bfe3228674a3e300245de4fcb9fde08a47e54fd390f63e56321867496a72d4c80f82291f9d2d4e113823522092cbe113978a910f2f6422d8bde8fe3161c971467ba00e089c879447d8e7a1cbc39d8735110e4e5413e96ef0cf60e2cbb796cd0fe211f24c7cb5316ad1fc6340953488fb1c9c397870109f6221c13e86150e6a1cf439d93952dde19ec1c5970b26c2185c7ca838706b6184c9af96dd2d2653ecb548d1908fa145c24584b70fe2078c9e58b2f2a3a0bec0ac47f19a9647c46ae90dd080e3f9a23ed6ef110e) (ReplayFast.packedGroup 6 0x1c9c3ad87591aa635246af8d6308ae17dc1f185d31f6139f6111854b27de5fe427d8e6b8a5606ac3898d1b1ac62d541bc95ca99cf339c6af4e5d836a4ba43ad8c9d8a5e14ac64e8d49019e339e2358a28993b14ac6af42238a5614a46ae85290a5627042978d790a5a36341e085cd10ea4fdca268ce7193a11fcb6a845108ae070c04f80d7301e009c11183c917f2081c72e842f1cf9393e22884530e6a391e0e184be92af1144229872f12ad309e27884f30e5e309a71bc179291538c627c81bd08a538867a884211e293856b5984508d971b2c367857c9bfb185c43f4d8b8b221b8c15f8f949b0f4c547894cf1947e11ac6ca4847819e115a415c0431e7e39ac1e948278a5a14a46aa46938e6a112c25f466f8b561a4c2be45ff84de593a2e3ce0119e210bc31585830cde17fc2188827105616843ef881110e2171c350848b1e1920ae2458ef6904f160c7c98fa71e6517fe33785ff1c0119be7008cf1085e19bc41588270862362a415c52d0a523c3478386a1108e1322413c66f19e218ac700852f0a5210944158f7f1e9238c479f882f105a209c445846f1d260374774819b108300ec04d80ac905738043508cf10c56160c75b8841108a210c416886f111a3cfc2e385590ce60b0c715466f99e237f4700842f0cde20ac70d466f99e210c47008dfd0b9a4bd41f98d870cde3ada6feccf1085e3c34218848b1f2537ce06b80268bff37cc4208eb71e5e17fc7bf4df38ec220b43ef8f3f1e55362e7c98f831d6e211e7da8f3e8cdf2104423882d0f623cfc6c5848b0cdd362e7c58e2a9b0f37bc6f98eb7091621047238dea99e33e7467885cd1c0214b429486a1099221043b087df1e76361c6fe83f32b35361e700852d0a521a8426488470f623e2c7204cf19e3638042c18e4100663ebc7ce4b659086223243cc52f0a56024c2f3840c90eb14bc295852d0a5236341ec8d789057160c01882c31d6e210442388430ec21ec444687df1cb208047278ef71d7208a474e45ff8fbe203c4198f3e8b9b3b647008eef0b9a17fa353c19b28711736af786a7084a08d42e68af1270e0b0c7109439033638522e6d5ef0c56109401d857f0a5e14a43d787a910564b4423785cd01ba1a84a0b8f488d4f18ac2128431007614bc2948f4d013619bc3d7882b266211ba337caf1058638da2ffced90b2e380477786a70bfe1a84af7852f03561c4c337875b28c618f42a593ef0e5e185c27d961f0e06362c5b28d2d0dc2572a337ce011db23bbc35386a10a523aac6b38e011db23bbc35385ff0d4257bc2cb85630a5e14a433783f31b06185c9c9863d038633c2337c40107b24d7c2128de28bff3bbc70086a11db257bc31585970bfe35ac297852d1b0e5fc46cd45ff9c0215fc76c8eef2bde1a843158431084a4c9c7a680f32c3e3b7c13086e1057e4c8c04c8e890bca17fc43c887510f64b4433785590b8d1a9e2b195ef007637bc0798431084a3e4c7a4961f01361d9c77480ad1efe1b840be86a71c6157be7ce8eb71082211c3b087b10fbe3cec720803b05862bc46fe8f5b81e63d6a7d3c5a10fbe1a843b095ee9eb70fccbef4eef9db2165c7d885631c023d6c0be8431084a3e9c7a8876703363e1c71d8eef0dc21a9a7adced90076165c7d880b3013610947a84ed98ac6380429785291eb6608c78d84251df61d9c7838f3f106e20bc41687b1104e222c76c846f0bf66092c18c3d9257d60964478e1a9db303742b187671e0e3b640584eb78a5a14a475b58239eb63c4cae7c4311e35505e04d80ae9eb73d6c2169315885e3eaa7d7c52d0a521a847d783c49f170b0c5784f5b9c0215fc7ad8f8b006610bc7204f5b89f6158c21784211eb53ebeae784c8851f1914159828e9f47505c1e24f8b878a505c79f4f5b9f563d5c3b38f8a81e303c47964ed98336386c7498ed89e7f190c295852d08e5391e321852b0a5a391a74ece9d26e23972790c09b004d391e41684729c033804c118f209c03391c7ad93c11c02165c297852d0a524bd47d183f1028a3cfc7c6c4cb008621043b083d29eb73d6c7008e471f5e3e347d18fb98a5a14a40a284cb30523ed641688409eb73ed47238f5b2b3660c47c68faf891660927adc0390ac63ee421884251f5e3d6c04d934f0a324c52c18c3f31e7e1f7c7359828b05f2114407582d812a026c43f47df8a5e14b43ef582b908a132a72cc2331cb160a6295852d01fa11d2c13c04307a560967d784311f71608e2178fb8b043089c994581f8c9a0a42c0ec07327695186b4494610959606e3a88546b0331b842c485fe9047031c411543f83c650fa73dc2531cf621fa969c1d900ce4b4a743c0a51d0d604602d9810b02f07b42a6581587161c22c09c015004602ba953d2a7044541e616182b320f160462dc83eab01f1a5c25e54d986925362c06c56b0ac61762c05d4c505456026287850316d1601e32d86570e7d60162d78220b0071944327873eb003191407f84d31e0a11dabffc6c906b1506e9a786d10be20d5a765c37725713b2602f806702aa2ba271ac1df06be4ae23c8c0c7283518a67658ec9039913563aa81e307621fdc44c868d0d621fec42d854902461e44190868d0eaa078c294839b08c218a47a983b10fee1fcc3c7883b10ca271cb4595410c92135407e80431c691e461908790affb1c5c37440e983be03a2bfdc68d098a))))) (q (q (q (ReplayFast.packedGroup 6 0x36344da89b31bba37146cc86790d8e19fc74c8cab081e15f470085290a5a363c4da89b3044637146cc867f0cf214ac6c68ddd0d8e3a64655840f0afa149c0de81c9089a13d49fa8827091e0fe26e2cd8f0a5a14a46ee852b1b1a088c6e28c27091e12126e2cd8f0a5214b46ee8de31c4236542fb8e1b136626d42958d8d0446149c207844b148237142cc98030af93886294852d1b2a11ac51f80cf0bee14ac6c6822308ae1cbc5208fab091e143c7d98b6a9c3714a4296861f08d6355451f83db108d378e6ee8d8f0a5214b44d989b50a56363411186171ae2378c5b596c902de37cc11186171ae23774520933f0b9e4bd2700ce0108ad37ce365857d081e13da6f1cddd1b1e14a42968de31be63246648850f1dd938061ed8d549bef559c01880fb272d37ce294852d0446363c2958d8d1bba37beaaa8deb891e29026eecd8f0a5214b42958d8d0a2e14646cc8b6b1bba378e1c08c6e9bbb088c6c785290a5a14ac6c685170a322dac6cc84fb0cc61c640d581a50e2636fe3cd86ea9b1f152c6c785111cfa1e5a6c7c54b09f64ba49f781b3036a18dc2888e7d1cd5361e1118e41085e124470d4d7582f21b4c1aa418d862606326b8c5950c792da61d88a459d8a1aaa276c72d096221d225fc1c90386149c39f84bf077a0f8c22683d90a52265c24386ca897f12fc2768450948327946c34a358a4e279451a873f09d2361a51acdbf085e37124f2c42d2b9d26de30f83e308ad255ec0186530c9e071425d48bd885e18ac78a448784461664242c8bd1eae108478d429d8e6a2da438f422384460a74243848490570f649c94487890e0a741118725105522f6212842f1df520ae28894eb036615322e6c7270e4a5fda2e3c56d0ae20f8c670449383de14442a64487853a088c297852d090e14442a5854d0eb607bc6ba846b1465121e243829d044617342888e7d0926152c3bd854d19761d6c0d881b503de103c9a684570a5a171c2358d57136e51e22e3c52d148a29044f285f70a1e3eaa243c29d04461c9c242c5110a950a76242829d0931121614e8d710446173429685290782121423d89b309023a6422884e3093912161e0829d1ae228d411185c70b9a14b429483d907b626cc2408e990afa103c43f81b50386033c2438e2107ea2fc47648de30842377214ecd71146a088c2e6852d0a520eec14e848507b20f744d9848309020f240138e990822034c43f4485877614b4294847b1366120c24083c909163a644ab8457082237ca14ecd71146a171c700852f0a5a22f46fb83f1053a37bc7bf882b1e5d0a7629685291ae228d42e38e01117a37dc1f8852f053a20bc79f8deb1e56010c1e9880f108a132c0a28e2a853b14b42948d71146a17342e382231c0222f46fb83f10e3e210c26484cb053a187c2d585cf08ae36540e180cf08d65f7214ec52d0a5226cc1f883bb0d9638c41e4852d0a5226cc1f883bb081e10442be829d29aa175214ec52d0a5226cc1dd802702e65bac6cc866919860a7424297f5021522f6297852d07e60fdca268f371f0e3cfc41787d107a24cd42ce94771ced121e2968529117a28fc1ec848719c135c66c78d710a5e14a44d589a90a5a35cc51a82230b8e173423d83c91a620fc46fbcf971bee3e1c7dc8e3a9bf305cc0134d8f9b1e088a6c9c46b1b01363e294852f0a5a363c6b94d718a5e14a42968d73146a088c2e68d711b1f11ec24c4d718a5e14a44d589a90a5a35cc1f980391a6311ecb5f951109721cb434b81bb258a15f420a84f8946b088c51a847b104d338674c845108ae103c0e1980f0af92ed60dd81c31bf213e25b4c72f0896557c25d4a358b9a4bd424c49c3881e265c2be4875837a113427c471f897212dc0e1873508ad088e294852b0e3e27042978d790a5a36344e182230b9a28d443a96d52fea12e251ac71f119714ac2948d5c8e3f39f438f87978a5a14ac6c987971a62519cc048ce08e3f39f411187190a5e14ac0d287130e3e12ec9d081b30a9a4ba427d875b0a3e232c6938b5f15ba35f46bf8d7b06420de42fb83ada94e0eb2465c71f044612ec0d992e90eb612dc2e385cd07b20f8c2e98fb125ea171c2178f148e3f088c39292e9036612e40f6854b09f64fbca2986970e6a39f42e6852b0e3e0f644658ce68e3f14bc29581ab034a1c4c6938b5f146a2b746be8d7f06420de4ab294f1075912f65da857c844714ac2968223097a1c7c73e8d928e3f088c296852b097a34c42e38e010e3e06943cb875b1b1e519c5b483791ae21b7c9dc4d718a5a12f429582230f2e34c4670c52d0a56519c5b483790eb6363c38c81a50bee52aa3cbc52d0a5634c42a5945327de13ec51e8b6906f233843cb87f5285933860d59564897b39742e6822319c212f41ec852f0a5635c46bf8e7d8eb25fe26b8c52f1cba17341118ce1097a0f64295946716be349c1bc81ab0e26143cae544bd897a15342a9848b0baa0fe225ed4670a5e14ac0d581a5036606d40f781ed097a1c9439a854b2ff2115c27d8d7f1a4e35f456e8b5f146a0de419097472ac9338673e92e90e4e154c297852b297235c49e983df27d6070c09b845719c2349c6bf8add1af60c1c19885f71d9d35c62b6856b0a5e14ac2968d7109120f6c010841d08a139f6297852b0a5a06cc0da93d31ae20f6c30f84569cbb088c72e85c70b9a14bc295852d1cfa) (ReplayFast.packedGroup 6 0x136a38ed2fd25751c669fb964f2ce91c4e14b82f08d67165c2d683f10bb11a4e1038b8a8ca7168c2e4465183b6077c4ee434f82560e9439f834f28f9193e09583a50d3659d439f834f85f20c9c1a78f3c8b8f119c63341ab8a6a14dc1f881aa8b7f3dacae98f4f084a3eb22a5c4a12b0d13b604c930c897f16442df8f94890f119cc0d411d8e9217e4bfe811c890b1eec12243e782de07a428a819c872302ec3d0430b874e188439f429d8596055a111c2c9260506ae2d683e6834b06ac111829d034a0e442a681b1091e0c2a1c8c1ab0a220696111829d0922069214ec391053a4db424241a58a5e0a7429581ab1a4e088c3318719034a1c4cc0b877b0a962b745af875b0eb235f46bd864f1afd113e28a877a872306ac2888a40861713d4391854a83570a74111852f0a5a14a46b9844f090e2d84276839107be0c2cb0883f10b7614bc29585291af226ac4d486cb0a5a35cc331871903560694389847b25fa338c25f8adf0b8e19f433c96e7197e36146c181bb021e0dfca9c934d113a13ec66044bf88f6198c6c1939f09ea13ec28b81591b0a0bec25f8d288b8f14a4297852d1ae614ac6bc847b25fa338c2dd86630e321c4c6c19539112a225c3ec887d27020a242e381791a0e0a2c65f86831b0a12541b684fb0dd5171e4d589a90d9613e427a93c909f6145c1ac8d851a0e0db4375430b889e0a74297852b0a5235e44d589a90a5a35cc276839107be1b2c1f0822308f6171c201830b15be4e8403f87250e6a28dc31e8d928b8f12441e484f502ef05dc6fc430b8a5a14a4297829d1ae60e442958d7909da0f844d589a908060c2c0bb8173006e009a185c52d0a5214bc14e8d73072214ac6bc865329d61cd439296e708f64bf4671830b089e26ac4d484ed07be1b2c2438b61044613d427c851727923614343863d0b8e0b2c6c09499117a1942329c5290a5e0a742968d73072214ac6bc847b089e26ac4d484ed07be1b2c1f08223037604c427a84f90922174c20146519a0e0db477845d3806e3c822e3ceb9085e3b3a276c52f0a520a746a58529053a14bc22789ab135214b46b9852b1af213b41e48d3089db113c14e852f0a5614a46bc89ab13520fec2968d73006e34c2185c30b17d1121e14e852f0a5614a46bc8519090d12ee0969352890f2904227852f0a520a744d589a90a5a35cc2958d7925ea00ec9bb8d3107be1b2a227c4870ac60a749af4391853a14bc2948d4a853b0e441118599053a1c9432885cd0ba612ec391844f1482138c9d093770d0a13b2227c48707230a743928651126612ec2e385cd0ba60e4439387230a5211ec4e1844e8ca314b429485d30ca626cc4da84bb07220a743498cbb081e15f470d8d950eae0a7434984bb0e46088c3288deb1f6519461118693097637bc32846938ca614b42e98529136626d425d8391053a1c9c391822309221234227840f0afa35542e9829d0e4e14b429483db08ae0fe406785cf19e1194e2e984bb053a088c38c81ab0a5a14a42cc85951aaa100c52089e50df2366434285191b2e330c6c38b6b06fe4eac08788ab15d21e6403f9565147d194629485d316ea14b45b58c911b31193e19083790c9e576cb9b45d389760a7439182230a2215340d88deb09e912fe1bc84ea89770a7429584bb0ba619443ac879705f612fc2e68ad10642346a328c5290a560a746ae852b0a5214b42e68d8c8ba70a74295852d0a52174c6c685cd1ab9174e2e9829d0eb21e5a2e9c29d0eb614ac2e985cd1abd174e14e87590976088c33187190a56069438985cd1a36358c2e985990b2a193c78d8fb10b8a552c1b989e509d5193e11186630e3a0694389862b16d1174e1118391053a1d6425d8687055614ac2e68d630eb6327467385f7136e07bc2e9854d1f6212442e2954b1e3512fe09693d0897712ec295852d1b2112ee14e852b0b9a35821c8c29d097e1d641c884bb0f2d13ae37594a52e6d12ee14e83910446194c39387250976070c43f8573269d12fe1c882230ca60a7439387250a5614b42948d8d097e112a1c8c2230ca60a7439184eb2aaa13d47d981b10376153411186790cfa14b429496e71b322dac661850f06fe0e4477644eb853a088c27d86f90a22146433e84eb0d661734276c5291b0e2d5c569810f196d13ae38c81ab034a14b42948d9916d6330c6cb837f0f364eaa227c45110ea21fa225ce4708ad0a761118d8f104e0a74329864f0896393c1ec88cb176a12ea225c223053a194c413852712ae112c38f429d89da121c11184ed0b2a4cfc2b485630ac2194422788271b1e149c29484e309d613a438f829d10ea0f646e28d650e7212d428c868508d607346c38b57196e28ac0f5810f15a513b641386510d26363c293852909da11ec38f83d9132d1a4e1e083bf077a3852276ce990b8e3384365857d081e21fc0e484ed0e7d194622788271b1e088c2958529091a12fc38f444f904e363c2958529089e12fc41382231bd61c7a25fc3d91ab9113e413844f08f6309a227c8271b1e19440de844f275e12fa328c40f104e088c4db86930e5a1cbc328845707b2371400a8569079628d26e2c3bf044615f42cc8a348d27209c34983d908ae11ecbd846938a4e088c4138693136e103c1df8dc50afa16645204dc5802a15a41e58a408d27194c27a81bb037e1a4cc0148279b1e088c295852d0a52)) (q (ReplayFast.packedGroup 6 0x11649838990917708c447f489b8932220637f84949093343c4a588ff03f2248240fc1db2eb518ce2d3973c8a2b13f4a7044358a46551a0f4c43503d20ef41df972e83d307a44c6851512fe145c75745158a2a5c1c4bd898303d226344ac893d09fa101ca6594e1103e20744b3884910a618cc47194dd04725f32319c89b0e1a339a28ac1e9131a3b8c21ac959050a10d43198983117614540f08959127a0efc1e0891d296a39dc3bc823b103a259ca658e968c6718cc0f4851d131918ce0f4898d1d5e25fc3198ead130514562368463130e10d6764897a83d307a42fe891c83d314544c381e9086a3b24b83443583d2260c28a89871d9e238c21a8ccf12fe18ce1df8ec92a8e25ea21ac1e91306142428a898712b224f43198ec912f6532c203881f103210d2373d4ff0a8d18ce76788e30a3225fa28ac1e913063b4c27d85151bca256449e86090e8e3a74319888110fa1b9c33193d49da707a44c18ecf11c6333c4bf84ff0a2a4a446f2c3bd077e11846f2451592b224f430488bb03c211b4a0f41e99d9e238c28f8ecf11c614544bf850303d20ef41df855119621c9c4c384510bee49844bd9291087a49e274ec3bf07821af474e4ecf82fa5b32764c3bd077e39ea6f2d72f12f5144e2898eae92b35b3475b827d123a25644c6898708b225ec1df83c11bca38dc4bf85f9077e5bea6f2c91d131a261c3a2860712ce0dac22e8de5271a22044bf887d199e13ec76449599d6e0efcb53897f123a11644bd827d130e17ecb7d495392b2254a764c5f92ad53b1621492689d730eecbf24eaf877e0f047574eb7804a005c0574ead804a005ca1380ac8a2b14546674eab877a0f0409684b89d531e04072454f8eb2153a3cbc3bb077a1e5c1fc44598c46116274ec9670d763a5e71b897e88b30ef41df80d908b13a3e0dd81b303393a2612d8261231139ee30b8450999f05bc6674e77aa8a5254a60470b81b21c2a735c1e50339397623385f7283d393e284961a833f067c1694c45988a2e1a723c323063e2b2a720c00b023138ee8f782b7244938c665b84c7154138be14a83329c57131c090830f2a3d3886b8996b89c370c6c5d3418786fe061a6e5c5931b95385634d97049c030ba4b3f4d17a5be1c7259fd52b1c022cfc1bc8d169c030d84b304df9940a583c63f4def8ac655fa6f5cc9d1bc7042497e4ddd8852477a04fc09d013e17ca209c0d30825372e01a93189b8b58f45474da3961e2c4c2638a4c9b2f11fc24c4d959b465efa6c9c5ef06a9363e2178425248134a622f8d2887bf0ef41ef96bd0af9362e22f8be89b0f131c53a4d7f819e032420d49e993d60c244f44413882621fa6bec5932af535e695d827a9a97185cb9a4d07819e37f2678d3c707f5339e0eb85010a8d338e2d78cba99c308c480b4cc38ec617548fb4ca3861a328a660c1e12d4532ee0959656995b4ffc08b4ca7971e27fc0338a84993b1a6cb4f4c9187b2211a647c1492b2d309e0208c268e3b1c749e34c2b84523eda613c22b1b9513a62f684e9083917c605285f104a92ccec15880e8cdb006420c45f5894216841da86a10c862ccc00483d7101e1d843e8887b10d6218c2fa866c9667190c2d0858909421a8423b882f105a4b444458eac96630ee402184a1001a20dc23b495985660afc161907692a7254c15882bd2331254e85182af20f922560e181b500fa0552399d45101c90b060b1836d0311082e2839664839309440698e7a837f0c1ca7241b7836e3e447cd84311ec506de0db8ee7033607241d181b7071a3b9a0dbc08f036e06fc1ad8e2f04161c14160818309223e42382c49103390b0616081c907462cc4599835f29850b0615e8e2e841738bc0e483a3074a0e9c7d082c1006216443828ed30f4e1eb43d8887b1f361b847498cad12b2329c6478f7d2b423aa407d8645066e082a382ce2f1f420b041ad808f0e661cac36b87051856122c7be46938b46254a105c20b1d1d072671786931d5256847be88951f22309c773818301fa0aac05f81c5039206dc0df803102361e243c587ad1122362c7d093090c5208946489566984f1a4c75495a1112a0b2424b48958d263aa40e281c9036e06fc1d288951dce0b146134895912a3e843498ea92b423df41558f9b0dc238bc615c6430b2200c433a95771da5303624882d0912b124404746938d26563c7474693912a3b9c64880bf07460e941d38337181a1a4c6154c9184c23e6a44ace2f01f600c415583a3192222541658fa10c8a223c2c895c6912b07140e481b7037e0e94314815711293246ac78e8f04ba3e6a613c62902ae229a5dac56d0aca17625bac28b23192dae29a94cc96d353141544b61893a52b424c4afd84ea4d8256ec4b507dd290604d977108a9068e0f3819c81d709bc74b884c81cb03940d180ea947f1d2c3fb87f91132220c31a86b0946b0e7c090879c93cb119cb9949c3818a2bdc22e8ade818b116c06249b783760d524d9c74902ca141cae548b389fa101c26fc54729ee137a254c4a9116526ae115822f0d61265e10e821b0ad6560a4abc46d283a4e22465c251013a5c3a462c31f268d22f60ed94de915748347929222912f03fcc0f4895ac4e231243ad07923420ac48554827863e596a3eccafd063a35023d0d515190a17f46d7479b8ad6158c2ea47978ade159c2ea477b8ae215a42ea44db83ea) (q (ReplayFast.packedGroup 6 0x7d41038915193a099c49b94c104523f8449191551b664afa133c1f703e612f41038915193a249449585290af215a42ba857104ce0e7434689308dcf11a437348cf83e633123c1c1f703e64ae41d5950103b60bec4848783119d1bae4df817d11be24d448986ea955b10bc87e46eb83ee246448b892b0e9250b435e81630a1a1fec3f987f50f321f9443e8c650dd653e2489c935137e05f446f84bd04ca07dc48c89170e9250b435e87fb0fe61fd43cc87e510fa53e44e6827f2ac213ec9f486eb8dd60ad433182d11225273625e8265050126fe49a81f703ea0d440b689bf11b527262a98524937f26fc1bc89188007193400187b4937f07dc0fa835102da241448c89291366236a4dac25d219d26c612f90dc91f312f40f981f5220e455c079823b2042089c47c49a783ee07cc0fa835306a21cb4b474991a19e0974883496182461d1c191868d2cee547c3719406926f07cc0fa8227219d241e13293168f070c149f0896089b71a0cc0a44bd897a1e0c49b84db120e269c23188b8920f23d413e890108c2242a26dc9370f0612f44d888b904fa033426d88f111f6242c300872f03c6241c47c835f128317eca2c4907920a25044c8890706b6235c28094a0936326c43c188fa936326c425e8783136a24da4ddc0dd050d26d64d380bd0eaa23c41af94a293631e0c25e89b106b6250447c49b1897a1e0c49b89a7017a1d54a5149a791ea240249bc783126e24224d1c35b0339267e948825d22fd1e0e25e878304fa604a4ccc377132b1424a504993871639aa49dd7ff071924e63ab863c8f0712f449c878303e615c414380cd09b603ccbb794fb1286066c9ac8cc7127524e649b84bd11ea24e44d6845b138924e649b84bd11ea5f1a3c1c1f3050e1e0c07994fa8f0712f414380cd09b61cbc39389410ae24d6438180f3128624e43c1494383e65dd23c1c92f12861e0c4e640e9817a03a2317c62f286657124c8c1f703ea531a461c8c32f71261e0ef9766928b24644c4836b12c9250e497898506be25ca4a0c1f703ea0d441a981bd0e5e136a49bc937097924fe0e1827a926f24dcc09493b927224bc2fe89cc927317ec2fb8934926f0334bb884da92230c74aa648f581b2188c26d44bd850212f447a893712765dbcc09819b2ac2250ca5088f52ede066cc0995611286008c2ba850909fa25144a084af08365a9a25ec01711ea24dc488893b0af215a42ba85712ede604c0cd8cb11286078c22d893f1a0e12bc25e8945120a17f42848991127123d613f81f3126e24444c3825d220e03cc47a9020930f09fc49b81f503e6433c0798fe111eb089c47a4937922224ec1af837706de24e44a28987126d264635e94aa931b142ca50490582f224124c3c1f703ea0e1c9f346f183de51a230ec61d04f51bbe378870d0ddd260e0eb850d239525fe00b80a929cd25ee3a6961292db27d44f884c113e5259e2c9953492b30d541a885ef2be520e6bfd88392d15129e26184a6929f09bc140494b955217e4556493d9ad22d5c2838d5c92670e240ce4927806657641e249218072021248ec75501d124160fb81f50da60d6247fc0d9019e09fa473c5cd267d23963a995cc91c747e412e91428d7f1d5435f48d5ae3a4032431c6b90d6e218a0f4c3a103d1234634783090d5923360b2850506ea572a464c1db2ecd22ee12e929c8f2f116c28a46bf8d7e5d2a2bbc1dd2815159e3a688cc8a27222c7ca44f98b0656bc44944eb86f65a0a253c123138d0f0618b832300510efe0ee970087770c7cb4a4259870a53a2012c5c52ff5007e205875e802f005c0129323003d07a63078258802f3ae41dd80172de2005c1dd83bf03d20f0446884c513910f0626084c311a907a647f8eb6802f07a4a318025002e13aa0f4c7970a3a129c27d899f134e23942fb83c103d1129e3cb84a689d7147c05644a78a2226521e0c1d50ea65cfa1dec37913650eee1e0851f094e0eec1de83fb004a4c8a1e0c3bd078212e40d989330e4a00941dd92e9094e54841fd44a79d56247446443bf83d213ec471894f09d626d43aa89bb062a129c47383bf29e624844df44a78aee159c29184a689d7238c4a784fb13761d3c18a84eb284e144c4739757136113ae4dd84fb137e22ec1dfc3730cd20c543a783bf07820754a7984eb02be059435a84f91361238e27d88e30a3a14449ea851f137626fc4d8866311ce1d3c0b286bb03aa0de46df48e3936a1d540f184fb077e0f049ea89bb0cc61a0c4df8905063e249c473837909d61af435d88e2924f0c7c3aa81e309f614644d886bb09d60ddc49340ff8c9a03fa490c1650a2e26c248ec999098e268a472c51f11c923fe03f8d0e894f0eec1e084a691c725b471b89b09177147c47347bd8b2659ca2bdc7d30c6503fe07f833705261ef49ce456f82da0d42253c6870931116614a82f305e21cb44db401f9a1e007c2bd8459094e159c687856f0bb1129e25388ff1093089c89444a7846a23fa22ccd0f11fe129cbc4401f9a1e23fc00f8459094e08cc82944a7877e40dc1de90311a1e159c2b785d71d925da48204459877a40c468783c11b76264c82584a71092401c19381e91192268c0ed874f2761007e68783bd078236ec4c98849077622ec00f832703d223244d181db0e9e1a341d887f711325b4c356401f9a1e22ec47f83bd077e47848eb867b003e) (ReplayFast.packedGroup 6 0x4da24d3c01729cd262600b948c930b005cbea4153802e054a4c0c0171d3125f600b955c92f3005caa74977802e55424bac0172aa525ce00b953a92e3005c9d3496f802e4f8a4b5c01725e502d600b80b492d3005c9614965802e4b024b1c0172589009e00b80268afb005c2be495f86f259aca5286ee8cb72a240fc8aa50051139632d84e5091125760188e6092b708a494a49518a0237d2092c4bd04ca0a0413f81252edd1f5e07d86450fad253686e8fca92930a6449c494783b65ed22b7c07f2b3504960798267033615bc0f989450ad215c409285d8928b3f642188cf491d31594474494383be0ec249bc6c72eb9230e3a788c2926b16d456e49318b0e3962495c129303919460f186508e2704bc389461b81325362209c61b082506960d28e26925306947804925834a379a491c1a51ed9247e0d28f68923306947604917834a3a3248ac1a51ee5244e0d28f42920b06947af48f9834a3de2477c1a51e4d23b60d28f6481ab005c13284bd01a90116295804491d70e7c9d140e383c2038a474c56d2e112386181964291bf07749d448dd87865c6a46dd797108d230e19095de831b076c0c645eb8bd64c7245fc3212c9922ee190965c91730e04a0447c78a124be23e1c1d126251e0e1838a468e1b1d3cb6146eb8636591221ac25d1fd50496386856f024a10d413387c303361e0c82888bb0dd51f0e2b7853b086a04943e1845b0bfa26bc4e78617192213044de47c384ce07cc0cd912f044e41623c1c783085a10c495f83f124a51e0e22d8509135d1c36092843504ce066cab089cb0bfa1c343e187f91302099c1ad87490f051c36133835b097a098c0fc823b12a20e144b8456f824a008c0f981f52646250c12e8515a1ae089c7f44125824a4cf4495412584ce0d6c09285152a02246228ac4bd03ee07cc64e8915040e15e42b485750ae21fcc3e287911246185c648891e824b1454133835b097a249448a8207024a1a4448c9501060a5a1c3fb4515923214e421a856f04ce0d6c9e58509126910d6133835b097a10d4c098521095e145411d89191256248c0f195010eaa183c06387fb0dda216c10389150ade116c2a4456f83ee07cc64e8925125615e42b485750ae213044984515b02612bc29081f70bba099c1ad84bd03e625944b8896903c6183c06386ed040e256c64e896b0a2a486c26089748a2b07dc2ee84af0a42236a21ac4bd04ca09fc0fb85dd04ce0e2c1ad84bd0a4212bc21a85150ade2464a0189228adf099c29084af071607e421a451584ce0d6c25e8971130226a418894c10f8e1f143f387f30f060ea43869472886b099c1ad84bd12a22524a01894c84cf12f413284350a2a22fc11d82670ade09fa133d76f04ce509c48488c3097a145445f823b03ea10d48a8845b11722734bb78267095e2402461c4bd0a2a22fc11d81f5086a11a48a848bf84ce5dbc4e688bf095e604a45fc2672ede15d4011841b2d4e145425e892312521e5ca13892a8a2b604c0fb81f504ce4f9c28a8973086a245c2fd88f88a2b07dc0fa826727ce10d4bb780230aea148425789710836236c4b296a712de13f4a504435aede07dc0fa826727ce604c21a94270a2a22fc1af88c3095e236a45fd8132ede099c21a9427117e2604257845b12f1236e4b8845b12d11456bb78267086a509c495981308ce116c49784af124510d621a81f703ea099c9f389173026037401181f30a2a0cdc87091ad0b1a4c8c9718ff48a2b10d40fa81f321ae008c9918fe9044e23c221ac4350bf607d412d9182886b07dc0fa826727ce236c21a84bd03ea25cc11d9436886b236cbb78267284e604c0fb81f527ce008c2ba84af08365a9c28a897112d210d44b748dbaede099ca13981303ee07d49f384bd004615d448b892f125612bc20d88db1245145625e835f130225e428a897c91b75a9c28a8928919f033c43f48c392e6119c4b848bf930a119c4c048ad89f65f42376d50126ce09b2375c1f303ea436a2b7c1f5119d099ebb784bd04ce1bac11d856f03ea22b2375c8bf0dda1bac281850912de113c4b848bf8dd6099c2fe86ed117e15bc0fb802303e6465c883923130264c8c85080dd20420ac44b38947181a484245fc56f04ce12f40fa823b115b455c13385fd0dd51bb62b786eb03ee07d44828351134e05b445f86ed12be26cc46e46ed91be07dc0fa83530e460d440b689050dd61bb427d942f11b6143446146ed83ee07d41a8816d04ce12f445f86eb0e92057c1a986b50ade07ccae586ed11ae081c4da46ed8e921bb445687fd07560c2447648df83ee07d41a8816d0046005405548db91d213fc47548c38a0e270245fc1f5134e25742b7826703e6264425e820711f515be375826703ee07d41bb8381128a15bc47046eb84ce07dc0fa89890dd60d7c1ba89770ade23ba375c6eb117e099c25e81f5121e230c1038963134e25dc11d88cf926e03cc7f048c384ce07cc0fa89908dd712f413295e685fb0d7417e8b74873b0694770426784ce1bac25e826511b609fc25e82652dfe0a02133c9bf097a09942bc85690aea07cc2b88919126a23c448b892b0e920d8ca8087f30f8a273413f82670f22248c95f90ff073a0f6448f439d803a07cc2b883ed073a2d4c7e783f1155a233a1cec017003a15c41f685790ad215d40f983f500fe230a133c7c5097a07dc00e81f30ae2)))) (q (q (ReplayFast.packedGroup 6 0x133218bce85062d1336742884b0a960c5e70182c31b9108fe74f8f771cbd04560068ea11e8629bc22184a11d0a0c5c789840b022a10f41e9803d008608fa08ac3170a6614dc08a82c31c0e388c3368f76822b3a142998537022a19b47ae440b9d7e38a211fcf771b990456742831713ba3acc7018e830a963ddc425400d901e211441988130eee1e3475084a1076a3b742218e851dd214c429a85371e2608fc7248e0301fa051401581150086003423b847515d22b6c03584cd08161924231874d15b908fe3b4831705560b0c2c886431b9208fcad38e06847f010c01688130f621ee440883b50b4e089c3d1821103fe177c132823f2d4a382276ec4431e993a8676e8e3292db00b4750953e8887110c5378e8509324f041db444394de3a1422193c10931110e76e8317055614c429a853708860ccc954807f12da3afc4f78d8a9d7f3a1475f4edd9d0a0b0c7d24ebf85863dea221ce851e1a0c5c1558ebf1d7a110a75fc22910953a869ba8eb49d0b1da477485bf03361bfc15583968ed31da47a88ea10ed2011c42582291dea3bcc5798edb1b96097474284ed806e13b2579cee9092216fa3b4ceeb0ed23a8477485bf1eda124429b8ef52c2229bc01882bd1dca3b7476d8f430b2656c23b4c3171dea3db43b48ebf15e53db67508ee90b7e124429b8ef52c220c5c53789dd1c66387c7168e0d1c3a00d42c983c510021d847a18ebf1c0d3d4615e83b69deb0aac0e385310a6a06e47758ef502aa196a77aceeb038e14c429a81b902aa3652775ceeb057a38ca768cee90b7e12447874ea19d423bd415e8e489d430afc7504ebf809e3dda75ac02d0082089c0374ea18586385a537cee90b7e11c42468f14862f29bc18b8ed505863842537c31713ba3a541558ee90b7e071c39b85330a6e19545378047040a0bdc15280211d6a1bfc73a85630b32107c75d8ed108523afa537c31713ba3a541558ee90b7e16547be8e7493bb0abc1588a6e93b727744ed84c113bd29be14483171dd216fc0e381b91c2e38441db8f13091a38cc71684911c3a3d4401a8593051214dcb088a6f1d413d460aa8db494df3e8c08643179ea23ba42df8f6d091a0c5c5378225057214d429b8f79278e38b42508e1e862f29bc188831705f6071c29a81b902ae2b0a537cf6d057214d429b82fb0e6e071c7b982f7278e3ba42df848d0a6206e429982b71efe12440ab8e331c5a387c70e84a117e22fdc5f38bef14de372c0ee86bb28e93dfe77485bf1efb1bfc75a4f739ee6011c77485bf091a0bec0e38535037214dc0ab8f79278e506415c8e331c5a387c6e484a1029229ba7bcc2b91c0d3dce17d82ab1dd216fc0e38737040a0bdc7b6848d05720ab41db8e331c5a383432a82a50922006c70e8f630b2600d470f95b11e853db615c82bb1c913dae15a93f29ed33da4019802f1b913da670e802b1bbd3d96b0596069d6b3ad470882b71c2d3ad615c82bd1d693d8e29a85371ebf16b41f7457b8af61e9a7abcf57062e0c4455f4f5794d60c4c5e54f338396071c0dc81c11e653d4615c8e329d4713647514003866e000a7a7c1552a393d360e381b902a93a8670f82b11d4132b60198cac9e93381c1138dc89b9b37c46e68ded1e87128499a4f158a6614d478995231e2a38b279ec1ab1c3d3cee2c882b325fd3cde07d8eb29e6718a46f881431c653cbe0a281471ba93cae10295f6968300c45a04e8d83b63a32270c0c70c1e1bb2251c4a1087a128c21f96d709c13c9e75384a11d413c960e381b902ad190607980370c820212790c01901093c6e09185769e33077418d960c9e2b0b0c7c74f139e1a39241598e0c9e1b0b0c1588eb29e0f1dd44da4f01838e14c40dc8537028a05544e14efb8082010c29f4ef7980a19a46014ef1801e1902777c6430c8a3bb678493f11d3d3ba6ae98ee9086210ac7a24ee99eb2108c7ba4ee785ee0be419382a69dc3142445a4edf89fa121a317c31f0b8a18ba111c2cb04453b6622e97e29da7004400c80a101020544be04b35806e2cd2767c5392ec1385670a8ec9ac9e4fda760ceb71d73213c57184c115b5213e261884e9d6f35ccbdd8ade9d5f06540444ead85520a9416294989d57165473a4e3782f21b4ca4c83550be24cec71b4e9d8d6a0d6274cd7cf05f13a5e23489949d1b048caf54e81898a5ac2730c16f07d139762fb90fa981b141c6064e59836a4ba2160c1d30a1e0b02713c47b097137d60908123137937ce09288f09bcf04944844de592ca05526ddc0591f0936ce3a8945a9ad31d1433483150dd25294ae249338a12121a3bcc16d12651c46073871128ca1de2698d44326a5250630389409a1f217c3fe910c99cf035c013451b871605bc28d8e6a999f0dd4a5047ff88ce1ffa663c0a701522592662c51902de39aa658c7490bfa0ddcb424c6588f653ac28b96e4981b0594a0a96692cd52dd6b2792df30212b760b281d709bd2ab62c882bb04663a04abb81fc948f4db404d803b287202bc9b5851903450006000800902310f56ad983d488f303f423c49cf8ae215a42ec49cd824a23ea327c1c10c9d1f363e6889e93971d142fb94b0938314442a881b329d526fe2848e5c937b58c431949b580563c622d8c5b12fd1174e18a97592add005e00b85d29367005c6f946cb802e1b2a4d7c0171a6119be00b866e82ef005c0bb49a9802e) (q (ReplayFast.packedGroup 6 0x52a477c8f231dde36f400685331a9e35846ac8d2102321d5407d800d1dd2149c44588910f9e1e2c149811702ce0d8436084a3287d046e2988d66808f007c7918eef00020034023815b027601dc08d8ef91ec6212c2c186a10ce62d94267411b845a046c781422d8002056c09d8047003e3c8c0068531037214dc65f8d8309323874a9486a108e2212c7769611283203ec77c8e5f15ea204c3c6960682b7011c29885350a6e3adc781801f1e463bbc000800d02363be40288f631096160c3508673111a4b44751862b1e39046e21e95d31df904663248672808f000429885371e06011c03f95d1098228ea023cf0308b6011629a85371d71007e00f8f25008d007e023813b1dd216fc2468af31e12003470e80fd0062581c3c487ad02322bcc0008f0f008e3874006813b1dd216fc2468f0901fa581c3c2882d0062574c77e83b90a6a14dcb088ef90942043423a8e9f058e32f4022801e808f2bccae98efd1dd216fc2468f09000214c429a85371e1e011cb08811b1df23c0c250843d109e35ca023c5350a622bcc0ad8f0f1dd216fc70e8031091a3c2407e800d1096011c26c858704522d041009585154a1e9c26282c7105a55cc74f415b82b63b420d5d2d9292d056e5798ebb0a6214d470e81470236212c023822d1b29046e57995d31dfa3ba42df848d1e12000429a85372c223be47b78f028233212c0238229266d011601e8ed11dd216fc2468af31e12000429b96111df20434024823e80033ba42df8001008a04646ef4045800237c408d80451c05046e01a8001023637c40068ee90b7e12346f6953f10121e346508dc8823312440008df10356380a000c11b05f60c5c0e381b902b608c400685310a6a14dc00081491afa0edc791811915d233c456d43b7823608c40068d7d0b2255643b480091df6010cac2884b1e7a135a000c317023608c401682fb001a3e942c882010f5e1e2c2a58e330002556218bcee90b7e124408d8231001a35f47878ee90b7e123408d8231005a00342488d7d001a3c2418b8e1d0ee61e246504317984e323c26b41cb83ba1a343f6411b823607067b395d31e9610947cf411b8396070408d80458cc606ac6ef80352a7e201443d88010f9e20246d88dc9093211c418b86450cda102c0228e6e835716440068ee90b7e122c6e48ded0062190c07e83b708ee12846f095fd0356212c26c86a11e56399a1dbc00d1dd216fc2988533106e20b43c6888b26023e540be95dc82373ba42df8e03092237246ef8f691dd216fc701848d1bda03f4006953f1b9e200440487cf0f1a046c39b8ee90b7e12346f6800d05960b1c6ec8dd106d2193414941c183960edc55b87371e9a003477485bf0e6214d40e0862915da0514724868305960b1c2488d9f1c2e0d5470e8dcd1a1918a639b8f4d023200343988531038218a40a284c31c92387434182cb058e373c6d68e1706aa0dac6894629801a3ba42df87310a6214d40e08add091a1a0c16582c716022ef41aa8629157504660068ee90b7e122c2488f8f1c9203f4250802d028a046255bc1cb076e003477485bf156e131455c848b09223e3c72480fd094200b408cc1191c7a1e1c3b78eb49573072c1db8737156e13147a684c1001a3ba42df87310a6214d40e08add091a1a0c16582c715f62ef41aa8ab90c5336541b582271b9e18a255bc7371e9a14c429a8ab715d205140068ee90b7e1cc429885350382392434182cb058e12446cc8e1706aa38746858dcd86d6373a55bcf4d1dd216fc29a8537098e2b6c55b849119e3116c7bd4ab78e6e3d3477485bf0e6214c429a81c115ba123434182cb058e2bbc1aa8ab7177a0dac5444bbd801a3b6c7728e170b264ff256ec00d1e46392424c8593177a4fc479b4737801a071c2988535037200a40aa8aa48c533c2425084d6876f072c1db86288c7f0fec2d685d4876f14c429a81c7037205546ca83310c7e33c40e381b902aa198c24c83b7001a08d4113884b15ba06ac39b80fd254a1e14416847709423c9c16e8e628e6f383416e8f48876f003439b8145076e38b40d58e1f09423754c004737805a0cc4144800d038e14d439b853705aa0be49c193c71c5a387c250980099e33ba42df848b19e200342c882270ed235f40a28e1c99e3373477485bf0a6a122c29b8e07028a33c2703cf690a6a071c0dc81550a6e3824678ccf11c0d38269c18dd585aa0cc26e6cee90b7e14d424593f10a6e33c472849dd8aca175231fc00d1dd216fc0e38535037214cc2ab863f0c8a190c0aa89dd028a1da456e8489091603e45de8eee95bb3a9c7368a6f85ba0cc24eec5350a6657c23d1c02d1ccd18a60e385310a6a06e47a741cb8372071c7088dd5039607043d18f2f0c511ee611a8d7c8f4700b400687a31d761ee43b98789102256e476348119dd2122c2df47b9805a3ba42df81cb038e06e40e08eb51caa010c03580dd0c523b0cae8848b09423b1a3d1c00d1dd216fc2c993fd1d8e12349f88ed50cda3a523b4c02d044e52ba336c58f1ed519262c48f1c8a97052479944cd8c86392a221d3df05f1102e0068ddf26ba380a18bc5350a663744a918dec822b0b54196400d801a29bc7428115062e06ac24c43179d0a387c1618f40822b110c18b802d1d42212c1db84d90b0e08d477d814500de1ddc439840b2b323c02006ce851e2a110c750800d022a) (ReplayFast.packedGroup 6 0x2a42518dd0890312042924c9f83a2082a54cca991932327a769d3e52a913b465e286bd18093b3e3a586b09d8f1d343a18daa9d874db42f94ebf89ae136424c4ebb852a0e4a576caed02cd3ade04c96592b0121462fc88509d6717e4a074de39bc64c0a753c5ad301d1b361d1816703721b32752c5f30cdd3a7e3968e9e8dab1b5429a4ea3858a0d62750c0a713513a7e2f986949d2b591c56a4e858da65942741c0372c6616fa737c527016539b600083ee896b12d4226815a9cc700041f64e5f8fda086a714c6f71c5139561c98299071939460548dd09c970bdc17c8e49858a0cca708c265097a063c0548e109c2f385c8484e3d8a1a5752719c327290138c60e0822096d70b940b341f183e20cc4171815a8d9b1b342be469796d61a5c2be4e2d83ba275a6f6cded1f8e051c82a4e298dfa059a57fc5fd15fd1a5634c86950af9290e4b2815a93b7290c4ed4e238d9613de0bb84f69c4300ec0574e1f88ce387a2f6c5ed02cd387e2348a389c3b092c2be4e178562464a36ac34702b5197632e86d49c230e9c4b288b09c1b0e0456544b580b212d2705c09d01b533de5a6836919ed1a8e70586a3246a1a9491446a38d461aa49164e0ba392471435091c0942f285c1b58a249c13025c0554e07ab7e380e9ec94b69c03099c3ab8df1930a1c0a6f6c149028643026f5cffd2cf247026f0d141227e108c8a24ddfb05a4f1a26ac09b083602cc2b5936b09a9376604b96c49bab1a6c09b852712e5135610280bf02b625a426a4dd18442269c4b4815a9b9b269c0d14dc9b01a095a0dec1bd036a06726c6cdc91b1a2d126e4c37706ea2d726dfc1970322056a493c1452f96249c40480090eee26d26dece0b066536ee5ac83751a3d36c6ae1837506ee2c526cfc2c31af936660f292d49b234724161907e96cb2d9491244a98b0e12a4add4d8d8702348a6bbc151029e149a6acc1511aa7053c0ad4d4fac5e4d846a3c23f2e1534de02085a32b79349629380ae9a27269c0ad4d0f81ea03b40ad4d0d82ca1aec6df404b8096550a685c0b50e012d063658b4099e3149c0134cdb92ca4c7a127c24f004d323e64789fe86930e8c1c383490eba111265ece31005132e6a478ada95d32ba4acf4139820204e265ac6e50dc64a62647cc8f18ad324e2ec8333066216acbcf4c8f88c63172613c591006253d25f3c64307a92ef6844848b21192ece2c6859121952e96c1784c896d345fc245917a96cb0b0c84c4b418bda107a1a7c9550bb216ac1a74b3585960caa58cc68306552c06ad584ce95e74a048d4917d243e03fc93344ef89de107a576c6cb02352ba6a2f9522877730a458c8c1d18460eec5c342ad95d20ae4156907a95d3421c158918e95cf0ac415c919095bb32e46598461196d2b6e6308c590982317255cc50d09fe2d5255bc103004d2a960ba817182e2009a25ac4b5299d29268e68147214d28f6251970a946704bc0854975840e0c349764955874a04ac0ad48cb9a1e58ea458c1eb019a056a454c3272779224626084c715cd21460b287450702141ca5889552829213e1a0930a9097035413d482384de17c23f6c05700a6056a148c031296e201443d88010f9e03ec32287ed1e76568c148481381ee056a408c34d02b51fb62c988a88b8f11742e347898b1e50023b9c2b52b7d1cfe4289391296d1cee5bb8f528e6f03649c94731898e1d34b3e92f11c551ca63398c5f0bee318a360c2c31b9d19ce2fd85fd1ad9193620d84190bda13d2324c69b026e59546f5802712ea18a60ba815a8beb4adc5d2802906122e9a000c0011b7516fe0008b348b6300042d8454b80023b4a2a3c001301514fe0008e208a6f000470045358002232a299c00116d10c2e000830a869f00041a7453180023cd2293c0012e251366000980689af0004c0144d580024a9a267c0012849128e0008f80888b00049fa440b80024e521dbc00114910c5e00094c48527000496e423f8002541a081c001020508b600094e2839b00045d9404d800201320e3c0011161070600093be837300049a0416780021cfa0adc0010399046e00098072c29011e1c597d2808b00dcac8401fa5be5342000c01f000210bc21095d31eb1003619084d480033d9c000804509423d840008045003e003477485bf091a4fc47bd8ea51c52191433684c52efd0006000884b0a7e007c00682291af9000600085372c223ca2022c045008e574c7a24119840e208a022c5350a6e351c29a85370a6235cc0008ee91aee01143a6807f14662f9c0f0854710be34943fe88c4808f11140234085898e34da023c5350a66101c6a98d910a6a14cc2988d8d0002017c774874d098e038c573807f1479011629885350a6e01146b9401f808e0004af4801f2782212c0e080851ef63ca47ba81191ec2160c2fa41199022011a042c1c1008e00049e08729003e1cec31e884b0a6214dc042862b1f761a847679772810b0704023800127821ca400f873b0c7a212c29885372d1a1a847dd84252ba63d72023cf0f0a6214d4023951d008e007c791800d0a6214d408c86a51d7602141938cb7098232d2042c01f1e46046400086a11096011c24c85330a6a2ed424480130036021429892a90bb6506472f827d023633741038c9482371304649820719b504660e381b902ae007c000849908e23bb470e82fb008e046c09d85370a6a))) (q (ReplayFast.packedGroup 6 0x5bbc8884e9191ba40b21a3c3471d223cde13e964e9e1b07cc26a4e91a57e0d1c10280bf03e609741308d4704fa51bc007805700a628f407a84d52c524544212914e9a8f03b413e80f51e3e560402b8d469cc708fc05941c5948e50e404d935f083221740cd85730aea3ecc9bb8483004e5c7cb958ced038a102a5b4c0a707250d1e1a386b3257e00f41fb803b0ba2173c06e825d04c23c345b48431084a3c4479b8a4701361a9c9af841910ba58a49a68e910aea398c2054f37a1aa45cc597849122f23cce161906e9e233f9c7f086a71fd92da612e8f2b22d2444c8be90d7005a089c036876d0ec21f4c57a8f431f6e2da421597cc9e1b0d1c01d803d0ba21acc1fb85cf02e13a1601d80b282e318ec31c827d03ea563c04c95f32b0215cc36689351a1e5cac0b84e639a1e24d64b189349787365475f9345025633b25a1c12b268924d64b48cec8c9f03d400c8023014e149c1c98935130a102a1a3c64f068e037412e8261086210bc8af90d12296066c0798fe3165e41b415582c3072e1bfc8b249cf8e5a17cc75f857c8f7b1ef401e464f868e09f4ac085f101e60374130842f084a40948849207165e0d048cd82b1214915fe07a857e868f03741a380f30c9e3caa3dec0f307f5193e12e858d1e66456a1a3c27d2b0217c4af98d0701e617bc2b9958f01ba1634130935b005a03d4205864f044e1ef402095b524120d1c2bf47bda22601b43b687610fa60f5c91b842924b50f5e2d383d70c66127c16a8cec8c9f442c21491168aff343c0008934807b4e9401e44ef84ba2cbc1138f0c851f0c8c18e8d2084130e5c1c981fb858a3a1201ec9cf168609f4c068f3703f6082410293e52766593ca3780bf0afe165495f800f007a006402b8d0f051e0b9420584ef2c525e14327825b084245da327c42124390a3e06e828f23aa496411882bb26550a3e06e96292b6a08c411ed14904b6471a104c1fb1e6e037411e85ad0bb215fc2ca8209051e444492c9535058642a2147c5ad0bb215fc5a180dd051e60841a7428f81ba03b431c863b01ea16b459a864f1e81082611e85ad0bb215fc06e8f3703f603d402f978b17c62f2c104911123aa0c54a9a420984fa017cbc58b9f0b5a17642bf980d01ba0a3c6838209074a59d41f68e63255e5c2a104ccd3176e43e410495b4851f16b42ec857f1e2200f4ada423d81ba2d0c79b81fb01ea18ec31c80ed005a273c13e980d176a4afcbc087bd051e48e48b19111076a089c5cf806d17b208f411d876d087a1d7c5e187d3248603e4319809b083e0b547568e84851f6034147834f044e259c5e5836f08424d7c90e434fa1be096c883428f805a60345da8b3505aa3d0409d8955064e0d3c035818f2cda0e342ca84210eda0cd49af87cf24fe0a3c8d24f418b7636d419982ab058a259c871906522661914148c2912efd2cd62c9833106562cd409d82ab058a1da487190650cda44ca3ded781005a017cbc58be300da2f2c3b6876f0fa61ea43de92392222475418486328f7b1ef4210831526be47920fdcf37168609f479e825b03f60814a3d946f017e4084007805700a603d4b14815a83f72d0c79b8f3d04b603cc816902101da18e431d80f5006a07ec2d68f411e8a381c327c955031e193cb8583ec9e832d0c79e825b204218e431d81fb0b5a17642ca905d201a5e2c5f186a520a907ee2c9803501ea03b45da903303f63d14703813b12aa0c9c1a7966d0b2a3d02703cf4505aa36d4199905d05560b147fc8e071f8d3d16198832b166a04ec1628f41a0ba3fe43368fc683f73f742d38049201a5e2c6698be317960b5418a81fa9e7b03cc7f84f37968609f412e82611e6e08149d9946f017e04cc0078d0f1e7a58a48a54f3d885e273a79bc25d1686273c0798f3701ba3cf42d685d90b2a10bc8689165165e0b0c8364f3d84ba09845a1827d139e03cc79b80dd257e10bc8688b2f044e2f8c5e58b9f17b21d3c18a950307553cde4e78b431d1710bc7f149cf968603d407680f304fa3a2c8c1924d208e096c91189cf007a0104a379120939f3dc44e780dd1e6e16bc9d9946f001e00640998ed59daa39ba79bc593208e5dd4ada4e8b968603cc13e89cf01ba3cac12e858d22b63a2cb278f33b042435a745c25d04c245448ad8e8b01e63cac07a80ed04fa4afc7998231044e450486b92e70b5e51bc2938ed52e153cd671483929e672f645cf84292f990a46336814505213cbe162966c9e5709747f44f2984ba3f925a1d80d04fa57ca59cc12511f90da61b48b4316720dac5a84f27aa3a3a9c2ec4f25896a059a791c3a50d36385478ec5ef02cd3c56118905499d333a45624f138462411a08cc40702313c3e5d48f0d97962f7c5ec8b9f06de500a784c59907953c0e602934917ad3bf61d28efc9e032994534831514ed3bf609b8811260539ce10e821b0ac239ca651c5f500520c7c6514bbf977e2f5c1848c0a853f0a7cb244efb826e1a6c14a82f899f7139424c4ced8b561a725a1c35f06ee2d0a1b4c37507020da467d437d86fa348c1b58cec9a0b1d5c381437d86ee0d7c682437b86de0dec1be8b509df3066c7514dfb9bf601c277ac4b1093106ae0d595ba9de70ae415d90bc9ddf070c0da81569ddb4b9c0aa4eeb81425892774c34105463b962b98db89dbb17cc2be4ea3872e3a8c1c94edb88fe12e276ac1e7031e) (q (ReplayFast.packedGroup 6 0x2f2c5ef82d5088210fc31986ec87af03741fe83d7167203742f39257231600bc12d92331c2e431c687818f10520e5c1c991b505560b2c19a80fb2546380c40643d787fa5be402183d7240208c49958be3062a2f2a1dac153208e3fc482d83b50076096c810841f11aa3c4481e84232c523be482c441f8b0e08ccadd88730f6224c47e343b5a0b616848238153076a0ff48168b390b0a221c7f8825b1d22408404d8e171f8e343c0c7882904120e5c1c98ff9083e0aac16583350bbe1f5c82e4887a0b64034277c233110d054e07a80ed03ea0264ac084ef02a62f0caf9856b2b0208e41fe846f1a9e33d20a9d5f30ad6560404c823903ea037429b8cf508de0ff401d8b3102a648042f3c58707ad13beac095f30ad617c404c81f501ea03b4748803b166a07d48068b3102a5024e00a80f30eb61d5c3958725257e09f4312809309de3ca42f3803b01ea03b406e825d0b1a00b48b591690ee2434c786842522cd179e79483fd04ba11bc11a916a8127189400a827d257e1c94391872b0eae1d6c07984ef01ba179c0498e8b1e223c3c12e858d07ae45d421291809e1f3a2c1ad8f0f1e553c4601d962926be343c2ba8e169e1f097477e840508623c4277ec4251fcd3a2e736825d0b1a09841eb91549cdb09741308fe09cc709748c04e07884a10bc90340938c4a005413e92bf0eae1d6c07987250e5613bc04980dd2df2381a70bc1bb1d46029c05489ce8edf06ec171876e9c0f09741eb91811b3310bc8b0409381263caa2f3c4ef01ba179a6a3c42f237534de4e68125121a5b7c18488f69053063c1a183928bcf09742c6882907ae451c11885e69053097446a8fef0466179e200846e89df03d407685e72be615acac0809903ea03d407680dd105213bc5e1c03b166b273c73143d7805a0f5a277c26104720ff4277846f046a2cd45e1962f0daa2f36217920e978710bc8874b35a442447cb1786d490530984af9856b0be202640fa80f501da20a401d89cf0daa405c2129014939f25a44b283309053098411c83fd105211bc11489cf2c5e1b5457ad017085e40424e7d4fb085e3f422f3d5f30ad6560404c823903ea037429b8dc708de0ff401d8b3102a6179c87591d9200224d62c68901805a1dc2237cbd9173e2f2c5ef846f17c914de10e85372dd1179eaf9856b2b0202640fa80dd0b1a0984480803b166208746e389352b7621ac3b08153139e00b42f349cf8be2273c80194971f99273e0fa900502a7054c45349358be224d40218af5139d2cc60fa96e90a6e262257ac043043a371cbc392b7084a478a4e7c1f523d6488411886d52f0e25a495b49358be240ec212904492030ff44808935005a08d42f3493584c208e449a89cf1dfa5ba41a6829506822554787865b2035273e669842f1ffd24d62f8935a9203098441484ef12025ba41a0853722092406669821d21ed20a6815842f20891ef63e795be8ee308bc69b476f866207ac72f464f859239d22f3c581276d15fe5368bed06422f3226ac07312ee2a941c9441b8ac6106a237d4c126ce0eba1ebc235276d0d1e12d902082e710cca50409384ba3a2a01ec4252049005604986b3011e3cdc00a809b007a024ca3183f50d660d1c31280dd02e610ec1ec86170c760f5c926902d2222494c0168227008201b43b8882908de14ec2bf925487af037401e834701260fd41eb827d002a17c426a978b044e0d3c59a8b431e81135606e803d068e024c1fa817307b2164c1eb84d5085a005430b809b0d664ca431d9463225644bc2bfc4e91786102a26ad775265244821ebc035007a024c1fa827d002a17c40b980f50c76185c1ec809b28c61acc1a3904720aa3cf4216825b20b24084274840b17865e2c7a28e0705ce05520b9c015013600f404983f50d660d1c2e885cf2e2a21749af84190c76102c2b985750afe0f5c0dd817902e6003c9a283ef0d3614cc26a401581261acc0478347007a024c1fa86b31d22193c1138d0701da518c2e785e7002a007413389cd121a2424bb789012c520fbc1ad96391b3223022f3c5e7068e00f404983f50d663a443278227005a0374020806d0eee202431d86390ba2173c3b7924d2486458c211825b24aa48440cd89cf0d9a3cd23b7c347007a024c1fa86b31d2200b4a9f464f9e9244822f3cd0701261acc31d863904fa00f41fa83470ba2173c0fa95810d9a15fc0b6834d273e5c2c1f78f2309ab229c198978b23aa385c6be443d81ea173cb148e6d0c7618e42e885cf2c5215fc68786cd0c9e258a1ebc0b3126a05bc687409381ea09f407680f3257e0d1c04981f3040a351c9d9946f017e003c00c87ed09aa58a46ec956127ee37940e2823b1d820f5c211843d24c10f5e8bb825b243908eebc19186838b460c12d9222812703cc95f803d0ba2173c3de803b038a00f43de94630b9e1744079803b02e20d1c06e85e7005a5e047a18093044e01b43b6876f0ec21f4c3d4823b24ba108c930849124ca309c856423b8c7618e4a4b8af5266a3edc7aa927522ee116c250823b178a242493886cd09b20f5a049d1152256446486f8423012644bc248848b22664194892864301fa2cc27a1d781005a497cbba9121251601b43b6876f0ec21ea47a19285091e4a645f3cc272175179e8238fdd206640f479e8049076a169c211843d0bce4164248848b20ba413c2c88be69e93) (ReplayFast.packedGroup 6 0xed614b8a3281274adc6514015876a04ec00a80f501e609f4049964f0c4a0374237826707ae00ec29b868119ea184c6d880a71bc9184e67a90212466441c2c386128d0311bc1da813b002a03cc13e80932c9e189406e86ed118239b42fa85810f7917d6130825d22a914de3ab863d0e5e1a021ebc46f04ce0ed409d801501ea03b4079827d0126593c31280dd2df214dc05380a912ca08fcac085f5118239b41eb87bd845e184a1ebc3d71cc514de00a96f908de0ed409d80f304fa024cb27862501ba240429b87bd19ea36c481092330c26441a3dec9010a6e0054b7c846f076a04ec079827d0126593c31280dd0dda230473687bd13622d4a3decdb10c262f3473146138b4637ea29bc0152df211bc1da813b0e5603cc277827d0126593c31280dd0eae071c99f863d2be60a64195935f05aa14dc2faccf50c260d3c2d18dfb068d14de4608e6d044e01c43b687d31c26363c731446f876a005439580f501da03cc13e80932c9e189406e835b101a33d4237803b0bea029c0c7819b1a1e4b544aa956112ca27344868909120623dc0f184c10a6e5d122fac5f5002a240413e809301da03d439583b50daa03cc3de4901876a221e079815888df005439583b501e611bc05380a9031e343c496896488df005404980f301da0ed413e80f50e561b542fa846f0f7b33cc9cf872b00023a8c6a597d688df005413e809301da03d439583b50daa593c079880d09de189406e947d120211ba2fac01504fa024c07680f50e560ed436a964f01e6203467a84ef0c4a03743ab933f0c7a185414c847d1a1e063c3de947d0bea11ba36ac0992be61b54a68856b08f920361da80f501e6055444386ed076a0054079809300b2352c31e87230eae20340ac492d88062ce2480c40319a5221e1da80f50e7b03cc679472b8e561cf431e47bd802a03d4076827d0126593c49c89491caa0a7c19546ed876a03d407680f304fa024c04c95f329a215ac2f3c15508fb016409683ee876b00542f3833305560cc416a83b501e609f4049964f0c4a11f467a86ed0f7a184c1a78e130fa61e9c57847bd802a179c199833105f60ed4277827d0126593cbcc8e4b00b2352c31e87230eae1d6c70b8d95139a242448785091ea51bb667a82ab20b63f741a385870b4636d416285c920ba3fe47e387bd10d511f62f3833105aa0ed413e80932c9e189423e86ed0b02221c46087b3845e168c3d98e129183097413090ce910f00542f3833306620ed4277827d0126593cbcc8e4b00b2352c31e87230eae203670b81250bfa243a376c47d002a179c19982ab076a09f4049964f01ba2cbcbbd447d802a179c199833105f60ed407984ef04fa024cb278e6d06b65e64725811f00b2352c31e87410e461d5c3ad8e17139a049423e94911181179e1da801501e613bc13e80932c9e189406e8dc70dda11bc453967505ee01646a5863d0eb636542f3446f91aa11bcb4946ed802a03cc13e80932c9e371c27786ed114e59d417b80590bfa352c31e87570faf2f5c605832114f11bb600a80f304fa024cb2783b50c4a037446a97a30b022404b494613a316096c9194347868e3fc2237c46f2401179e94f8537a2564154237c58712010fae89d825d238d0ed600a80f501da03cc277827d0126593c31280dd2b1e57ccac081c707d601641da86d5047e0cc44538dc71b62471487391c7126a3ff21f5c3eb002a09f4af9856b01da0264a68958f03ea03d407984ef0126593c1f7846f0a6e0ed41984537802a09f4ac0958f01e607d404c83eb2be615ac07694d101260fbc2378d0f069a03d436a89a909de071cb2780dd2cea371c4538db12e9a439c8e38b2f1ff911be4b1803b08050fae00a827d2be613bcac081b90eb6563c0e3856b01da0264a68823901ea03cc049964f07d601641da83311b8e11ba277c7251dad13860818498888315ac1f7443f87260e5c14a8358876b14d40d5c2f71c5e0be2049c01504fa1894049863d0c2a03cc07680f5076a06ac93190332dba45b439e80dd005a161c12d8771242a44540f99601001e006402b8ed48357005407983b5012618f413e96dd0c264afc31280dd26be10fc0d585e70356010c94a927b005a096c21192332542066cb85960119ea44c40369557292d06ae823905b207a161c12d8423204241640cd970b2c0233d40d58fdc887f037479e85e72315107e5e69220876b0054049863d04fa5b7407a873d076a107cb00800f0fda097413096292299107e00a80930c7a09f4b6e83b5125a03cc794862501ba160412e802d0ee2434a1dac625002a09f495f80930c7a184c07983b487af09746cc43b5adba03741da935f0bce3cac12e8efc876b5b74731935f04ba10948ba41538cb63652049d2bf002a09f431287250e461cac3ab875b01e6024c0a983b52066498c07a80ed01ba00b42c382350ee244543b78d0f07ae0ff401d841f22da58a412d9214883f560436a823f1b6248521ebc46f17b22e7c5e58bdf04b613821dac15323b634dc819926323b603d407680dd005a161c3b89115076a00ec1eb916d04b64854b148d0f1cbe0ba44b4835916d10f5eaf995810ad614da1dad26324be0ff4277415381ba054c1da83d7083e179c01d92952316096c9198f1124f6108cb148ef92541107e2f38043252a48048c5802d0462096c036876d0fa610046698bd9173e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f9495f97951d230054a3196a89bf75d046298305186931ce719873d053e09f46fd80f31d1631cc9d98d529bf71cf414f827d002a03cc73983a51bf616bc7274dfb802a0a7c0798dfa9ce74ecc6fd4e338e7a38cc9e0829f02b21cf471994630d664afc9e085cf0ba20aac14f80151be609f406e89751ba639cc38c8e2f1c9e19ea739c9750d664f049d997952f1619ec2128a89079226bc9b69003165e43b2719ce3301e60a7c7398e8b83d64ac2739c0151c660e94079873d0b9e0a7c13e8dfb1c9f03d43de4e3384fa1cf49d980f3053e00540ac8dfa9ba702fc1138dd29bf725d46a9d7952f1632e62178783a1d23ffa39ec0150f061cf45c74903a3ee08d4803473d8f061cf44a4801501e6240c25a80152ac25bfc28888f69207252409588a909de240a25ac9750e02318c62e850909691e0e39e829f04fa005465c8b9b28c62e5c3c184c10e322e4a65cc0f3053e371c13e964f0801310e2638b9692eb25d4629831d152125d618f8323150524d660a879118d51f266e38ecd043658d472f4783972e5e74284850b173a0e2c581476f8eae4cfa39ec73d28c60a7c13e801501e61dbc7398dc7171d1dbe06e8401079a593c6e38b97171a2e6c5c495010d1e1fdc3c7883b11321dbc53181eb26c64ed45c9811f098212b23b7c755098e59f43c187f11c551cf64a49463053e03cc2018159002a229c6318c4718c23174a498e4e8e03524c63046f7ab2a080a362d2bf2d5117ae11882251fad15062078d0689ab1f243c8443d8d360eda16bd71705ad070605f81c085af521c4b7429f89aa005416b843d0a820cac1c686c90746518c3ab82fb053e102c222869b1bf6176456d85951aa61c0214fc4d505ae10f42a0832b02560e340f5875704fa18f42f5815501de5ecc14f45418ede005416b843d09aa1b1417d829905960c9c1c38541301a07aca3187570dee4f5c3b586c7126a2b6c0968cf31d4e57d237bc9750dee1cf24bac7392aea06dcb088cb88e7b2ed40f581670e7a33b23b7c2d7087a135436282fb05320b2c19383870a826034683876f2fde1daa3b7c01505ae10f426a86c5257e1acc68380cf05f60a641658327070e1504c0681eb28c61d5c37b8dc10ede06dc792476f95b6023c96a45418b7607aca318757002a37cc13e807f130a55d4679840b0e021a2467684fb0ae61dbc2a083cf2c36312c6168c53171a303c3a68974879f0f3ca1f958c8a83313c5938c81120230fa1e7c541188613041e74c4398a62caca1d8c428edf341c95f982d0d662d82362c94905ad135621e946314b60b5c3ab82fb002a37cc13e8333066236d414c82c5074a34dc31e8e2f0b76135439689850d8a1bdc363876f257e24d6b54841725164a1c21592668edf593c2d696c107d91356380816709f61a240e5964b1ea6320221ec2d70716385c19942d785ae07ac71980151be60e4c1d184d502aa10f41cb946319e62b6c13e876f05960bec745849d274a50e468389349d170bec6a9c4fb096913560f580ef00f213546a94e55831e343a719c2d71c2f005463bcdf312ff03cc6cc411998262e5c6188c67023231da25acc471ea6317216bc4b501e610f416b48f798c6311c58f83bd18b50b5e19882d506660b141558db504fa0054a318d372a3a0b5c13e8d07257e17c4104934f2e1615ac1f644b586660b141558db5066203cc21e827d28c634dca8e946305aa005425a82d7ad524a3482090b523521644adf802d05ad12d60f383a5002a37cc13e80cf1a0e4afcb2788f7031e12d45984935ad5253ec8ee46d58596127221ec43d01e61b544bf47e19826319c30787e08dab00546f9827d0daa18e431d85d10b9e2d0c1958d99007658a475b8393126a3a8a6ccc1eb198e055236ac1eb002a37cc13e872b2fb210049a281c30daa385a4bfc333058a0cc413e897f1a6f3b2464e497f86620e94079843d002a37cc69b86390c7617442e786b312fe0e4c36682e701ea00ec737497f86620e9407980151be609f40f387bd2e3e25fc0768d9905ce343a69bc0151be609f427797d91a6e1002717c01528c62a223f0cc83189e304c5cb8c6f186230fc3a482070fc110f621e83331c070cac6fdc07f1685353e67686cb081510f66a785cf0ba218ec31c80f3002a37cc13e83fb087a07acaba815501da1b546638e17072624d639686cc887b09f407983fb2c9e353c2e785d10c7618e416582c5002a37cc19883a5193a24d400783dd087924d6a318331074a09f4b2783ef019e03d46cc82e7126a3cb26ccc0f5002a37cc3668b310725353e07984029a6f593c1988e4b038604cc70b95f3013215aca6883ee83972a246278c4b18a6072c5414ab98e921ba4a52950a851f0a3c55f831f15ad1dc62c18770927b24f455c8b5d0a02358a5a0d36100322d02651d0e7045247125e6c17709e52f0e80e8235245d2e7e27e850b16192da6133897f03392cc605380a916612cd6c1683ee8d0314243404b31874a25a4013815b020a0be254fc33105520b324e6c23523f9251e090894693630a94a764935893a12640c984e70a4924b6103879092070e5c1c982951c6524063a7943a91ef003cb148000901b2fe42828b0e8f7b4d8400796290fd91bb600c83ee8d03143c58746138782184c18883191591184e3098028826304c476d461386460c7c54f446f8c325eca1ebc3a302b5) (ReplayFast.packedGroup 6 0x1d403d93f7066204dc1d2815b02ee1a6c17d964f03561cec59e4a7f9a6e0a5459e84c7277526a61988137074a00546f981e714fe03b405389a907c2100253fc1e701de01d403d8d12947b2c8c1bc8c748d8b518c36249ab814e02a40c889cf1a1d22ee3a7874919111b1671782fb002a03cc35886bf147a22ec36246b19c5e09f400a8c8118262a3463786b10e9e076c34683b10fee1fcc41d88990f8a5a2c4d583cd0f224afc6334a3d81e6100407988bb9c5e212613e87c9ac9e1f223f8c45b0a1231b23f0c1e716d11f26bc4823510911ac66408a8d18de1d3c0ed8123276119aea318c4e867b2a4c1bc8a4e834f318c1bc8b1e82e30dcc1b88b2c823f2a1c4968a7e82230cf40b88015173604442dd86391c66298c3e481eb171a047ca318b9703c65d146394111867a05c400a8b9b0d62298c3e48b8d023e044406e9463172e54043f987c50cd6069a358c01502e22e345cd874f067a047c08880dd03b60c8495c8ffd238a1fcc3e2866b0fe2439a19ec01502e22e3c19e81eb05f600540b88b8d17360f3c3fb88990e9e1f8431d86390b76047c6f9827d28c617442e78b9711761ac44bd86890d1a2e243668b93064e595245dc8bb17350cf60b882fb002a2e345cd83cf0fe61f1433587e50fee22643a787e10b76298c19897fb0f7a0e945c986b1026e1a6c64e871503560a245c5833d02be343a3f0c17105f600545c68b9b079e1fcc3e2866b0fc2047c08880dd28c62e5c0d38b9b03d622ee2608cf317251f860b8801514c60bec5cd87bd171a076c1d487f30f8a19ac08f811101ba069e80d92290fe2440208fc01502e2069c00a817114c62e6c08f805f002a05c45c683210f7a1d3c1e78e81128e1fcc5c98b890f8a19acb3a411f802a05c408f81a780fe2e3a08fc05f02e200545c682fb14c6076c1d487f30f8a19ac3f2811117360cc419987bd0e9e22ec740811f034e2e4c34d8c9d03560a241638b8b067a1ad435e8d05173905c600a817101e628f43f08e8b1bf51f860b880f3147a1f84088827d1ffa089c873892b28dd28f60798171022209f400a89751ffa1f848e38b310d66089c8738a3d27652cc66a391be8fc303cc3f04a3da7ee38bc8e049afa37e46ec21791c68fc304440b885418a8208cc118901e8a83471411a8ffc88fb328c1198225220905c617d827d002a05c42a0847d02e203cc08881eb002a518cbd58cf315b511f60b882fb04fa005423e8541840a593c95f89ae88fb05c414f80f302225eaa14fc01528c61c020b8c0f3002a37cc13e829f0c7218ec2e885cf08fa05c410293b325ce51bc05f82e50032006c065840b0d9a1b2c2a081eb12aa4d4c0bd4541802a37cc13e92bf0ba2173c10280bf27660b942058b4102220054a318541243e48ac21292188e7b3f041139060879f1d3c1d54171822203cc39e847d053e0054a3197ab0a8207aca02801528c615041fd92bf0b9e174431c82fb022237cc195803b148e05c41e7948f0e5a3a921e7c111148e00eca3185cf0ba218ec31c80151be609f49cf8d992e16126c51e82d112b212443418e230fc22ddc1e74a3d862e14cc2be8ced0371150619893f7151111f614f86b304fa593c2e785d101e6044439e97ab147a07aca0286390c7617442e786b3147a07ac00a8df31d7e33cc6cc81550afa33b4093847d0a82071c4e483e8947b518c13e964f002a37cc19883331512157c1f08e150d3632740e382c7093a03d40768b3113910a7e079811104fa0a7a1ddc3bb005126c601d8dd88c930e9432449af98c2311c6088c570e9e1e449b383aa8e7b02fc1138dd6871f4d9c3c8429f8802593c5a94111853e005439e838f171a2e1c0888b9b0e9e0c541d587f70fe622643e2866b0f9226bc2dd96130d622e24344947c935f0a7c1c78111002a2e6c3e48b8d0e7a2e1c18a874f07561fcc3e2866b135e2e24277947c935f00545c683150e9e0eac3fb88990d1e58fc5ce854f172e5e7435f801508b6142c5c884af16051f260f5801528c62e5c2608b93171e01fc9b14111802a1cf41c78b87171a0a7c31280dd14c6076c18983a90fee1fcc3e2866b17361d3c3de88e102223ada335c01504fa3b245c241118e9e0c4c0ed83a90fee226441d8e8d2a325a2cbfd8e81022219ac9db47bd802a131ca318b96871f0e3c14f8886871f0a7c3de80f31ba609f41c787c928de003c099962914791f2600a89752cea38bc33d438f802a25d4079873d0f7a18e414f8df304fa4ecc73997950b2e1acc95f8e910b9e518c33d8a8902620f24b5f89af0afa0e3c05a81711d850e3e00a8df30afa09f49d9838f0da205c44d847bd81e60a7c13e8ecd1b8e1ef43ab863d0c2a393a3dec27d053e1cf407987c91b8e3b341cb838f03ce05b4bec87bd0ad657cc72a82e906b11f266e3821b043a1f2400c801b0ad615b40d881e704aa0a9449dc93b072d374e05f82251ba531ce9588b888e7b0a7c39e8c731bea00542dd86391c6605645314e33802a2e6c5c6874f06420eac3fb87f311321f147198b8e9d930814b278791257e2e42719c01517362e34190874f2ff62e4c13e8b8528c632445cb8b91098e1e444bd82051c6537d600a8df5171d3ade5c98e33acea2e226fac27d28f6017c00a8b9b171a1d3ca31807f07ea2e5c5318321098e52448798df523ad31ce39e829f1c6631cc9e085970d66)) (q (ReplayFast.packedGroup 6 0x1cca228adb025a3a9c2ec859504da01d468286c9167501ce032806103d604441ad80151be601cc56d812d1d4e1764a9481550b2e1654077849905a211fcacf95a112f205d496a407380ca04441ad80151be601cc08cc98501931a0c682407380c201fc00a8df3022225fc0f5817707aa13046798a3c80cb04441ad801500ca01cc25383110192061c0f440c9894e0c441c7807300ca01840f5811106b609f400a84af0232061c1d2812b18460d7461f94dd02da08fc25196a9019203bc74d94fa894f252403243db840e1c343e68790818f018413e807f0f92100203cc2392eed01ce03081eb002a0e3c56d8cf300c201941c7801515b625240f58df304fa01cc03c80c727ee593c32440c780ca0e3c00a8949062209f43b780c6871f019403081eb04fa01fc200964f1b8e2524a20406582220054032811f02ee05c41dd81a7002a22ec08883d5063e078c1d887f30f8a1fdc44c8f5309f601840f58df304fa01fc96d8403273e100439d84a7078e4d341ed89b286230c4418f802880cb044400a806502ee0e3c0d343d596560de4644438f80c207ac088835b002a09f403f84030802593ca7d853b1fb200eca1c80b31392341c04c866b29320a7e1b08de880cb018400a806515b604b4136c0f326a501960328060823f385c0304119895e04441ad827d002a04640c38311060a306208cc35b18460d7461f8e372d520462063cc5d182230bc62b9347040e0e3a03acc6306e6307a032c07f002a37cc6cc4061a8c6019431d811106b600546f98075189e018462a8c47150607742dd898512ea314c3838d05098e1d346544061802a01d4623801500ea313c294827d181e019431d86391be617442e7806107aa60c41988c49074a1a6c366840b18721b2c3cb8c4c80eb019431d85bb02220d6c00a8075023e25d41368a5b053e12d427d8f53018e2cf433184d58d92341225ac35b0e0e1c2436486632eb64eea136c11f095e0194088835b00ea16ec00a829f150a076c0bf8c812eb6198cbed411f802a25d403a801518ba005403a829f1ea61424631407580ca18ec2dd811106b600546f9897500ea26143838d0509f6198c06384d50d060cca063cf53151a207c640407584da00544ba8075023e031c45d81db07621fec42d84b52c763b8464440c780ca173c2e8863b0c72044400a8df3018e320c19883630d361b3461f44b59176076c1d887fb10b60ff426387f123950ff622d8c6a823f00544ba826d0d6238bc35f87f11ea501d6136801500ca25d42e785d10c7618e40888df304fa2a3403d80750d9a2a2434d811e84db005403289750c72044464886b11c5e4d1c7a987f70f1e2264424833d04da28f20e5c6bf1901019600a8065188e518c032811106b600544ba829f0396019400a84b4839731740c3c5c11ea505feb5486be80eb2a343ce8f5280cb518c03a811106b609f400a897507fa314c5418c0f189e131c0ee860d163a05fc62a85c12396061c429983100ca1f143c88c48830f00546258a83189e077462984c704fa303c8e581cb10ae312441d92bf079a5a2a0bfc4c704fa00546078111030e260c1b6817f183a215c61c8c4b0fb65a8403295311859183600a83fd1506313c0ee8c530e9a131c13e8c0f00ea04441ad83d518aa12bc624860d00ca1e443e5885b0b821512306c01507fa01d41ea8c55095e312413e8c0f02220d6c0e585c189f624b20e5ca831896048c62781dd18a6131c4ba91cb0396215c429878f0f8a0534117879087ab00545418c4f18a609f4607897512320184c188c4900ca1e443e5885b077d019610282072cea30b2030c0151506313c0ee8c530e9a09f460783a1098e246c4ba81110c4a037462589610d1a01840328509077e237c0e5885710a6216c33386650db61dc42e0883b0f8a219c3c8968b0c1a0f521fec01512ea01d4088835b09aa031c7a983fd09f6183c496c75712721cbc383466b88b62c82307c01512ea4d1c3f987c50fee22643c78f530eaa044413e833d04da28f4c188719094f19ac2538c1718da24b461b44a786f21b8c4688b1a84db1d54253818316562cb43719518818f00544ba827d1902304c54686b10e9e076cc1883b118ce1fcc30780c70f8a09b410282072cea30c21fec01512ea01d4088835b04fa03cc4248dc72c9e14dc1fe493588b62a1a424cf530d7e04441ad801509f61f84a6a87f08f3b142454944d5802a25d413e8a890e3260c408f8c8118262a346188c67040e1354a98411fa68e1fcc3e2866b098e047c53d466b982a30d4103893483d3308c1b88b2680eb005403a8c47002a01d4335801500ea2a0c629833106660bec0f48b1d0f3a312c34d81370d8a09f400a8c0f1506314c08887c306da214c61c87c503560814b27879110911e7600a86c502ff048c0ee852904fa005460783a102221f0c71e885710be05fc41d879d2d16031c1e68849a57e31220f4c01500ea2a0c1998331074a26a462581e90d8b252462a41e9802a314c346812303ce07743a6852904fa303c088835b1be626ac5b482590346535461c815f18921af40f4407b95260d8c540407580ea0a7c362827d01e601ea0bbd6ab190501ee03d833081ef0d8c61f407b8f924fda03ad4630666252436289a906620ccc088827d002a0cf453f80751092100203ac27d02220cc41998015067a29fc6f980f701de) (q (ReplayFast.packedGroup 6 0x2862362c6c513b52b6e56d8ac497574a3c114911c92e714e44b94b858bf6098a571cae3050d2da600a828086870b7c1a1815a92d70db44b54b619d0e4b7a5a0c0f3050d2cf6b1b9734967738a424e49b7852a26dc0d54b31802a2b8ea38827e95931d0c1054ac3958613045644adf88c63ae256dc9d708c62b02567c0370cce02ba53fc2bd19a129ee0ca818f02b524ae68b964e8d632bac4e1892b08ba1ac46c14a3d8e6a3a7a4eec56127f10db6080836c9397310467b90f093932e3c63085c518bd26ae2f6841693532e9c35f8bae9343126424e8b6109c657921ebd7310caa041408083d7054510762f6841c9313123c27a4983a3a6423c36092028bdb17a42f645b3975e2eac2308bb088ff11fc7ab85b3195d184e3098f0113060c84b7649839c362f52240c481093125fe62c8a85098a31824bcc48b0971069e0d38c4692ef593c1fc4975aa46126248cc3870eb9209e18e8b988fb31f6453a891917a51f6641387d892e724ac575496185a63aec16749498e5e0a64751494182622a2249ac56d13b924b61b18bc49257118475c491b9302115a48cc321180d0a3e14797a691531d3c45448e98d2a0f6a46fc49d0932144424448d187be4fda463cdc5190922ce24c82d102123ab424447a3846a1e8a458c4c31e3522b622e894091530c84740486782563b9a424c5031961207e2fd962282e30dec0b847f18b6a4b823eec0a71c211cfe019873e8f9b140c4e547cb8e9e23423e4c267198d1f162b988e88f7b1d2c763469f8caa1a7a3d2c12b11511e7e1638eaa838308140e0479d88b622ca08ec37702391e5e3a59420801b1314006479183c61e7a3b7c22f2ad91ceeb6f89728dc74b7cb2746db98862e6a362c45f08d228ec56f86b1898a35ca34bc3231445197e98182190cbd19ae15e82bf2125199e008937c8c9725d4bc643bb877610bc6ee43bba3ca10848f6438f87760e3a136c015302609b22a5c2cf2b3e126204ec09d0a951926929924708624942307cef32ad118360088f208b8335141868cd88b670c7455045218f4a3c1444b44a78fba1d1c6a244a3894e128a273ced30bb10eee1dd842d0862475225ac321160d12be18f831d15c5129e674831d064634f2251cbd118060c84539447f9eae2ea21fec52509ce12621edd6df13110eee8f691cd086647a21d6c9a12e72231a1c7d1ff23a210bc8f4436d820a056a1b3cb0917ca0de45e5436583aa0cf21aed6c712dd0cf63a483ac867353c40c543138e92576c451427d8ae617bc676816684db25bc76e41e996160de45fb4103892a040c1f4418799f612720bfd6ad15225bb462941778d2e059a03dc07b150505c60b896cb18a901965418a8d00f601920baccbb03d61fb44589360823f43fc1139016823305dc62741118c3216ca064c3190622314a051c0a30831031e2e8857c80f31b848244075814e02a40134073867a2a0a032c79d126a50fa030c3fd098e24d200ac01502220d6c0308b8d00ca01e40398b9d00ea0e940ba8119170e05b4b7a4079802a01845c6811106b6298c0638b9d00ea018400a80c7173a2e3413e8b85022214842578b97172203245c3835d06262e2c9a394dd00f21fca064c01500c22e340638b9d0a422e5c064910d173503260308015018e2e742908b97171a076c088835b0ff6216c5cd87bd02fd031e032801500c22e3413e811106b60dcc1bc8363170e2c0c5c5816d052a2562032c061002a04445c6806500e62e741ad8075002a31dc03240739be60de41b18b0317160e8c0b68cc71a1d0196030801500ca01cca158b9c80e700540308b8d02220de4b7f8b0280cb018400a8b8914c604845c6830703b604441ad8b97268e1fec3f987c500ca01cc03acb0306c22e2c364837101922e1a039c01504fa01845c28111095e2e44a608e5304720ce4b7b4065802a01845cb8b8914c62e341838111173a0de45818b8f10921ef45cd4061a8c6005413e811100c201940398c4f18a61d3403a811f0eae307418c835b1be606dc0c380c70b7618e40f48b1d03ae0d9461c86c9076e1c1c34484fb0c9507a608c8977273d061e6298c1d0632303c616832b040e24ac10d90f2823f314c60e8319181e07ac62a836706fe0e8c58e816d023230b41958e5f040e43ca08cc12b1a1d01d6032801500e6313c030811106b6046462a811f0b76314c3a681eb1be625fc58e818710ae2264a948074830f075c0bfc8ad239505d609580f31151047e00a80650d8a046600a8065189e314c3a6807300c204441ad8df304fa25fc0638b1d0b76075c992836d10ae30e444c807502560c9c22c947b2769031e00a806500e6031c623407598a637ecb098c2c80e700540328c4f00c207ac62984c1188e556c6254065822200546f980650b7618ec03980750622046408f89850d92061c0ba84af02fd061e611835d187d047e188835b0e0e13ec7a9852303d1046603a80730222005408f8171077501d603980650c7616ec03081eb0222005413e8075301a04640c384af01e64b6c6fd817f1826320461883db18cd061e1ad8c5d02ea37ec18f93bb052a2b3a0bac1e31ea613ec25a41198222005408f81a680eb01d4088835b00ca00546f9811880eb01cc03285bb00c207ac08880151176047c0bb83d503c60c7c1d8975b1ea61fdc371952911321c3461b407380ca0184088835b002a) (ReplayFast.packedGroup 6 0x27cc6c585b3802a604ca6a861707b2115c09883fb01a60f24013457793ea11a460143ada00a0514843428b851605fc1d68a6315222a3c2e285770ec616cc8fb457785160eb45478a6315221714546817f151215dc6e385b708f62a2c27e91fd091a122c4c1457785162a241d68a8f14fa2a3453182ff0aee4f7c2ca85970c1e11841fd83d9150d15de54684672f2913ae2db847b151613f445a8a82878329f45488a6302fe4fec549866914190eb6145817f075a0f04463890317310f061d6828b02fe0bfc1e0900723ee240c7cc8b9b170e2e5c3d3876109d62e4cac391d707b2599c8f344eb8e96048c233857705863c621e0c3ad051605fc54486db1b8e0f0426385b708f631ec23384fd116a314a1e0c79119010eb6145817f075a231c2ee8b98875b0a2c0bf83ad0bba0a2c1e08029098e308a1e0c28b02fe0eb41e084672f2a4f7c2ca860e87830a2c544817f078213ac9ef85950b2e12742918b27021e4244840842f0c1d13ae640874b0b7659d46188c4f03b630dc3fb87db11324e041599538878332049fd8c830cd24dec90243ad8b762e6c5c38b9703ba131c3b18cc30b524f7c2d690f323ae0eb437584dd13790eb65cb966708da211c4f3428b8c260a2a16cc23120a50a2e16c828b154e3344554428b85b200a414583c1075a332426387630b66240a1d6c2d900520a2c2e283c109d60eb48fb44eb85160f0427585dd8ec616ce9ef867a89d70a2c1e083af8bf654da16cc1f90517184c17f827f051600a45d78a6517622e9c465800d0b665fcc5d6428b85160a1c55c82d911fa422c13f8265097a1d8c0db82bd15ce470432a86fb0dea25c40b3869913010b6647e908b036e0af457391c12e625c440808d0e8517184c66f8d9505fe0a2cbde855f197a331c16c8a6914da0dbc0f188ac85b3077426385dd17aa2fb45fe8c0b06de1184759428b85b2337c6ca82ff075e0a2c66384eb0bba29dc534836f079e078c3fd885b0ffe3b7c526944f14e117766ca81dd098e2f549a387fb10b61ffc76f8b13289e2ff2275ccc70cc624cc620428b99be36546018a7318022f445dc874b06de0f3c3fb87fb0fb61e649c0828905162f144c486c90bba2c3c46684eb17f213ec23d817909e926265e8836f180230144c485f90d6a35a2499c4c7176e302a1d7ccdf1b2a0bfc67b8cc7075e131c534828706de078c2fd8467115a43ec536860119210ebe1d78cf7198e337c6ca8a7717aa33a40ee9347289e1fec5fe885b1dbd0ebe67b8cc719be32c453b8c0b17aa077449983ae99ef337c6ca82ff14e630045e8836f03b609fc45697f317d133a653b8b1303ba142c233981b26ca13aa16cccdf0c260b6266fc029175e131c53242d99b2a0bfc16c93590b5616b425b8cd9891e0fea16cc2ff1b2a0b64bde8cbd198e17ec72191ec997b29cc6008bd117d20dbc0ed88ac85b30b6466385fb19790b662dd8c0314e630045e88bb90e960dbc1e7868f02421fdc3ed889905b20acc3554cd18bf6119c8f64cc79b0e301a65ed20505864242658c4c714ea29e433485f92409260613f8265097a0a1c3b191f904ba450c9e4898117d6479a4c4c98914e52ae662191f89313198c6008bd1180a17e41b781db2ece2ae43fa8ed10d7621f45fc952502f213ec4c4840298ef026463ac2732c553106534811d14f130fe8a08bdb84ba47b25dbc5f92a6d10d611884349543480411a900c941b417c80749819302233a499c7fb10b624ca21ed52f2f1504769a387f510fa0ddc08e853b2a490bfe21e8613141a0bfc63a4a0d83f232f43098c7691c34f3c03384c714551e462e283ada016051484742ff875a2ea41d682ff2f1e13ec5f18a6b17be1d340ee879123962f6c42b88e114190eb63098dd305fe31dca8e83ad091a16dc6e385db301a2ed4a0685950c7618e43798176941b52cc5db48fda61e47ea23fc01514190bfe17f843d8e0205fc63b8b8e85ff11fc61f82ff188206dc33191f518ee1d8c5f188fd175229ac5ef874d03ba2a843c88bdb1962195473a896f198e16dc99d843d2615331e3ab96750a8e13bc1db4cb1a6062b9cad48bb68f232f8c5d486630f222f2a550cba917c61d8c3318aa117b62f7c5d48be319622edcb3a93f70abe378c98185ff17ba39d4af0850129ba2c22658ca6b17be5f0c3754aa194d62f7cbe18f188b6f4bf495d84b7097216dcb2b42ff8bb62ed461f940d0b2a17642d6875705fe06dc222861319110bfe2ed978f197a2a84b9182ff0632337a654d009044e43d2651c26504fd2a8600a81f9154232dc5068067201214ec802461b994609741308227219a186c8734ca398e6186c46a4c89a3f2097413091430c36470261fc61318ea30fc63b41358e32086cb27821d026a603a63bc76312064f9433d4c3f8c2631d461f870098eb5e3c8fd978f21160b0c5d44c739ffa09848064c6182e2364262cc36d054d313610b8074988717ecafd481f903e3092620d78f187f07e465e4c39980611b44fa4c37aece0ec469d8da8986b03ec07e91b0985f1d3c9694b69874e09fe5b4827e985b4eb496f4c199a42171468f4c1788ce14246b6436586f20d92567c015159d305691592290c56487a4adc95b2241304e15f9752982311acbaa4c0f81e62b3a525c2950d9a1cb434a824b2e06187250fca4b08d2116c50f4a4b9a52288250cca4b06c6)))) (q (q (ReplayFast.packedGroup 6 0x3141d78b691b8e10f41408541059a0a5414b884f109a4fdc02d8075050d2136075951d08060a5c1e4884c909f4f7435484c1109e16dc2af848d14b208c482b484f94ae0e04577428182fe1164062843d1b8e1b6c07583490d0604941d782c90446547457584030922123c1e485fb08ce58a4519884f05023134143484faa1e4a4236dc8a70189051e2ff8149028e052c7de825f1f810d2636d8348868f39b41a3483f84de265a36dc83f0db516c60b385b10d3920fe06281f316d203ac453828704fe09dc16782eb05d20a5c14a8e55109a0e4c01d8b3a88b303ac0bf80c5107e213c2ca93df0f365e2c1158db908b2229a427c5950baa16ac9ef82c905e6229a115c8c1045639b241fc83f0db703140bf86db0fb120fe07580c5107e0b4a426c8a7050e09fc10b82e901ea33c241fc0eb27b61e6c42682cf107e06540c78281114e09d4116483f81d64f7c2cb8b69059e229c1758b3b12c1127e78f826f2b0501ae017806a818b05fc062849f0f2315041308aa0899718fc2ed449f893e16541d7817f0bb64f7c2ea85ad07f61244265449f818a0d2616980ea818b031424f83af02fe03ac1a487911542100c56a85f90d062b623c8cdc7129e124441f88d4869305fc062849f0692371c4a7879115410d2606280eb059e05fc6e3894f075e23546e3894f069254742db848b107f273429d83ce869300ecb14827f050e09dc13a80f5080208b495d40c581d60d24062479394f625821a4c79b1b720d240cf40c58f2603142ca84b38b521ac2062c17f0f26176c06283af16d203ac167827f050e1ac4311829907f65e544148973096612623c9d3db01d64f7c2ca82cf126a176c06287930fff03ac24e819b07f6258495d479396d203ac1c3827f050e09d407a836d05520bac59d46b184fe0a1c076827a818b127c1d7817f0b2e176c2d493df0d625e54c1680c48f23100c56b8ad50b8a5e8a375c92b08011b8e11388c0893f05fc371849e896712cc68746e381d6052c130825d1bd64ad43cd86eb0dc60d262ca83490ba91c3e1b682a88d630f2443684ca8cef026405944cbaf2a14ec65443af89460ebc0bf8dc71542132c57b8af90b8a09744a79146899705fc1d7849f9542371c12e894f256910f60a481470ced0ebe1d78595093e176c2ea85ad087a0fea24fc3af0d0603aa1d7c17f0e1e2bdc57c86b115f617e41d786a5046241721d7c70f15ee1ac457d85f9087a03ac8ea83af100a2114265849f09320b3c24e952309c60eea2bbc26f0aed1c3e251879b01d61bae0a586e304ba067c95a443d82fe165c9ef843c8dc7052c12e8db925691ac607582d302fe1a6407583870bb62da41fd85ad0d621b8cb3a854a8dc716dc258849d27b638a2358c17f16d22bac35886db8bf65e2a358d64f278e4dcc96f8287013603d427089a08d33176c1e485970baa16ac9ef97950b520fc43bd828704fe211c06686b104f60264387467784663f12338c6770aae19c21d7d00d240a5f248ea42ff87f65e54145c6e3278d05fe075817f198e0bfc1458a77075e1a0c2fd952c875f0a2c53b82ff02fe331c07582ab14f217e423385092a5a198c45c83af0d52255c82d90c700e2582c08b43afaa5a480480691ff2122170c248892723a90bfe0bf8cc701d60a2c53b82ff0d4a0ebc34185fb0d310ebe53b86a5198e3654bc78a790bf20ebc34cc46725310ebe3bd879b0b2a234445342ff82fe3344663428b82fe331c1458149028e17ec7e3428b82fe0ebc663417f894630041d78a72829737b4a9b40eb85fe0a2c00a80eb02fe052c803869923ce1b6c234817f120647e48f3867b002a1bac3b1c45b14011bae8f385cf29aa10bc9b091cf07e2513236dca8d00ce280a34cc0eb02fe052c14580150bbb17745cb465b802a17762ee89e689d7281c26389d282970a2c00a80eb0296274c54682ff225a2a240bf85b3150e118c27597948aef1c649d9414b81d644b40a584c702fe0a2c00a8a0300ce0bfc54485b3200a054e22f8c66829703ac8968a8902fe0a2c00a82ff152232045038067002a281c2d9900508c631aa075c15301d6052c30989028297184c0a9814b14e60a2c00a85dd13a103ae309865b02a6052c145801505fe19ec2bb89d5154e47e48f3825d08c6450c55194d501d5196e0a9814b051629943098577802a18ec31c91f904c209748e085772285054e3098152879f47ac11a900482a7054c0a5828b05fe0eb41e7865b08d200544ed85b308b6276232dc0152f2a07e432d89d523da16cc12e8aa3228239dc1378a94879f07e455343ad802a36544e88a730b661d345368463017a47b413094a314d1054e014814b03f229da0a5c61305fe0a2c1d681530d32401c8fb8235002a479c200814b0bba0f3c1ec89ee879f0f3400a89f12d1620fc3fe910d13d5052e1e6969d13e62ebc0a58bf107b2362a0a5c1232d1620fc3fe879302960af41e78bd08d33401c8fb8235180600544fa85dd88d2479a15fc2bf237d0eb63098153036e16ec1458015200e18ec31c91f91912098412e81672382450c3448577075a00a403388bf14150eb68f385bb075a22fc5d34577a11602640db82c315ce47ec18b884f281a388444043ad802a15da0a9c61305160bfc00a8153075a177434c84c703f2283c2d9845f197d1a662ee81f90051177614583ad002a054c17f8577098e) (q (ReplayFast.packedGroup 6 0x1a649fb80150c7209fc06a9605071e09ea10fc2eb0bb60314463912d15120fec2d683d90baa0bbc95d821f0d3616545b480eb05a6127471487fe85df171cbca42eb818a192c07580c5151244b438085d107f637cc5b482ef1aa6593c95d827526060bac17483df075e0b4a177c0c50e020fec54483d9225a354c1a4871c845b11142be41478bd619ea0a0c59727bd031611680c5036e03ac177843501da03d421e803b028207cc13f88a7051e09dc10c8217080237549e388cf305a3744a1c414181d603140a3822d05de0aac3ec827f04ca17ec0a0443d88060a3a0a0d29f20aa44ac57881411f510bbe11582ab200e47dc8fc88e315e20bfc3d490f325a2168ca9e91e6845b051c11685970b524f7c3bd879b018a03ac01d82ef0d62026447488a6845b051c2ed879b018a06dc07582ab086a037407680f507f616b42ea8595110208ec21e92bb2c9e4f6c16782eb045a2cec414443d887a4154895896724a510f612e90d9165e3faa21ac147050d0ffe31183fe85df1e6c2dd81b723f232244718cc304c236e4222891923810b664f6846917bd09b600983ca8457240c11982d8828f08ac0a382ff018a0a3c471422b84da051c075827f04ea0bfc00a9813018a06dc471823b114e5d2410b8403007658cc6ea815b045625a2136c14704fe0bfc00a80c511c6128c13682ef0d661cdc4f783ada51609748be42ef802a051c06282ff04765d2413f88e3114e173c2e8863b04ea1864c0981b70616066c53d82ef026e2bb424a423b8476098412e915286170054058426d828e031417f88e3086a3c520a3c625018a051c136827f04ca0eb400a98130c7660345da85970afa16ac185828f19110ffe06c827a875b0a3c80390f323ee161c3b7428193a227d419089ea84db051c062828f2635051e140826d018a03ac0a3803b04fe229c30c871301aa09ec04c84ef07b50a06201826d818a03ac0a380150c7209b43599813007609fc453871301aa09ec04c802712d20172136c5cf0ba218e431d80eb018a051c00a981307f609fc453967514964dcc13d93ad25be0fbc0079604844752f42be4147802a47e48f3825d228602642178e21239d03160628147044654746ca8dc708060054710822b803210046a58dde844703140a38223045616dc01d8b69002a604c075826d0e32085c6ea9749091e0b4a136c0eb018a005424782d3059e567c1c280b0845700ec00a80eb1b8e59d4bc783c71c4202c4b02809504560b4c16783852c3e0a02115c015302619f44b7827b04fd088e075822b0b6e2da40a380c504da1c6434d813704ea088c169859b14f6197c0e38960844703ac11196a1028e1a0c201978f06fa1502136c0eb045616dc062801504da10f4169426d828e4aec17f848d07fe5e3c45388d504fa27341e7853b15a508ae0a38dc708065e3a0a3c26d0b2a031400a98130c762da431c84d7028e54742e7857d01d608ac17f838f075a0fec24883c91c42006404d982d0d8a388c760854b0946551c4488f388a972f6c6f043ada78e593c06c92df0bda0bac17780b114f60b321c7d2bb300a0fec00c8e2085ff09bc13f422b84da16540628015302618ec5b4863909ae051ca8e85cf0afa365407597952f160bfc453838f04560b2417881c30c3a09fa1c7c01513b64f24337827e85ff051c6ca80c52f1609b42ca801530262da431c80eb05fe0eb446a86e305920bcc74f809b2c3e38841c743ad9b2a5e2cbca80991c4232e217fd78b0c7618e426b8ced0c36102a0a3c0c50c7209b42ca8015028e5e3c9f285d91e4e5e542d681c308ae289a0a3c0eb04da1a0c062863b16d218e426b8595002a604c2e785b30afa09fc17f88a704465a8497e869b27ee59d40a3848f091a17b413788ab02fe098412d8adb23050bfe13682ff0b6e123c1a4c48d071d0bfe13f826d0b2a031400a98130c762da431c84d70b9e15f407586832cea0d2413d80951c42354c13e82fe86932da400a8099049617bc710840b07f612c424a834903361e5454f434981120e4c0098a9e85ff0eb453b427d8296097495a426d84da09f4a8e980d114e4bf4b9196750d661d9a13ec0c504da09f42a580c50b9e174431c863b16d20054c0980eb06920314136827d0c720054c0980eb0aee261413f8b69114e04dcb3a82750f260b4a13ec5cf0ba218e431d8b69002a604c0758d9513b60b3c18b857d0be602649e4827d1c420bfc14a82510cdf4b7c56f84a28be7005407585730aee1b443c1884c8aef1b6c2f9454b8aee59d445343af838e1e4a136c0c50c7218ec5b4801501d609b41d7951d115a19bc0b393a50a9659d49fb92fd0ecf2dd43b3849c8a970b4c16783450a9519bea8e98130cde1a6c2cb884e915b2354440c19f1b71213ea8e978f01d623841698499093a152c238847b03360e1c5688a5315b23034b7143af84da031431c863b16d20054c0983af01d509b606286390c762da400a80eb0ae609b40dc8167038e17bc3c182d3093a152c0cd8960909b0b3c2a58297030d1e0e71080b10f2a05ac04a82d3059e09fcba4822d055109b6c0685730ac615ac00a80eb0e5a1b6c13680991c420fec2ff8ef5013238846ca83bb0f051b6e00a809b1c420b4c22cc015087b587c24e43af8ba2173c1a4c57d062e0b3a140d59f092d05fe1bb835f1579031636d80eb06921a0c22c817f024a) (ReplayFast.packedGroup 6 0x232230dd6fd2d1503fe8268ff7203a3fb407f903888871a5422145f3a5fa0caa2f5cc05125a2f422efc227046a4a6c9ef91268bbb171431843a1854a049c0aa439187420e420bbc72d0e6a1ce40bb45bda89a4aec1ff45b3864e303a2bdc3ff25761c2a1fccc1316c90c56a0c92bb07f103160628314895f31b46248363187909f62578d2d064609f229fc197032214fa08cc1190af634fc1c08b4a8af70ddc1ba8b7c8aef1d5c5984415882a009a2a6c5fd0ce90c565c68b9b062a2e1a2a5c1ed2561150605a8702887b09748384223839a088a209c413087a2942209c3751c190df61be8c4718760d8c63142eb88261bb20d3cd8d034d0a0617582808a771a0c3b544f997a20dcc60244eb8c8613e225ccc831a7e0d7c68a443d86ee298221acb970d7e2e321f5cb2713c6118c59043c1a412485c214922286bb0054c09835c8777563c78e8db8875f1924216842f25390dee06a815a8693285c1bb834886d704e44084349944a0d7c50d42fd86d60ddc67742f589063eca11ec23d04c20faa0bfc17f15960dac55a42f38cf219fc2be42eb85d60c7434b42eb93ae0c7c4ef427d895e2b02064c0c917962ea418a8be28457300c5e88315175d067e4f78d8b13e5052e1dd91d513724732006c19f05d62e3c0ac814b04fa08ac6e3800d06920bac0cf897f0b6e122c12442eb833e37cc5b4827d02960034175827f050e10047718249019a07bca29803b092226c4393815b00020bcc3588dc701322e345cd8b9d0166066c1698c4485e74aec10c8137166a25a214dcdfb2f3509f613e829b050e067c00681ef29720924288851f11ed0a6e0a5840284fb00340a582ea82e32e642fb8b9c8297052c00682370bb5052e006814b0b2e05c42d49467075d05c6006814b033e37cc1f8875b0c72173c2a9944727de06cc0b8827d1cfa165c1cb839312c20b3c366829b12f21a7213ec171001a1d6c0cf8df31be2052c006944702e20b4c00a875b27de154c0d9819f02b20fc42dd864b0916318425c8a7d00522e1c60e89f9185e30820b8c00d02961244a23414b801a067c6f981590c960fec2d6827f16d216ec17a8237050e175466181ef28a63b8c12480cd0b2a1c9c13e827b00b6052c0538e5082970b4c4d7807302e2207c0a5427d833e37cc0ac82f5050e1c8c2d685d50b2a09fc066800d03de16ec3258cc3126a1e6c5b48099129e36e413e80a903224ab411f8969000225aa13ec19f0c960b4c1e0814b1bd605c440f4237802a1d6c9f780b0833f056411b800d04fe0bd412682870492066cb858ee30726597ca29872701da0bf413e92f52ac615844b0819f044209ea13ec00d04fe093414394530e4a3b8c11b82f3051e238c13e8673154229aa179c28701ba09fc132894f06820bcc6e388a71886222217ec00d04fe0bf4126828685fb003413f945301da3b8c124840308021c9cb2f819b00761244059809912c235e217ac00d05ea176c0fec01503f90bd6006827f05ea0054a2980ed1dc60924393965f03360e4c1d783fb0b5a17542ca8961033e35e217ac00d03fb587c0fe423782b20d2400681ef0a9a147c006834903de4ba439187251dc60dec00a84350c26229c3ec82f50bf60da49159233204208dc17e44358f2236c462191c686f70034a33837a87bf0db4152437b8692003400a85db28a61c9c1d783fb06f616b430985d50b2a0b4a1d7c03b028202cc1c7c0990d610dee0068349002a176ca2987590f3616ec1fd85ad0baa330c2ca800d03de153400a8511269e31cc169838f047a09f41f5837b12950e3e13f826f237a0eec8748db0869300340588319a67a0a1a188c51d03f90bf6354814914ed0bae13f824d8eb651c210fc0bd29a507f6a238286836f2e345c48b8705fa2e2a0a9cb3d0d61051e10b827e826b27b45ec846317bd03ae4f489f480bb0f8402e400d82b20032064c3111a420c6465740c58622032460e4061849a09ea006c0eb018a003403081350c9608ac5cd8b9923ee170c2de82ab03fa1ea496891e72a7a47e209ac061018a1c04544912d118e0a1c13f800d018a192c6e382771922171c1e7406180c2003411580c5002a018432585dc80c3031400a82eb001a1c0454488e700c2192c1e7912c80c301840a9400d801a176c10f80c51be6003409a8015194e401c82a8a85036e165c5da86b30bb24f9448d85ab028e070c5cd82f72b5906de00a8ca7208210bc8144135836e031409a80150cc2031432341b7818a2a1209acca7191e4102031c5c71bf1003610f85bb018a00342d7834901d6003417f821f018a0aac00a80630c9609fc80391f922860994016858d040617943d387bb0076091404580ae80c7192c98d400d826a031410f80eb028e2e6c5cb8a631726018c5cc800d1719018e0a38a6317361d342dd82ab002a279c0db83cd00c6118c5c882efa89a09fa031c14723ce4104945911b061e018c2c6857b040506de5318b9b0c9620e209ac21f0b76031407582ab05de0bfc2d781350b6e09dc0db83498c96330a0dbc2651be606dc00a863b0ba21364325857d200e47e48a191e70bbe00b42c682030f4e1eec122842f0116473c1e480ae85df087c2dd80c501d60aac0a3967517362e5c5318b890e9a56b4b098ab30e6247e444e8b2f10b6383c32d8b9885d713ac501421f818a1c0410f83f1018a2a2489689410792))) (q (ReplayFast.packedGroup 6 0xff600a86750a721c040eb83fd1a8236bc6d3837909510ff60eb83c3002a119c243885510321e8421c41758a7201fc331801513ba00a49fd81751fb21ce434a8c0b0f8e301a1d3c1e90a7201fca3f81eb273e25540aa81270d3e12442478599027612c470182ab059639ac45c801501ba41442ef848086ff1cbc35841e983d601fc0aa8129273e33cc1e482fb0922123c2cc8663002a12c422984c106fe0b2c73582671bca07a469a8bf31b3a1c742848bc327be440a0f4c2670a7e130429c870103d21d3429c8467074e121c1fe81e311c50e9e2e283a683d3585c5e78bf717de07a44f2437f8b32123c248807f079212c422984c10a724e7c0f58cf32aea198c00a868713ba15e49a68de5014e1c049fd81751fb22fcc5fb8bad0e720dfc3e344538e9a51fc0f5939f12aa33cc17d8663002a114c32f86ad113a216c27282cb1cd616d4284850b170116d69f6854503ae2d32229c53928fe07ac9cf895502aa049c34f81290276139415582cb1cd6099c6f284530e0214fe04d8bcc88a7005406e845289cb51fc0f5939f09b3255419544b180fe51fc0f5939f12aa2c62240d0bf20a230d47b2807088a742fc828929d186a2cbc2c691272b0a4f7c2e2929a87fb142c6d943a790ae216444c88830c6a1aaa1bdc65111cd0d76328892703b22882145cc01049f17dc602406580ca0ccc195812b016223449a941c98bce0fea0ccc9852fb104ce495811e80cb0194099849d0a32066446881e5093251fc9cf957507f612ec0008d4b03910666032813303ca100c395866a832718ec2f6413380ca126424e83272d76604c09982c5032617440cc8d9708f60d74292898516d209fc20584b107f60c54470419980ca127424c8133032617442e783272d76604c0cc807700fa093c3ab827f074e18647148ebf19d9093e24088d52a2e0e4c127857c8333019424e84990266064c2e885cf064e5aecc09957507f606643ab89850c7213620ccd8130902353c2924193ad7613bc201872b04fe05440a7807d0c3238a41bd413380ca126424e96bb302604cc2e785d1032611ec29287570a81064e032849d093204cc19396bb3026064c0a8814f00ee01f416886290f8a568424488b306f61c620c9c06509321274193957507f60b4459b85b509ca102a099d6bb2fb2100c395827f1a0a0ff2032c61f0ba2303c1fd80b128ce127429185190266587c60783fb07c20cc4bde8137074a0aac17d82d105ba0a546df853f26da09c403283470476064c2298991044e067a0c9c34902fe019c2f589192f49019603281930c8e1b44381873d028a23720c9c4af2c12064c50f845b08be28620c9cdcf0cf504ce24e851909320cc41d298132a460b441c28193033200047af8d4b026611340e4c63b023504ce145813325be072230fc61f080524ae1309774924f19444738ac492330d7c1bb8bc889ff2e545cb84ff1739105e1d289ab0832105c1728060921715ac10c954904ae24fa470c07700fa23821fec151029e01f41bdc3fd2a2e0dea481ccf5129a097c5a94133947a0be40e181331bfa3d7a01ec03d205919ee9a1867a91fb02c40cb8d2491d313f463e48e783c238b219ec3770679042ec098027021602aa326c64d09e5238e5a78b4b09822d22470c0270042027442544898932145c3e28b370911136626c85b091ab082429248d182a2023c33548bf80ee3792456c6192c01038e05e80e289f313e45d746818d0222b458a47018e022ddc5be850316e122e65bd8b830a1636b2456c50b180922467af83fa8c8f067c32343cf879e08c4119904480df1dd4004806e8217269c085400384b6000a0bbc1772d9d1c2e702870a8e03142c38046758a7219d217ac51905e903463a48eca80c303440304889b02600544e24881b02600544d6484fb02600544cd484db02600544974839b0260054485482983e6374240fc595192512a62838d0c855f08d42544003855e000a408ccd52c31181618389468c07180c302886087bb0f7432c480d98ea059a3ffc19d02d205bc244462989322cdcad0959f01a618a401347bd8a2e12223c9cb6107fd1e4613c82848cd7053c03e8d24856f0adc3358d908f0701dc01341778e4a05da15fc2bf057638ea3acd74f0eb25d423b3c61319be26a215fc2bf1c751d6635286a9252d18fe31f8402856f0ae415b82bb21450c3618f830d14250a861b682a08e03143c380471d9b3a0de45b64453a132487c80b814507f2114a30fc5b30661114e80b92250e3a43fa1f6c87f08a6187c1f64739961e2c4c2608b0a81af4b7cb2780d68e6311c460644ad898a1a340918e6509591c762c887688107004c0414107820e009a38cd813013a382c55b471385c20d140b3465981a6115a2dac5b50cb11c2ec098399002d01a601680688e0742540a290108e0314146d246db95321c0436d8a9a8e032a6464c8c9a8ddb302c601850d16251b8e955846b08ce28aa36dc4c1098e2a5a356c74d0d591b466e7920a8d3b30145eb8c0b119629e234cd6af08ce5e4a06bc45308a2035cb0046799c3e19e234bcd1f1ada0de45ac469598160dfc589467b9b9e409a33ccc11146e117451c46758f7a1d1c3a88dae81a7034c6734673a092089c891466f973e2032330ce990655197e6728ceb0d22366a32dd10b044e409a324c87b1e75191e6e592088c6325a417c461d947e) (q (ReplayFast.packedGroup 6 0x523c59083cd1b8620943fe815905f6261c58e453d963a2c0c35f8465863e2caa012c46516562c0c1918025164e1d3429e81dd0a92215c44c860116521714767871b2b9118060128b2716561d3429e81dd0a9221643bf8b03064600544f18067199a527229ec025164e131c5954465804a0fae3678b26829b076c262868d06423892012c02513c62c0c0338b1d063a076c1f58b23024611940a6878f0fee0ec43a48e7d165911961f58b23098a2caa012cb1d07d62c8c00a8b290ea62c0c18e88c90fee22640128b2a87d72cac2328b290eb60faa232c46516390faea2989e3163e2c743a783eb08ae2c8405e845f12222c0a232c3eb163e115c2328b2088af0f642e68e5908ad119619081db08ca188c5968ee313c51196303845d1cb91126190861c87d72c7c595853d0c02007c2328b292d760fac5938b210892278a232c53d0e4e11949e68b2688cb2cac29e86011642007c4f184650891188e05e81d908ba1caa29ec71d16522cac527853d0c462c84393945313c6117c0ec80bd163a1caea1197268e3b2cac527853d0c462c8400a861913c62c5c73e9447165a144458e845f0e862c9419096f31285180639a8a110e3914f65958b27098e180459486170a7a2c82300c72b13c611b422486008e57077400a8b2916562c0c263872b2c6e2c82395c75108c250a43cb471d964610ec30b8623164e1b3c5948b2b0d1a130430089e3003e293cb1d8857160622642e283231d9d188e393862328a6278a311c6170c464c1238cc3d90e31180638e81d91642188c58b861716521d2c300963a8e3b293cbaf8b27149e2c843118b170c2e2ca43a5873503c22c7c5088b2309823304300c8af160511260f080bd0c02131c2248a4e8c03330442f87fd163a231458144498e9a180439a84c116464e84a47847b079a2c9427e84488a7b00544f1874d0a7a019c58147198e4e1cd4b37470385f61bf602f800c8d9f119c2348b29002a278a355cd651ea6347a34ac6950ea25a6a34acc010e96300a343c8910805095612a81668cf753644064675803e303a335d24d247610ac924465f88663b12328d36f2515191e96380e48c6b021c00645518a2211ec4e085510e5a5a622a3c16705c2151a314c02d1cad187e15a95e28bdf317c4ff846d18b90876172821c85bf17f416f45ed97a63d4c6004171988605c22f5cb8d1736298c4658b9684ab17bc12a45e7947a0be22efc01f002a2b542338ad28b8f42e416192968b6b0264a68458f86ea34aa2bccd1d06ea2d5a220cc5f08ce31721f0c3e1088115be87e9535202114fe5ad8d211ac20ef46b745359a3e2d646af83bd1ad9145e01d8dd91a1d0b7e2fd8d4281430b7c050815a8397072c62944f3803e005457f44e5ada23142220c9632e55032e06580cf088235fa258c02b0ee112a64c58c548913168c1094487ad6a364c29a4481993a55241f743df985a16f21eac59326f10e860f9805b004d0dfe8a2825d23fd0d3612e918483d71bf4a1a41c984ee2daa050c0a1069a3c2c62c401f81e60dfc079801e820711746a1408fae5a2de203fcb5908ce2d5a00fcb4301e6007c006406b84b609848b1401f81da07ac03f801f16d2100c00a83fb0b5a4d642708cf3039209fcb1b92df305a268200fc07f03d633cc00f801506560aac2ed83df0e52069c90892330f72408200fc0f3003e0032017c06b005e56da00fc0ed01e6007c04c8097004201fc0f58cf3011e040c165849d030e0f5424c4103803e025c03f81eb01320e8449d401f85f60d6c03f81eb19e6023c0aa939f024e0cac165849d0932061c1ea89a1020607ac00a894f003e120420183fb0b5a0722240c0150bb61ca467a8bcb17c23b645ec4103870e3b9444d87bd0205114e966827b07fe5c8221ccdbb18bd0ff62c7876487bf1a0c168848909390e860aa812b0f8a0e82081d43502050f5675189490dfa145c08d407f80fe221a1e5c3d506ee0dd45c1407f81e601fa1d3cb6902b50e3e65184bc80ff01fc1bfc1eb02aa1f243ee827e86af2da453d415396d239ba001c5e5000504a6aaa93ad04ae1b3c278411d96ae34744668d5c80ff03cc01d807f0b2e0e3a03fc11d00fe07ac079939f28fe25540aa82670076379404c8357025233cc0a981eb04ce00ec6f2809902aa51fc9cf89552aea0f2c2b0856519760f7c4a98c1f12062ea21abc1eb04ce00ec6f2809902aa51fc9cf8cf305a204a40f5895506ae054c97a4357824e00542b0856519760aa41bf8356823b04741fe81eb01e605549cf83a71292005497a856119761ac21d3c1eb03ea00ec1d343fd81e60f1c1e483fd071f07ac00a877b27be16a41c78de487fb07ac0aa812928fe4e7c4aa8cf307fa054e00a84012576054a1fec3c903d607d41d3c0991bc907a6731929482eb171c634411d83d603cca20407f8b3201fc2b7815880ff558c24881eb00fe05540938129023a605c0ba8de700e905d624884b103d601fc9cf83c9091e05d49a684f30872166434341758922605c258811d002a1c0470182cb2a5e0464918411d83d601fc0aa8129024e0bec33183a7096205d403a812511e220e447d811d121d05d625883a703d201fc9cf83c90922123c1fe84f30a7201fc0f5939f19e655d445c817508730b2c133809b1bc90ff625883a703d201fc0f58cf305f6198c29c8701002a0ff4471976b16fd) (ReplayFast.packedGroup 6 0x42ac1f990af0c52432413f826502b630ac833415b981e053c0a880770c3a42ac13f803901e6604c722815a810318a4864861d215600e407998131c8a1b3c11982292126419c027808102a2053c13f815b84ea056c4d38e088d9f18a4864861d21560fcc85780f30b0e5044add46c990e2201cabc4661a15618b621790bc8c534f04855861da17a03cc21090b3060300dca0b4213a17a419c11785a30082432ca9e886b10e221cc3e987750f62084c75a8af105aa04ec1558301065a424a300c62b219502fe10280bf1c0a014c02b8dbe88a7005c0064055a59a0ffc02a845282ff0d24504407b82fe01ea13dc28704fe186413d45d783ca007cc09819d273e025c0b480370f05172e00f80372c0917162e287631405171622f846918cd15b6138827e8a9313f42818c0489b303cc006432f856e00a218ec01517310c66110856d0e1d0c0e181831d064633e2181cabb063e2ad2148c9192c1101862be897100c1087600f831883831cb439281c1043908460e18d25006e51fa0a0cd231a362b245a241159476287c18f819e80db007c1994069852245d40368fe722de01a486a8141227e035c118811504210a46036916f1fce08d403490d520de035c108814522e1084600f801514ea1174536406d80d2435400f8c8a80d303cc7f38205060645d4034821100da45e2108c29104224562036c02d00820374113806d0eda1f4c00f801526b2167410982d509b20cba034c02d008203741138205060645d4036876d0fa6007c00a913f00d245e42ca85d50b3a084c16a8a9d09b30aacbc391768607089c0168041003e03742d185872a6a01b4155876d0eee1f4c4398e130b960b54181832f227d0a4686a80dd01e63f9c79989668423165c00a84b2828316ec00a8141002a45d42d7935922f208148ac80f31fce3ccc0a491350c8a0a448374149803e29ba085c2fb001901a689f823101ba042c3d7877521aa01040348115829245c2085c591005a0aec1188200809341f402491b70216439411485a309b23fec1088587022a3ad43b687770fa621cc7d489070b91045608590e509b23fec02091af009246dc2c39533232a152415585a3045204ec2e285c910d61f4c08a94da8a9301042c395330b4608a457887690f461e9c3d481450fa64b44a6d85c927021a3c316959289b31364018907c89b3084408590e5009246dc2d182290b0e46bc01b91b90c56172443987b11f124cdc12e82610556152489c91991d5e58cc13f8c0f04e213622e2d1af009246dc31591b8842303cc83e803101ba042c8728049236e168c1148ffb008201b43b687d3194608422c9c5ad07e2175a1e2c0f307ea5f7a024c0490b8a3fec1e286b323410f1608590e520fa18044b64049821643948d1804920fa164c8dc861d232a17147fd8227078a468431487af0eea26d48d94629a372163400a981320fa00c475882012cc60aac4a9825d04fe44e401d963304e20ccc04c8eaf148517168dc85c5235d18762c6810b21ca468c02491af2a663fec2e2d3c10c39164e8d18593234217148d193c11ff6042c872804920fa00c413f8265050e3edc06e95f88b8b042c872822727823fea2c9d07d021643941e2822716823fea1e2c0310b260f1440087d319463eda2a4d195126241f2085c27f04ea3ac42a4810b020e3fea085c10b236e46e431481410b8918a6758827f021646dc2a491b900be09bc89c825d25ce00548d7842f234200ec35991b30c464fdc31488fd288d18a654493530161188e973980506624d4c702454984fe09bc89c85491ff646e48ca823104ba41f41678e688c3b10bc8d04549821646dc0278037237239341fb85492341042e13f826f2272042c12e91b88217042c7fd823504fe09bc89c82651f321e9c3dd85872372179412280070c5241f4300c1452365042e13f82751d621804083c04f03e600dc64580f3029e05442a9810b020e056a300c61d059e180230ed195057241f2300d19523661aa401445dd828a32b22e2d1a1085e46ba2adce6b181d154e6bb86668a9310a4991809b234d03be0778812899f00dcb19860d110a133a29ec7250cc113363f6980488f30cccb488330845b1be437984d7045903860ef80e088cb0104113862880d701ac45544478d9259c2035c06b1d12096c130842722ed102607e802b0b421d84416860310c238fc23c84090182111a22bcff91fe61b847fd437186e20dbc01243eb8aca15842ad4309877213320f6c71908ad019600a8064816f007c1434025804a293c00f828703da02dc58141ed804a293cb5d83ea816f119458e81ed004a293c00f89e306122c9c3aa891d01d202dc5908b2b164e14f458f882b164511962328b1c86130094b5d8a4e826304c444a80d283db2cac0128a4f06122c9c2a78b2d163a1d2400f89e303be07b402f815905f62c0c1d887f90aa6220c594846b0bee1772184c30916461b3c595853d898214f2184c025149e1524a47872d025a389c9fb830916525aec59383eb00be05641958b1d05f622d427d853b2a4d152658f8025149e0c2459496bb164e2cac00f89e307b22c8458e8b03118a1fec3c0954486132cac58f8025149e017c2a4869b163633cc0128a4f025a007c4f181b503da2c745938309130e1fec3c085c50c6e2c822e2c025149e007caa289e28a932c7c0128a4f025a017c00f89e32672))))) (q (q (q (ReplayFast.packedGroup 6 0x197e5b48c58883b2da420e44e196d213821b6cb6906d915065b485408c5b2da471441f196d207c2313cb691d0518465b48e308be32da43f645e196d220a22e4cb691a1d046e5b4811a80032da400045bf96d216fa04ecb69013914c65b485308a4f2da429344d796d2135a222cb690889102e5b4840a862f2da418b429396d20a4a026cb690099071e5b481c682cf2da40b3446d88da4d222e2c16512a1167e5b487570d8e11122c9d4eb08f65eba1afcb69002a604c3b581c705e50bf617e8d0906be34ba254d3ef00490da610c827e853f0da414f41bf83b606fa14fc025053e12a2111cc191795073630c81cd0ba2173c70e82228a9b1a6400a8a268a2f2da42a994fc805f051401744cd96d26014b1a84cc89c70c84b9b44d585e61c22267cb6903ca344a213c12b263d0ff65b484ce86f700e47ad4255934e1c12117c37b24da109c9484057a132095484b822f212a015c1ddc03b282d095621290a083832da478f826f0032070412a43b39c0213546e4433f876e0eea117c5c5214104e62cb859280af428484c8425085e10c484b9095213a03cc5239439091612447e0909b0092162402b90610272427c31585a30ede08bc2e4826510d617c4184906a82731acc28c88da80af2da48509099085e4254212909708624274245909b092201242c48267013600ec28b896912c603cc7e0801f002a208c02b906b0272097401682d112a6080c61287ad0bee3f4a134cb690a99097e45e89c680df0b0c03741638b1a1da2089c0fb022504fe00a801f14e9030612f833713f62a040338b8a807f0ecc322802b01f61cfc33687892efe0ff409f814510021d0c3e7803f0ee6187c0b1862c80671624322802b07fa1e24bbf86dd0db2200440488030f1a00ca046c4e31d0d00ce39f866d03a21f3c30f81630ee6191407d803307664a94060833f0bca218401f862d0b3e23aa01fc03f011a1d7a060c68f073e048407d803307661fa43f587e70fb622640d788690faa59f4060859f0c4e178413486108c5b28d444f967c8c5307546ff462393da117c5ec43fd87fa52da30ec6b300c918067438d752759171621790988a9b03cc2a99322887b10f485d43a5874a1a6c0e340b5816a1c1a289c87b116d13ce16e869e80071634001417582ea00542e240ad85925782030c061085210949258061084a4a240308425015a124494b803b0b1a122c85c9283006201a444793111cc648841eec09910d901be0188c272b0a01bc3d740fd89420b0c2c680fd0c8601a423b888f105a17f428940ad80c21094215928e80c349ac858927300c202b2109c2c30b12190c97d8837105a1ec4445854d111d02b66c7803b084a10c493b80ad04ba0984b0f9605229d02b601884251b1e10c493b849124fa0b0c2c4820300d2122c93740698f5a21ec3d780310586190c41a95c080c303cc21290b124e6018481d814509e6007c00a951280c3109421892771b1e018400a801f00d2233c858851d24e603cc6ed89c280d3007c248927d00760a64b6d819b21620b0c059809901e601a481d825d14fa05149394061884a363c218927709220184b0f96da80c300ec49c8061284e084a030c03b015a60b428e86788047008c030437b885e197a00ec01d07b9014e0298afc86bb0d7429c837a87471864525436b87460daa111c267044515060f38ea087bb003c1ee441384ce1502039c41300e515a6531801f13cd00be2c591f1005d11fe65b8cb315ba118c23f434d80ce3334a86408f811e119c22d8b62845310bc216842124f103c61a69298810300b40188fc28093432c33090cb0c02012404086291f9203c41f890af008608a45d9856913764cba300c0810c520032024c0810c5200340408629009115a612e861d20e5056e9a689b281e34e94040c08102b63f2401c90c9219642f431580f11c9a42cc85e822900a2012caf690ae81e3432404090cb02b63f2401c92f50ac615a49af90c3269e026c31582291c8a10c486285191b8214443858d6501e2177c299c9632ca502060ad80811f91056e864815b0c0242f2109c0af305a19e20adc5332192084c0ad90ca8a6743241148235173108a611490ab0c5a432a114c015045241cc12dc03b2c0908a685e82292196005412e89e7084a11a48598b97267a2102114c2291f92096c118909284b7096c864822900933f24024822720cd096e11482351f9108a6040801504b608a485780372fbd096e00a8ef1002a2482114d0ab0c5243242c3862504521b24add42298c5243241149067009e396c31490c90466019484940498c5207cc2d7827f04de09dc2999073002a18ec85e90cb009210bc12d90ab0b2e1b3417286228a6714cc13790732196012485e4533a19609fc3148fc904ca09bc83985e5005a2ecc12e82430f761e9c10182ab00da0a1a12dc26f20e609d413b92e704ca391429986cf21460b444a9825b18351b3e3148fc9005a391453d838d21962ecc15585e504ba080c9c2824280934b9c722833504fe09dc13a853300920cdc8518a7b086210bc05890c50a2e42aa299c2dd1eee386400d85330c764f7a0c9c1930f35187601682ff04fe419c13282271f6e1edc3e987750f4e3ad4100813b05560cca0adc25d05fe41ca040c61d21560fcc86190bd01e618a48648081212608cc35489f504fe513422f8bec8103020443587d30c3a) (ReplayFast.packedGroup 6 0x6cc0dd85bf0019136e97384bf9682003220cc1df017a1c44a5140a390ba028c20c97c5013e0e9a214c511085112ce09694ba888b4e3c2224139802a04e2250c0f30b7d11de2788fb3108110ee053896906ad0bb62a482ed17fd0d1630b97e0861b581413d412982ce0d1429840a5814a04a474342519b6256720fbc50911d103ae075830d04a1054e9d28153087603b407a83f707e207dc13382d105a605241b680752e3e11ce00f833083ef054c21d80a701da00ec1ab819b070a125c0fb82cf08c709fc13284bd139d07de0fb89692b3d054e9d2803b087603d40a98677002a0fdc2cb800d25ce12ca21dd3a50076581415b83f71c423bc4006809505a23ddc13d43d3a06e109482a42b781620adcc0993a507ee00ec13f80d506ae0a1c2e7800d2c5e273c1d1c09904f50ade0108e2085230a445e0960884a327d4511830514290026ac287af00123c1a024d0870092423421890908093118c21d8251056e42041d190850d66420c9d283f71f7e010c845803b09f612445de80490942190c1e9880f10660434239847720ea134407c81f7269e17a432c4463856e42041d190850136106423185192871118e15b90810746421404d841925ca41a4848825d02ea09242278840887f198c24b43a3884a4242128d08f056e42048488431211a1244024825121150ade217909084a316ec1288663056e0b4c1d14251a10e1094353908480270d046dc80991dd215cc12882a72cda197c009812f0b923aba1d1d589211d0ce628783392859032e17f843e80b716e402d85e0815f00ec04d805b0b7207cca1c80af0a5203d406585e086074a4437092928503391c53c832117ad09f617d84bf09b618ec30988a72cea00541409813088e4fbc1ae84a304fe192c31a800d0b9e017c1fa83a3289a09f401f8d951d722b7c3aa83032666514471a427d8946137413e8463044a446a26ec4a309ba118c2bf44dda51617f434e44db802a174431a44bf914e09fc10b80450215114e0c880a9014e25a42e444478a46136c3094147801e00640a383da883b1d5c9aa43998a22511a1b4c0bd0c210d3e35080310586309c73387ad0ab221ec6db42158b4e0852146c1df05190cb6662841c85ef191c66042ed8a122fe2152c4dd189509e60188c270f5e1e2c3d3882d058612fc97d8507260108be117866a83730264a7e40ef91820d3a05ac655059206e4b01966d016a007c19680ee837306e432a82c9078a0bb4170966d016a03be077800c837309fc0fb897c81b74f0400640b5850e036c37d81f7016a0f140dc861505e502d605a86f50df6036c702839909de195416482a5068207dc2ca863908161a3c2298a3c81b7195416480b507320a9a05ac655016a1bd41c586fb07120a9c1518021003604bc1ab80db0a8e0034777804481b709e406d879084a309c412840b58cfe02d206dc61701b502d614387570a46111c05a97d12b1502d629182870eae111c0de8e8f0caa07dca6b80b506d2197c0f2833305ed0da616382f786d20bda294c0ed0a8109ce00f8e8f0bae3bc472d935284a70054c09896e810b09cc129403f9a662b0c2618084800b001401f4033800a00ca1c8c005072113260028814835f00140d74475800a1c821e8c00510c90f1637d86f502cd0e76a0c8eec834b119c42740c38e461d5ca76408d8b2a135c2be400591da001449281a5011a05140614005800a014401b808d018604ecac84213806e0f12002c00511dd023600288ef12520694046821307e60e72109d5630119030e29685292bae55e2002c915000a2414061808d12521234219891e81870234109800591da001449483d1105e1f440d280c3124a4f043ef892287a360a40d240058a5e14ac29683d108ea11cc00284c887a314bc296882f10661f4440283d107a6155473f44c98012155cad883d28853154439287230b250e764928fb90427123c48240c38a5a14a40a28b330e1d0236061891511f20234494803b0426241479f8831105a205c44581a51d260e741ee819b122e21e4a1c89128427030c046848b1251023606188f9122a084c48284291226023448b825d0d820692109c52b04260692061c915123e030c21989288187247c48a88f9034a1b7c29587190ac2158c2cb83c7124610ac1098913120a4d3c23d88ed0e26132447780c312491c6697a871912461c741f988ed0e2623ba38ec92512461b7c26488ec8e3314bc296852927820fc4476892511de05147c644c98d4214b4294823509922114421886f111a4b3a389c52d0a521a845d287de80d31644034470f8a5e14b4c13470785ce0032382c07d19b51be618c827a8de7007c3ca44e98e5e13a443f46dd801e006445f461183be5f9a2f8c03703222c0202ec21700b9170e0f380a905a20db401344a58be21842204c1dd02461a343a5968928c2527442b88530086226440e81230d1a0774a3084a50e96546426e88b1293a190c2e1802b0812590236cc74f148a18a2367c3410a8d1b361588df68d7f2f5435f8c028d9343bc1128233223d1a7e5b48d5886332da418c469996d25a5a0c9cb690325154e5b4855284232da4108422d96d208b2077cb6901dd041e5b481068cf72da433d454796d2151a050cb6901410d0e5b48342890f2da424341c996d20722150cb6905411a3e5b487128cdb2da46df466196d234922d8cb690b61)) (q (ReplayFast.packedGroup 6 0x10a45fb42f788d2119c18e89e685d72e5c27d82eb13ce005400f8b9908ce2e3432588b485d7037405841ad8826066c68541a188e239e2073c83d0f0212ac0d681a101cd0a764d884171d4507e6453833109b505562b582ea829f1e6c2214135871a0f1c1cb4127826a11fc0fc8c8e822b0fec0a98400821b28f43184085810a112c0868115010a007c0f2846104b254a40e1814f0b961be416741158bae021402f801f302600440f2846106b6269c4c99529043a0a7416581c3024e172c0aa8115003e0d6c02f81553026005c165827b2832478c2159200822b04548fe415581d620441d28469259214240728bbf0efe1fe4a8085c0822b133413d410d82aa045408642218d52011a086c01f3026079423080850022175c14e85cb03860b24165805f134e264ca94821d02fa0aac09d82210092045c3c2882d09b609ec95d831523b6123c8f9810d232508860758811074a4b242848233177d045600f9813002207942eb829d12ca022c2308085024e005c2e581c30596017ca94821d02fa0aac09d827f04f615ec110859d05ee045c024829b022a10f217bc27f0af609942c087850f0e1eec968941306fe03ac40881150d520bda1bfcde10bc609141bf8431187d0556042801f302600440aa8965089505560f295290a4e007404d812d059e2ba424b408583ca54a40ac8085073a2aaa042c01f302600440f28de50132151a008c1e508c254a400f807d097651fc008825900764bbc13d8085275a21fc343401183ca54a403e84bb02aa118401d819b28fe004428c84870d0a19f434383fb080618fc27487f10815121e4ba82d088c3007cc0986dc889701f40f2801f0cc110de0b784b2883b17c412c43c7a7ae0eda0a3c1470e750e963aa84a685e30bc4006433f8eae0cfa0bbd3eb074a05dc17983c700c9084600f8210883300442a0441780760f72207c0b50c9d10360ed84e2803b03cc2a9401b803600721f0c00f07c10e9e24383a687fb5f1420b4211836a0842116c59504590f8e0e9938a86df18844854339ae1a359217ec2fd095d0bc6079862683af03cc1fe41a5852a0bc20b0c2332171017629c8161002a0174285807e80bb058427d85390a9a01740eb8847019e00540d296c912365c5c60b41d780ba14e42a6816102de1a640f3800103ae1b1c73c82f52fda15c403a41d782c2005460b416180ba14e42a684fb0dc60584363861719561dac207981305e6167c2a4416188d2142451840d18c2e11ec9bb872d0e46112c1f186cb1ae2125a02ec46908ce13f451480151abd011e02e80471806034473e855481a3011ca338c0280bb011c601805d1626509c6058bd5002a27d40ef8b9b0bfa0ddca84882117f901765cd8bd500ba302c0238e7d1805017600a89f503be03443fa887d0ff6206c3cc83bd06ea17f419c850f29561bbc9ab8161184e1ae435b82c308be1e9cbbf880b081a10da023cb9b008e2c4c285836f180e011c589853903ae30e402e41d78a720dbc34a8c07008e2c4c0eb801f0832217c6d9854508c25e3c6ca855117d910663fe951b17a91046278939a86df00544fa804716262e6c234850b00bb333c5ea404780ba301c00a89f508d20174603801513ea146c5ea8b9b008e302c1bb8e9680bb18941438bd517360dbc02e8999181501761b7801f17aa14e4023844704fe2d0419983310d7e22d4066838b2f1e365427d87e1026e01721b7c01508ce301a023c4d913ea011c5fe8bd50eaa003402f84fd2591011e29c8047003e111c53b86bf289e2fd2023cbd513ea0a1c20e835b2942037429c890d0a1613f45898bfd2d4e513c5ea84050aae011c0148b9b06de10649a48bed1b2a4aa420887050019155e143851b8a720bec00a89f508d22f5435f8ee1116a302c27e8bfd2d4e513c6ca851b264e34c22aac555180e302c5898bd50aae526c4fa455797aa0de4a1687f510fa09243e6851117f915566038c0b17aa2c4c0ea8c030aaa2e8c30489be8aab301c5898bd51816300ca4189f5003e1bb41bc93cb29425e3c6ca84612fe62fb22a8c0cf01e60f64a2e943907f5152616b89388a8f51fc13d45418042026442541c5838a0984a4245378d060e2c168452f81e602c21f4d10b0c6648da063c5cf018d056e0ad83e8811b18e404645178d1213bc2dd86d88a0f00542dd81152eb628ea23ec01507fa003423e80152c3e50f4bec84ef06be0b2c2838396875f0ebc3284507859634c46da447d802a587c1dd849c88ef1b8c73d8a26856b0064007888501e658cc0264033856a00ca1bdcc51002a27f2197caaf0d590cb62f797f300c50bbe3a7874b18a1086ebc7823a81070b7410d404b84d20dec02b804b278200e404180f30a0e0cbc247849105de19e40cf97d90a6e11f423b8c8b0bae1c0408a91c285df03cca33981726fd020eab1832e8097012c1f982ee8097558c04192f50b2e1c9c39a8039065e393407985530a2e012c1968086810700e4acd856306f6099c22888470cb24d3c3858cc501050d1600a83448a0f487c283852e865f0b4c197452fa442484c8df852d057200c4b40421b80ee054410d82750d3e13c418c452da44208cc8df432f8d460cba295c15904ce00dc66d4507a37e1aa491044f180ee01f455244dd8f2609bc2de44dba3f2136c8f386fd200e109418091e089b71bf407990068367136c00a8ce325ce) (q (ReplayFast.packedGroup 6 0x2f4c073824918020684007976501424f2a073c00f162213ec0738c0103425d8c9e540e78a3a144460483bd17f5003e050801f0302003c5dd80e70a3e30040d085ec81cf028400f8181001e2eec604813f03b6039c0d78bc70d7a06120d7c01f02e248c48ff83850651039e0c08c0906c6039c0b68bc68303007ca138447180206840c0400f801e2f1c09f81db18121af41b18185981202840c241a183f204fa0c2c1712955003e023816d003e06146048523071211e4a6b827f001e1f820c2c13f064205b40ed86d7030a5b841c281a30d6a13ec01581710679061609f8321176219a41b9944928ce30020c0c0a11ea505ee0ed861b1bfd05ae690837916b5003e0078019042e0f6a0b3d3a52e8504c66dc823a825b007c00a8ac708ba2b02091c17b0b91023e0ba858f011d043e6b583211a3d034600f80151d29018e2c3895c8057018c73e802b02fa02c4643802b0492314428883bd18f1018e015817d18fe142c068402b990a0094015946718fd00ae62880b7021e321c2238a8f005631c488680630fee13f441d8c7903425502087c0b7151e059c1df40d198a200ac63880b7151e130c9e580d100c500ae0918131025a00ac0874131825a2814642802b18fe0774b1d88590efe2e64191834c825b314406e802b0276231c6428c7f221a232c3fb878f0fb6226462f812118661a6c09b933902e9048619081210e1a1f2c0df95310962271a015d467004a00ac6438c51026230cc183816b18fe0ef4096416b8a1a018a098cc850056321c0128c51285a1fec42d87c3064231fc21492fd0e6231e2096c42918f100ae0158e7d18fd00ae642802b004a04b4619813102cf217c3fe910d18a104c626385670abe31e2096c30f18ca31e4280812c805700940e8813b0d121a6c6198c85073e04841878c5105de18a43fb87fb0f1e1f6c44c82db1cfa31fc46380631c5625ec356825f030200ac2c1876f035e02ec3b8412d98a2018e7a9806318e2130c091c0b7151d018e7a98539109a231c00f812d18be22d403183d9026218da087c32d050903466288371184a272c2728c5f01a25a4461983051731034617d884d104e104454740cd9d7a0bfc49d838d050e0d2c31d81c9065502e61e08e07243a108490840a18172005c06880a109b20e2c03640a18172005c13f80d1019a079c00f801504ca12f427d94d70fc24f0c0078019021e0cc410b86b10c625f44050410f89b2034605c801709f60344087838b06660654178410f8f2a09fc143861929ae0edc3ab833f021e14c422381bd04f6048c194823d036d048e0e38265097a086426a410f84fe0a1c30c875729ae059c36183b70a6e5ea415481bd05ba09ea068c0b9002e09fc14386190eae13ec0f286f30ef2034429b8993062e0aa40b593230f49034627d80b904e602e400b86f303ca09fc14386190eae099425e818f1a6200dc32082692c0a212c21381990949005e0c2850903a62f7c27d80b90246604c0c2850903a60bb45e889f3050e08ac14080bd17d2005c0688bf0802f061428481d3024627cc27d80b917a20bb41438017045602142518281017a2fa405d8ba10e6e0f3453980470e92043c36f84ac850327cca698b968457005c27d80b90246061428481d305da0b64218810f810a29cc5e88749021e0a045e8401789f602e409181850a12074c1768bd113e6077cc098baf04561c5435a946d05ea4ddc02385d31b2a4aa40f28d3108c2005a115c1d3030a142427c8baf02462f444f981df1dee08ac18985fd172d0a061bb8b9683a7048c143933d0171061605c9467024602e427d82ed13ee30142348bd7030a1f5c0e98a79180a07e6263804683a707843aa94be830b3014662835b1e0610dc5fb84c1008d048e05c84fb002a007c37882ed02de048c6028c0914f2119c0738bd72c42011a091c6f105da02e427d8509002a30043a2801f14e60a2c0b78bd101ce043e023840d0fee1fd441d887d065e5554768843f0dd1039e0f389a281bf0d6c1f340b989f6043c3408249021e1a0427d80b9162a140c06f8b0c8173043c340850f0a0a0c544fb84fb008e605c5eb825114f20a043a78123098a02e412f8181030902e60e988c30171037ec0b8a4d09a20c744f08047098a037c1cc8b1081bf17dc235928a817302e405e8321081a1a3426288a90fee1fec146964b01be20ec07384eb2d150616091839b03a606bc3fd840d008d043e18d81f91cfa13ec337810f050e1d5c5e886c7121214ec16b876b008e08ac0b386630a2d043e00f8a7303a200546008bd12db251543fb87fb10761e641bf815f030a043c5d78683008e0cbc24b437f802a3004a2a87f71076007c53992eb008e0cbe238847b2a822fc218dc1f91cfa2c3a0fcc4fb0a72142c5cf86c706fe29340238da3065e2c44233831b096a14e46d18047149a23642048b0b08f64bf40fc431b83ba0cbc58884672d12215c44c8047072e198c3418b0506360094965871b293d0cbe02388d7002a1dac646853b05ae278433183c5160a11a4344831b065e58ea1bfc4fb0a722e7c285801f13c211a4363837f08f61ce41cb848f075d0e5e384876b06b62c442368b0686ff14e400f89e10d8e0dfc38493d70ed60d6cb5b8b11160e1ce4236437f8d8e13d40d881bb02ae0bec023801f13c2078433186832c1a17cc585431d961610a4586431597fe) (ReplayFast.packedGroup 6 0x37443a9786815b16445ce8465027639f42f540a38dae05c2028c0072be6456a003d24d214e02b49258051204e08d412e8f990f5e1dd405185e50f4e1eec1238007136a491a056c0a30bca0974011924f111e1e9c3dd8ca3048501461348050812325dc7984051a14e00c405185e504ba16348e682b904061e9c3d787bb0f16091c121939d000e002c0458091247603cc0288023249608cc06392092a4202b40be89f925ee076409e8390818f03cc063817d0e15031e11990a700620ae410187ad0fde1e9c3e992f70706050c1838489221502b68e690a7057200c41649521233a05f4086811280a303ccc098037214e00c48e682b904061e9c3e787d3249e031c30f9245233a04240138051009e442c11283e905aa4cec15a82d28147097419a814b015a028c8e680c7248a4c2cacf82d3023608c41128233204e442c92582e90b5e014c1ab852e82370b5492790a7111e1eb43f191cd0576046c08683248237493c082c1332399031e92790a7018e223a051c0ad249e052c19a825d214e223c082811b0f4e1f3c051865b0b66491c98580692489046eacf92452b4a4e62082d0a7015a493c0a5833504ba046c922959f008e0b5412e80ad249e223c3d588770bca052c19a811b248a4c2c162920930321d2c19d87a70f9e567c051910b0b66409c3e98eff020a536c2d2868b0991046e44787ad10f61ebc3c582c3006216347498279260257049048901058a3072082c25d015a493c44787a70f9e1f4c0a583350146442c2d18e130612409c92285b3261502b60a5833504ba163401186552496429c01880ad239a0b1c71c82a70546442cbd68101020a0b542d181ff0b921e9c3d487d325a2083c132811a815b052c85380310046492c2c682b912621ebc3c580ad029e060c924848d248a3284923414fa14e008c92589310f5e1e2c15c82fb021a045a0a1c13b1916050a056c335214e008c92582330572482405682c9016a04241ca924502fa39c20a5c33504ba467419b9209214e0ac407d814b0046492c0a791cd04660434366414f806209742c682030f5e1e2c16593210719052e8ce90a7006209742c682b104061eb443d87a70f9e0cdc9048335249e1914533877324920b540cd814b239a11cc058414b85f60b3c1c641338d4a491a08dc2830c4a194a086ca49248d031e034924681830bfc8ad40a385aa0b743b9919c813f117ca77408da5ae55f422b86708113066c166405980ea0f8402c80010cda398201ec09b0295008e011803c807f0ad40224023800600340118ace807b000c25f4023803e604c001802302b200dc726860d19b63812011c00302b201f403b8eef003e604c01e85cf004632ec26780b0804718e400f98130c76135c0018595007e008c66d80888047008c13f403f80063bbc00f827a807b000c5a081588007000c05b803f0596000c046827300790236046803d807a000a046c003007e0b2c0468595013e33142ec832703ca0e7410e84fb003e0bec13f863b0f2611142a688d3035e1074099409f864e07941ce801f00220844186408d8d0600fe001801f30261654195803f0caa0b743cf82e104a6071c1db80c7045a219c1369724807f000c195812b003e604c2ca84e70b9e00fc6f7808c807f000c195812b013e4d4c9cf803f0b2a139c2e7801f30260bcc13f838d049624ea04fc003065600fc37f85950256139c2e7801f302626141af82e505e605dc16b875700ee0fdc1fa815100fa1254060811b0ada027c051810c81df077c0f18a028147028c39b827e8183388c2418414807f000c2ca832b0256139c00f9813007e26146468523007b007c0584003818200f42ca80150b524f7c079800304fe005420c8e850c7d030600180b080d7163437b403f9bde2774115403d80060c2c2ed400386661654001980d0bb216ac2d6803d002a00fc246851f0a3212dca8e934f08ee059a01fc0030b2a4f941658e8f103d00f62ed8003858e0b2c2ca8003168218fc248814e80071a0c001803d043e0f6466c871e807b000c165863b267a0b1c1988d3727ee157c64e92fd07fa09bc1f8848d00d605d4117400385964cf400a82c705f6198c01e81cf036206d40cb855b01820fec9c9848f0076581401f81c9235245f4940928b0006487a01fc0150d8a276c760803f017a18441d29718818316542e782cb002a0fc40608ef10d0d030600a82670f2a056a01ec5950b9e0b2c133808d0ae64cf400a82c70556097c2488191091a12841fd815500021a1c14081c3089a4dcc0298959074e179c0608d951512276c36d803d01de0714103806708d22ac2060c23b0da22bcc6e783d324a6467c060915c850318e431d84e90cda102c38385b084bf173c1658267011a15cc00a8e8f0ffe149c7108494829f099c747814f066108ae133808c843f53540224217a47e109492a41f991b64db205cd36d0171074e95990468287409c0a190a68393141c50f403da6b6237401e41bfa69e02e20dec05f0a9505363c7883b1132010e0bd962d008605320dbc7470a121b9a0a6c74907365fecb45814d0d1a160cadd85a10cca21ac968876110c2218c449860b08e906be5c78bcb13da2f945ec8623043d068611a926a830b0b6400a97c2811b18ec04641818a6238e401094d904f504fe7479352801316340a280092ef903e607c92f681cf4d5c3fd400f850e)))) (q (q (ReplayFast.packedGroup 6 0x1e04072961f2f224884058826f2a0a018a00bc0150c4a16ecbec827f0c3251c412689390e82044c00b80830146038c6278b97140603bc1d882350e65038e45a80e2814708cc062829b04a25b841484083802e044c2dd827f0c3224e404186e5173a10cc0044017822616ec13f94710e82186449c824d002a18940948107014608d400b40a38c4a16ec13f86191272044c00a824d28e21d0409481070146020c80b804b0866001a094cc81189e2e5c18f82350269041ea5080e3971a0dec62a823501ca078496393508147044c2dd827f28e21d0430c8939049a020cbec80150c4a0d6c0948007026608d4119961f026a10cc0718bab0146410ca2680d926e2041a09acc4f14061ccc1d540e9989e280c0748c6681c752841bd80e3189104ce5c68b97132a2e72094c35b078600ec1dd961f001204a45c68b9709fe5282089c27f0106005412e82610266001c1dd813d040a09bc0898134827b04cc003801504fe186420c8e208267020c13085bb04fe186449c824d027a09bc0a197b70bfa04ca0a1c5bb04fe04f4137830b0106098430c8939049a066c21985fd175604ca09ec30b010607140cd8433133d04d60e2826f21fd04ce602817317ad04a6c0984f728da381208dc01530261522089c083002a587c8bf842b22dd024630988a70cce051a041d28b0106002400380470d424a6424880a12521020e041823304424a2a041d1ed006a161c2dd8625010644844ad932d0ca5020e1e185bb002a604c089809119163cc40418275020d044e2dd83c30c4a411c082840302260abc92f41138b7217fc5ba8b8f08fa0712084c065001901ae988806b0f5a157428940f7984e1eb42fe864881b75ca4064c28f0192032cb5d8015143a11a468e40c999a60a3c06482fb01b604ac00a82ff28fa0694277980d04ae183400640db81b60bec0e280e183ae003206dd7eb171d032e065828f003e036c07084691acd0386065831f0309032e147821d003e03dc66982fb0192036c065831f17ca2c241b3942d0ff61e643c0850f07c606f407040cb9ade1d240ef821d02d64ae43fd879916b604ac28782c12aca14fc681815f0da60a540d280cb06a903de2a7828e81b727b418f8a2e819b60b4aff40c7874a4b22035c2610dc201aa05ac3c302ba162c2c28023252901e602e93ca80c712e41bb80f680530f5401196f8803b32d4181400ba08e01e480b400984fe001c004800b0cea0074710400b80724f0413286c904de013cac8813b0052166405a806300160af4156840f0095018e0f48233187d002e018800b04664a548c0858d0bca080c3d387af0f761e2c7208244801700c48a091ed23d617942c6820300c61e9c0058484816b058402440a3a51e08cc8f44029a7821b243078039009e39349e0875900520b4cac8801f2c3e02142974009800e028c040827f04ca001c06694fb04de031c082858d0bca044c12e80b5003e036c11a810904061e9c3dd88a1048a00240d0410985560ac419482dd2355036e06d82ab05620ca416e8ff481b7099410187a70f76228412290350013022c057944d0836002205ac081022653ec13780c7020a09742c68265016a036c82485990212080c3d383bb0f76228481a40b58102044c08294fb04de031c132823502360aac15e82b1244246ac2e383eb016a39d208dc25d0b1a080c3d387bb077622840d041139f8608d485c4109857a0ac480b840f1fe90416a359294819b001c13f80cd015a008c13284bd02120054089811b0a2a04a411381048253448c78b83bb222d046e13284bd0046033408480150c76044c30c80ad04e2046c7ea91230586223c3d7878b026604a487080fb254a297a099d1232eea047c370815301320ecc6144129862e0b141a081810d9d046e3598227209240bc44787a70fa6085416a81530655044ebba825d04c2047c28a810d82a600ec04c83331d5e3792084c28702a601b2066c597019a4f7a082c0db20910336137827704ea06cc086863b0b5e165c01193e5019a36f4209810526a60a7c02b92250212487a066c023002a06cc13a815306ae0332086c015004607140a983572c3e04d2084c265002a036c0a282c3111e1ebc3c5811702fa02c2082c265097a36f49cf81cc81b7411c7f4825d1e2e0eec81a4051879e008c02840c7a30208d47f440c18c7218ec09440ad9f86089c83140a381b60f3a04ecce1237d01a678991ec80a3412411891ee8013100497a4007800e456c028800905fe5eb2004c00722b6002415580692412004c8ce82b1214d01a615e90a6801349340349027005a429c004924680d3001c276915a80a30144034809d04d2473204ec00722b6089417f910a80d3011c011924f020a0144079924d0046493c003915b013a01a490482610dc22e741d9828680d3001c8ad80f3013a491c011924f0b22303c2b694d9214e2d0409d869f184e0b0c03495850816491407d86571e5e4672028c023249e028c2b585ad0b5e48dc885865b00a209947db87d30f4e309c85340a3a04e4934011924f014618e431d80ad0182442c006804104fe09948538c2705861e9c3e9820d05aa0cc409d81628183001c06040ada04e001c8ad82310cb607048e640a3800e456c2ea8563093e196c813800722b617542b1849f22164934011924f014602b4003915b093e442c020802304c248246dc82870682) (q (ReplayFast.packedGroup 6 0x12602480150056007c00787d90012007c0268c3f06660714165804a809b09fc1378009078600545a084cb29f5012600a802b001e007c3ec80f304fe00242b28563003e0124011804b093e5e54bba833308e60134130811e809b36e477d80f32f2a026400483c3002a3bac1c385c9025e0b9c33d88df0eb9012e00f81c5187e03c41998473058a10f416a80510f11012600483c3003e0f3ca7d859b04de36d40e2403d815210ea00ec057009200f49199221086248bc24892350b12122c913804b203e4e6400e806e809300f4914804b203e051402b403d883e48ca00ecb5324660bfc2fa4017959e079400b816d009a396c024803d002a604c56781e527823bbc3828157002e2b3cbec816d003a02641ac88a5009d005e00b805f007e00ca02fc05f08de2b3c03b8015302601f44d3804903ca007400b8eef02ae255415081b32ae24aec39b80130c7a20fc061823d02e9017e02f8ace80932b3c0f2801d278a024a00ec01d159e012402fc01530263bbc382804f802a0e8a01ec015007a57fa024cc8b002a005c02f842700922044075801d010a148c27d80c68093322c0f280153026013c0ab81b304fe0bfc13a842702760994155817d009200dcaff8f3101160214b0f8089022e0b4c11e83190f0a095419a87bb2df20904656913c80a737f4019401d802a00dc00e860d03ae14ac055403f8c2e005406640338a9a004a00ec015010d005e3ad93ef2d76005433394fc8027005c00e8033007e4a54130922103d231dc31e8053252e42e417f8013058a46ac05180f680270bfc009405385fe0b2c009c0130a7900ce00e80150066071404c8e21007e0074019805300460fe40e2863b0c720704030800704c2047c6be4061800e4a64bba8d9f2175014e134803e806700fc134803f04fe005401992e704ea01ca028c8010f9e1dcc89b825d235900ce02880b50065014600a82b7000d00ce00e803f00a210f401180f1002a00cc162832b05c21e5406040338f123d1c040835b002a20243d88053040202b433984330066587c8214033844e00cc8704053a5325dd45f34051802a00fc011805100461162028d813021900fe0288053003a00540308023007e071415f800d03720b4c99e8766807f014401f406180a2005c27791eb001a005401b809080a30074030813b00a6007400b801500a24a540f491eb0b1a42e415c800d0132604c01b82b50372009c0be80f880a30054c09806301320142031c01d00a630fc00e802301e20eb4352804680a7018c029803f807e0032029c01d00c601a403585af00a6005465d807386ae02c2035c06b00c6003401f80151dde09ea035c063002a604c0068037007e02644b28eaf02ad01a600b81e905fe1b22031c01d002e018c94a82610a59018e006801d00460afc03181c50012005431281b9006a09f48f691ef00d646fa031c01d00c3071404c801530260146006803719b606e200ec01500c2008c05e8051003a0afc16989f8803b014400e84fb00c6005417d88b513f9014600e84fb00e6018c0f0935110b21dfc05e80832a8a039402f805105f6007427d8063116a14e400b827f2f423124bf982a518a5014604e80510dc201a2039c0bd00c2007427d807300c6008c62a88b505f60b4c06240bd803a0054b0f401d80c218ec01180153026032400e80730ed61b1c4c280bd09fa316a00ec0c900be0074041800907860184011810918c50326041800907860054117830103a5007600e80610046020c004850925261b0485b401d80c2008c0418009078618ec00a801d00be042405e401d802a511c501806100460074072877f0ff232043a194c9189d02f66538cd718b9020e05e8083288e2e5a041c083000e005403089e7004609fc5c687550776054c96f80c506d22e4205ec083000e018401184fb00c62e3445a81530189020e030801513ce2e34023874f01060f0c0ef83b10ff61e0407286fd004601945c7408380c22e34023874f002a279c01182fb018a1c0c072877f0ff253241ad82d280c3005c00a92950b1a09fc1268083251e018405883012c3e0eec0be90b9208a488400382bd0bba02f40858434817b020c031827f28e21d0400b8015252a01841809045251e42e4058817d0776001c2c6961f24420af42ee854310ae226453f87af100e093411881cb0f121aba051c26929f5020e00b929500c2005c94a801508660eec00340738aee01cc01180153026020c3b591e9130a0322041c0230616066cbed407380461d5c0318539002a604c17d97a10b9e1744700961f1a15018e00a80630eae2b8c01183110eae0054c098c4f172e280c0778c5d0b9e17447008c81035a0d6c18f973701ce0092031c27f0106018c0518073172e0c7c6404073802a01cc05840a380c6313cb5d864a80e7087413e406380c608dc62740638c320054c098063046e2e5c5018c8301de1d241d48611026a1fec05e805f00ce4d5c63397a1151a0094c1681e51bca0044698406380c62e5c99e825080c7020c03188bb06b6008c00a8073267a320c074800b04265132039c025079618a41bc87fb1d522822031c0830c7600540318a0314120de42544063810618ec033806327de4f34039406386b6020c31d8023002a604c641811900c65e8400e81910399020e00b80152fb24a3ca38824d0e8232046278b97140603bc18f83b10ff6) (ReplayFast.packedGroup 6 0x2d44024cb83003e298426c82fb000a11745b381ed16de05ec1e6851111b501062888049008201346974049807a0124002801f0a2211740268ae4809301241ba8511000a013422e8c6c809b514c393872501e660b422a934f0326012a024c4d901e6075427d82fb000a5cec01a87fb0f322b840c4818b02be05940a28511245630546888425085e000c0a9941b247900660248493003101260028049009e014402684d905f6007c22e8acd1a92076c4248c5680a311746a8404f809200540288729009d014602484d911b60f34026875305f6007c4d28ad91ac635bc0bd8d5b07ca14a45ae88cd11ed013e00c86f10032136446d8a41019e013402481ef05f6013c02880a900b61e4c13f4051803e33f45aa81a728ad013e0be8379077a0d9429f8bdd0e2e18ba026c0490032007c00a8abf1a4617dc0278b450a1e07442ed8d21009a069c0a0404d802a1444026404f8a3e0922026c223254101267718019800a00642a6404788ce001200ccb3909b20bec00280f3002a119c2ef977911921d4c3fd87f50f321f0400c8047007602a4220807f0af204742fd8b8504720124216902d215205149294049831a5db465b81fb293100660678005002a006404b809b014e60b422083ed023a1cbca44404789b20014bbc82fb0bbe23243f987e508ce005422080b30092258c0234049819e079c2e4823f02de05a446d8ca507421e4a023c00508ce355405981e7002a11042fd84d92ef20bec2ef88c90fee1f6c3f980cf037625a466e869119960a24023944d25be0154149860107ba0292023c753073616d464a860904d60f4474e8cfe808703b4054845308763732020c005002a040a01ac043204200d480b93a507e2404c80d8431203a122c2488057203203f481140358082010c12d801d202e408431580150056005400e90210c5600d45a9800e80872bd48104041a02e0104808842f204101068108e6d1fc2179400e8587202e10c480e848b09224064811901b0772190c3508aad1ffa01045a986931f9d0106811801d0b0e010416a82dd1fe60acc04688968083405c810842f2022405c95d883f068e4084020801d0c5600ac00a81110c7a1d6c1dd845102e9010641f83471fc2408c9d982650b7a015c5238f17202900d617f8e6c805b00b400a961c805b00b49e180410e1100b600a80b1002a00b4a13827f032a063c1c5879506560ccc4aa80d901aa2254019402d806a00b407087088083008c49c4035802a604c0cc876b005b008c08d400b850e00b40208d1f00162d646b28755008e357a005c005008235940168d5f0a9a236c05480a718be002c0b4816d074234043c9944b192d002e020800b03460d6c01a400b8082010c6b68049003e2b5468f800b032200d41bb8c5e809300b46af80431ada1aec0208d650e8e13ec51681e10dc601243ce84df1a9a101496f8c97017606da024c0411aca07840d481b68087148c5ac80411aca00b46af8c5f0b8a347a020c0410085011e466802a8083347ca338b59005a0ef46af402d808200b4021ce7d1ad900b605b80410852355c016804701be010a023c0b715aa002c68f40439ad61d0c56a81d9133a347c06d94c911521fdc3fe80670299010668f804106b600b46b284691ad6232c56a8cc5087101060168d6508d24d240208d6d008626345ac4043a89e0ce2020c02d1d2e3592016ca2d1a3e01046b68ee300590106516801f15aa002c0f3816f0a3206741ad844f006b007c56a8005109e35942a680790d3202a40538532805b00146b280d11a3e032c02e86aa8017076c3a486d70d2e4ae43fd885b16b2002c6b287c31ad5002e5ac83bd0dae14d40ed87490d2e4ae43f987e50fee22643ed883b0f1e1ff44ce84290a22355c6b5810f1152010c4619541098a019c23881212aaa1484a7c8d0080130bdc5cb4007800a03cc200854c800b012400285fb0011001600380052241001e26c8007055642ec15e922305864a6415891ad0caa59b427981010b91001600382ab21760ac48d682c32532001494a80f3208e00b408280dd009a03b416a80f507ad001e85d80f3208e00b40028105252a161c10087af0eea0374945814500e1001626c8003000a054c01e4005809200142fd8df3000e002c6e7400589b2001c01a801f04fe0994002833101e6411c89080412eea037416a95f90419001607984d900064a6482380070b7600544a78149230646b41598005217500f603684d88017136407a80ed0006007c15583f91e8e0ca41a1803d0719002600f80f3001a0ccc155800b1b9e0022005c01f0c96005401580dd008e17ac5c68569001607bc0ed844911ca131430392e9171e2e4c2e68b908017002c00f85eb002a3b8c0b8928a801700544e485bb01e6007c06e84030786002400585eb0ad23b8c0a28171217500c60fc936d07b203cc9a785730aea114c24d804b0046237a005c00901e600347e1801f0016405c0188db5209100c60059017208e012400f8c270f5a21ec01885f91e7639247fa4031984e1e9c3e782c30016405c823858d05f6012406e88f3171a15a45c381db058a3fd407d84d30c8a1814301834f11c9002e027904706b609845c6803100162e7438485231dc60baa018d04704c200c42c682bd170e0b1c7fa848f207e1ed41b08e70809f03cc0038dcb009217ec823404d9fb6384a025ce850805))) (q (ReplayFast.packedGroup 6 0x56005801b002a0874019832704fe146426e401b865604ac10e8033002a23fc3364015843a00540f28259064e017c13f401580a604fc01b8013068a015a004c03f0012056400a802308050056004947f00aa37f2004c045001200fc20140098012185c00a8039002e0fcc24d8046802b0034004c045181e1004201861700360ccc19884ef0c2e60b401d8009002a0a5c17c80af01ad011602c86170036011400640238046019202cc02304fe187439b405384d2003c005827f0c32016c02e833306620e1402c84ef00c20d5c171804f08324eb4000840300a501860e182751c95016602e800b04fe016c19982c5066236d40208269001e18ec0a98059038609d406c803309020fea02ec00b00b609fc134800f031e066c0ca805d12aa34c41c2808500bf0f7c019405d83864d4a02cc00b04fe18641ab82e305ce016202dc1fd0015016602784190cf500060008e2080af0004093405580020eea028c001017d013e000827a809b00040bf404b80020d72024c38f1799011e1c7865880870e3c069404180023bc201ec001033d00be00081f080570004704402980020d22013c0012c09007e1c78de4803300046534015871e25a2007c0010161002e000828680130e3c0134007800227f2002c9fb00030024000800728ce0014076817500164db400785fb002a08a400c8423248500560039467000a05d4007845d08ce03b40058001002a148c0cd8d8501720ddc695400f81da002c9b6800728ce00140ba84d9003e00544e182fb001e077422d8d7b09fa00642918d89109234aa00cc001000a08a410b400b800e029c05480290002079c005400f800e02a400c8523005605bc00785c88057005400394671b0200040028da126da101c114923f0862490a00cc015000e519c0028dab1a56001ca33800502ea03b405380a90052007c00a89c30002079c26c82fb03b621246d0800b82de146432682930079000600081f503e600a41ff827e8003002c00c800b000e079c26c80f3003e10040158491014e066c0c88267000203b402185c3065100ae00580f308020f24004800728ce079c07680a7000a03cc00a8beb00b62512014c00728ce0014be3888108b62222004c00b04fe23d4004400f800e029c26c8015139e0494007401981da001c05380a903ce13640798003003204e402d84e100b1006626c80f3000604540364009800e079c05384d90152033c00f827f2c6e4b7ca26801b00b601d402183ff06da0ca41ef83850c01001e00a802b0f361364001801f0666001c19880311b72002414c8dbd0d61002600a802b0f36136400f83330662001c00180311b7209fc0a980290556002400c800501e6037414f803500ae36f41ff856f257a05d4017813080630a54168402b800e00240188019000a00540479637119e50e4015400789b2007c1998041070e0a641628331002a09fc00380470b920b8c17386b1083219ec9d681ea808f010426c801f06660b1414c8387000e0b2c19896290076011c172862d0939011e0dd84d9003e0ccc16583311c961c9449b400781ea126c00385270245001e13f970b09b2007c1988019002a0b8c09b86b108321e4c12b836f07de1e6c003404189b2007c19982cb0662002400c80f30082149438080470076054cb148fd905c61722020c393003200543ae84d9003e0104198404789b2007c36a8332807b03cc1fd800a80130284004803d002a003c00c8005003e119c5e88a73161e30143a9818d28762ebc1c38bc48013001400c80092e1600545f580cf030a003c00f846717a229cc5878753119a0634a1d80f504fe2fe45d78bc52fe6013a01ec6d700321a0400f801914b600f411c86d7002a003c26c82fb000a094423386d717a22e5c12787bf114500f636b801909b20bec00f8a5b007a2f44587837911461fec3cc8ae103122f140af816517f21b4c7519498807b0054023800e806303cc012402b81e6100c0054025806a08d400e40199dc60092005c0150032002a012c249004a07bc26c804d007a007c198945300960b2c07687270e82005449a8153000a00ac22e835b0a221264018847109c2237c09b85c902be01246978d27189221445a34049800a117427d84d905f65714ae587f500922d7c43e87cc8097136402680f3004a00f400a967b28a6012c31f404d803200aa025c723053901061048179013219ec17385c88057010401284fb09b2007c288804b28a61d043918727066200c414e84d9003e0cc41ad80f3003e0054b85802b0d0e04dc2e4815f2b96350c56382df193e34e2018ca4108aa1a9c018404b802a002a020c02509b20bec1ad80151702007c52e8b4d03b6228c3fa87c1005617f4424826316e608e4104402589b203cc00f8015004a002c01e8041167e003c1988511009612440a98fdf16a5012e079801508061e6c0df404189b200f400f8331052a514c392872306aa0d4c0dd82ff0355009602584fb09b20bec079801f01ba00640208025007a0de415580350bee257c33185912a6a36f4883404b8032009402084d901e6005424d804d03da29040258e85000624d446f404fa93235d414a836a809b17dc002845d0e8a04b462481d10702082c2888d26804b0014012845d009a2d1a012c01f004a001422e8a55009b14440264025808200140ed845d0a22136417d804d16be212401240418082) (q (ReplayFast.packedGroup 4 0x4003c01b001d0016006833306620004001803100020034001833302a60cc40168005301a000c1708297081619742af8186800b000c168833280030044000875b288e001431e4001afb2003400882ff00120b7400380010806004c1a9802d06fa00d400e8019046a086a009c2ff05c65f642778013005a0d6c13f806106ae0824598824d04323a8c49e874108fa057c6fe8d192b96263a008c00d00a60034003833300120b5400096f92fb213bc201802d136e1894598837d0eb600745a9978f003d002600680070661001602888ac8003003402980210012008c99e80070002005404a804f0022009400680110002025c00a804100aa014c025803b05f600b419883331b7a0b74155848f09220d442db804900f60bf4002809f00ce1df41a3878f01fe2a24a1881f718dd0086011933d001a001c010803b00a63c240198dbd00860054027402182d2008401d83310666118c14b83b5091e0b441ab84ef00c209fa011c03b0cee00340038e8500560254598804f0eb600ba008c03d0025001e00680230022003a002c04d005200141b18006804734c4007401f806a1ecc88040158076009a008c0150022079400f947f010a006c20180550132122c375804e8037002c00d800302a6008c00a401b802a000c00d93c100ca002a00dd34b0655) (ReplayFast.packedGroup 1 0x2c0018001002e14ba001c26900030004002800d00060194000800d0006054c0038332800b00340298005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38443 : (runProg 6 (evenMask 217) (s38443,get4 s38443 0) p38443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z6820,(R u1 Z3 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4791 u86 86),(R Z7685 u118 118),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5307 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2806,Z6027,Z2806,Z2806⟩⟩,⟨⟨(R Z188 u84 84),Z3827,(R Z7108 u74 74),(R Z188 u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4940 u86 86),(R (R Z7818 u104 104) u108 108),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),(R (R Z5413 u86 86) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3009,Z6290,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z446 65),(R Z4222 u84 84),(R Z7348 u108 108),(R u65 Z446 65)⟩,⟨Z1397,(R Z5056 u124 124),Z1397,Z1397⟩,⟨Z2352,(R Z5669 u36 36),Z2352,Z2352⟩,⟨(R Z3224 u118 118),(R Z6543 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z678,(R Z4538 u96 96),(R Z7471 u104 104),Z678⟩,⟨Z1520,Z5191,Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z5832,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z6656 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R Z6837 u118 118),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4855 u96 96),(R Z7715 u104 104),(R Z967 u84 84)⟩,⟨(R u38 Z1925 38),(R Z5334 u86 86),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2850 127),(R Z6139 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R (R Z7126 u74 74) u118 118),(R u65 Z237 65)⟩,⟨Z1282,(R Z4969 u36 36),(R Z7849 u118 118),Z1282⟩,⟨Z2191,Z5509,Z2191,Z2191⟩,⟨Z3085,Z6416,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4276 u36 36) u86 86),(R (R Z7381 u104 104) u118 118),(R u15 Z518 15)⟩,⟨Z1413,(R Z5080 u86 86),Z1413,Z1413⟩,⟨Z2390,(R (R (R Z5715 u36 36) u96 96) u124 124),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z6567,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4582 u36 36) u124 124),Z7596,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5218 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z5863,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z6686 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R (R Z6864 u104 104) u108 108),(R u1 Z91 1)⟩,⟨(R Z1044 u17 17),Z4891,Z7745,(R Z1044 u17 17)⟩,⟨Z1984,(R Z5360 u86 86),Z1984,Z1984⟩,⟨(R u49 Z2917 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4054 u84 84),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u15 Z315 15)⟩,⟨Z1307,(R Z5004 u96 96),Z1307,Z1307⟩,⟨Z2248,(R Z5564 u124 124),Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R Z6467 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z577,Z4350,(R Z7427 u104 104),Z577⟩,⟨Z1478,(R Z5136 u124 124),Z1478,Z1478⟩,⟨Z2471,(R (R Z5750 u96 96) u124 124),Z2471,Z2471⟩,⟨Z3264,Z6600,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),Z4694,(R Z7638 u108 108),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5247 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,Z5930,Z2656,Z2656⟩,⟨Z3528,(R Z6737 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z149,Z3765,(R Z7057 u74 74),Z149⟩,⟨(R u18 Z1094 18),Z4920,(R Z7792 u118 118),(R u18 Z1094 18)⟩,⟨Z2038,(R (R (R Z5380 u36 36) u86 86) u124 124),Z2038,Z2038⟩,⟨Z2961,Z6258,Z2961,Z2961⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4146 u96 96),(R Z7325 u104 104),(R (R Z374 u6 6) u24 24)⟩,⟨Z1371,Z5033,Z1371,Z1371⟩,⟨Z2321,Z5627,Z2321,Z2321⟩,⟨Z3195,(R Z6507 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z620 15),Z4454,Z7450,(R u15 Z620 15)⟩,⟨Z1503,Z5168,Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R (R Z5781 u36 36) u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z6632 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),(R Z4751 u84 84),(R Z7662 u108 108),(R u15 Z767 15)⟩,⟨Z1800,(R (R Z5274 u36 36) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2701 49),Z5996,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3579,Z6782,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z6825,(R u1 Z9 1)⟩,⟨Z934,(R Z4798 u86 86),(R Z7690 u104 104),Z934⟩,⟨Z1885,(R Z5311 u84 84),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6112 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z193 u84 84),Z3832,(R Z7112 u74 74),(R Z193 u84 84)⟩,⟨Z1235,(R Z4946 u86 86),(R (R Z7824 u104 104) u108 108),Z1235⟩,⟨Z2135,(R (R Z5417 u86 86) u124 124),Z2135,Z2135⟩,⟨Z3018,Z6319,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4238 u84 84),Z7354,(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5063 u36 36) u84 84),Z1401,Z1401⟩,⟨(R u38 Z2362 38),Z5686,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3228 u118 118),Z6548,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4550 u96 96),(R Z7484 u118 118),(R Z695 u6 6)⟩,⟨Z1536,(R (R Z5195 u84 84) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z5836,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z6664,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z6843 u108 108),Z35⟩,⟨(R u18 Z974 18),(R Z4863 u36 36),(R Z7724 u108 108),(R u18 Z974 18)⟩,⟨(R u38 Z1930 38),(R Z5339 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2865,(R (R Z6144 u74 74) u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u70 Z284 70),Z3876,(R (R Z7135 u74 74) u118 118),(R u70 Z284 70)⟩,⟨Z1287,Z4976,Z1287,Z1287⟩,⟨Z2211,(R Z5521 u96 96),Z2211,Z2211⟩,⟨Z3091,(R Z6430 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z543 79),(R Z4294 u86 86),(R Z7389 u108 108),(R u79 Z543 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5085 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5728 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6576 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4634,(R (R Z7613 u104 104) u108 108),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R (R Z5225 u36 36) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),(R Z5869 u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,Z6692,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R Z6868 u104 104),(R u1 Z104 1)⟩,⟨Z1063,(R Z4899 u124 124),(R Z7750 u104 104),Z1063⟩,⟨Z2002,(R (R Z5365 u86 86) u96 96),Z2002,Z2002⟩,⟨(R u49 Z2929 49),(R Z6168 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4084 u36 36),(R Z7171 u74 74),(R u79 Z328 79)⟩,⟨Z1321,(R (R Z5010 u96 96) u124 124),Z1321,Z1321⟩,⟨(R (R Z2263 u36 36) u42 42),Z5581,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6474 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z585,(R Z4378 u96 96),(R Z7432 u118 118),Z585⟩,⟨Z1482,(R Z5142 u96 96),Z1482,Z1482⟩,⟨Z2479,(R Z5763 u36 36),Z2479,Z2479⟩,⟨(R u63 Z3268 63),(R Z6611 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4716 u124 124),Z7642,(R u79 Z754 79)⟩,⟨(R u106 Z1753 106),(R Z5257 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2670 u36 36),(R Z5960 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3540,(R Z6747 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z162,Z3774,(R Z7070 u74 74),Z162⟩,⟨Z1148,(R (R Z4926 u84 84) u96 96),(R Z7799 u104 104),Z1148⟩,⟨(R u38 Z2045 38),(R Z5394 u86 86),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2978,(R Z6268 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z378 u24 24),Z4170,Z7333,(R Z378 u24 24)⟩,⟨Z1381,Z5043,Z1381,Z1381⟩,⟨Z2329,(R Z5648 u124 124),Z2329,Z2329⟩,⟨Z3199,(R Z6515 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),Z4482,(R Z7454 u104 104),(R u79 Z645 79)⟩,⟨Z1508,Z5178,Z1508,Z1508⟩,⟨(R u113 Z2529 113),(R Z5785 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z6639 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),(R Z4771 u84 84),(R Z7669 u104 104),(R u79 Z788 79)⟩,⟨Z1813,(R Z5288 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z6006,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z6786 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z6829,(R u65 Z20 65)⟩,⟨(R Z940 u17 17),(R Z4824 u124 124),(R Z7695 u118 118),(R Z940 u17 17)⟩,⟨Z1912,(R (R Z5317 u36 36) u86 86),Z1912,Z1912⟩,⟨Z2829,(R Z6124 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R (R Z7116 u74 74) u118 118),(R u1 Z211 1)⟩,⟨(R Z1259 u17 17),(R (R Z4950 u86 86) u124 124),(R (R Z7828 u104 104) u118 118),(R Z1259 u17 17)⟩,⟨(R u106 Z2179 106),(R Z5463 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z6334,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z473,(R Z4254 u86 86),(R Z7360 u118 118),Z473⟩,⟨Z1405,(R Z5070 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2375 106),Z5701,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3234 63),Z6554,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4560 u36 36),(R Z7573 u108 108),(R u70 Z706 70)⟩,⟨(R Z1549 u96 96),(R (R Z5200 u84 84) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5855 u124 124),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3437,(R Z6674 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3701,(R Z6851 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z984 18),(R Z4867 u36 36),(R Z7728 u118 118),(R u18 Z984 18)⟩,⟨(R u38 Z1938 38),(R Z5348 u86 86),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2882 u24 24),(R (R Z6151 u74 74) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z3881,(R Z7149 u74 74),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨(R u18 Z1296 18),Z4987,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2229,(R (R Z5540 u96 96) u124 124),Z2229,Z2229⟩,⟨Z3096,Z6446,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4306 u86 86) u124 124),(R Z7395 u118 118),(R u79 Z551 79)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5103,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5738 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6584 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R Z7618 u108 108),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),(R Z5232 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z5874,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z6703 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z6874 u108 108),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R Z4910 u96 96),(R Z7759 u108 108),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z5370 u86 86) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z6244,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4108,Z7297,(R u79 Z340 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5016 u36 36),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2295,(R Z5587 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6488 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z608,Z4406,(R Z7437 u104 104),Z608⟩,⟨Z1494,(R Z5147 u96 96),Z1494,Z1494⟩,⟨(R Z2504 u104 104),(R Z5767 u36 36),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3272 63),Z6619,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4734 u84 84),Z7648,(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R (R Z5264 u84 84) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2685,Z5980,Z2685,Z2685⟩,⟨Z3555,Z6769,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3799,(R (R Z7075 u74 74) u104 104),(R Z167 u36 36)⟩,⟨(R u88 Z1158 88),(R Z4932 u84 84),(R Z7806 u118 118),(R u88 Z1158 88)⟩,⟨Z2083,(R Z5405 u86 86),Z2083,Z2083⟩,⟨(R Z2988 u42 42),(R Z6276 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4190 u84 84) u86 86),Z7337,(R u70 Z390 70)⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨Z2342,(R Z5657 u96 96),Z2342,Z2342⟩,⟨Z3203,(R Z6527 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4498,(R Z7463 u108 108),(R u79 Z656 79)⟩,⟨Z1512,Z5183,Z1512,Z1512⟩,⟨(R u113 Z2533 113),Z5823,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3353,(R (R Z6646 u104 104) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R Z810 u96 96),(R Z4778 u84 84),(R Z7673 u108 108),(R Z810 u96 96)⟩,⟨Z1847,(R Z5299 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2745 113),(R Z6012 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z6791 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z6833,(R u65 Z24 65)⟩,⟨Z961,Z4845,(R Z7707 u108 108),Z961⟩,⟨(R Z1919 u102 102),(R Z5327 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6130 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3860,(R (R Z7121 u74 74) u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1265,Z4962,(R (R Z7832 u104 104) u118 118),Z1265⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5495,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3062 127),Z6408,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4270 u86 86) u96 96),(R Z7375 u118 118),(R Z483 u42 42)⟩,⟨Z1409,(R Z5074 u86 86),Z1409,Z1409⟩,⟨(R u106 Z2381 106),(R (R Z5709 u36 36) u96 96),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3239 63),(R Z6562 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z713,(R Z4576 u36 36),Z7587,Z713⟩,⟨Z1553,(R (R Z5205 u84 84) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z5859,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z6680 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z6859,(R u65 Z65 65)⟩,⟨Z1023,Z4880,(R Z7739 u118 118),Z1023⟩,⟨(R u38 (R Z1950 u6 6) 38),(R (R Z5352 u86 86) u96 96),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u88 Z2892 88),(R Z6156 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3982 u84 84),(R (R Z7155 u74 74) u104 104),(R u15 Z305 15)⟩,⟨(R u18 Z1302 18),Z4998,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2237 u108 108),(R Z5548 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3126 63),Z6455,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z562,Z4322,Z7422,Z562⟩,⟨Z1455,(R Z5127 u96 96),Z1455,Z1455⟩,⟨Z2454,(R Z5744 u96 96),Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6592,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4686 u124 124),(R Z7632 u118 118),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5243 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z5902,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z6711 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z6879 u118 118),(R u65 Z129 65)⟩,⟨Z1075,Z4916,(R Z7768 u118 118),Z1075⟩,⟨Z2029,(R (R Z5376 u36 36) u86 86),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6252,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4123 u84 84),(R Z7302 u108 108),(R u79 Z346 79)⟩,⟨Z1364,(R Z5020 u36 36),Z1364,Z1364⟩,⟨Z2304,(R Z5607 u96 96),Z2304,Z2304⟩,⟨Z3182,Z6495,Z3182,Z3182⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4419,Z7445,(R (R Z615 u74 74) u108 108)⟩,⟨Z1499,(R Z5154 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R (R Z5777 u36 36) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z6624 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4743,Z7657,(R u15 Z763 15)⟩,⟨Z1796,(R (R Z5269 u36 36) u84 84),Z1796,Z1796⟩,⟨(R (R Z2697 u84 84) u124 124),Z5988,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3572,Z6775,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z178,Z3814,(R Z7097 u74 74),Z178⟩,⟨(R u88 Z1165 88),(R Z4936 u84 84),(R Z7813 u118 118),(R u88 Z1165 88)⟩,⟨(R Z2108 u42 42),(R Z5409 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),Z6284,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,(R Z4206 u84 84),(R Z7341 u118 118),Z406⟩,⟨Z1393,(R Z5052 u124 124),Z1393,Z1393⟩,⟨Z2347,(R (R Z5661 u96 96) u124 124),Z2347,Z2347⟩,⟨Z3215,Z6536,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4522 u96 96),Z7467,(R u79 Z660 79)⟩,⟨Z1516,Z5187,Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z5828,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z6651 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u18 Z875 18),(R Z4785 u86 86),(R (R Z7680 u108 108) u118 118),(R u18 Z875 18)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5303 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2768,Z6020,Z2768,Z2768⟩,⟨Z3617,(R Z6816 u118 118),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z6821,(R u1 Z4 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4795 u86 86),Z7686,(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5308 u84 84) u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2808 63),Z6028,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z189,Z3829,(R Z7109 u74 74),Z189⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4941 u86 86) u96 96),(R Z7820 u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),(R Z5414 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3010 106),Z6292,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4230 u84 84),Z7349,(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5057 u84 84) u86 86),Z1398,Z1398⟩,⟨(R u38 Z2356 38),(R (R Z5670 u36 36) u124 124),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3225 u118 118),(R Z6544 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z690,(R Z4540 u96 96),(R (R Z7472 u104 104) u118 118),Z690⟩,⟨Z1521,(R Z5192 u124 124),Z1521,Z1521⟩,⟨(R u49 Z2543 49),(R Z5833 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z6659,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z6838,(R u65 Z29 65)⟩,⟨Z969,(R (R Z4857 u96 96) u124 124),(R (R Z7716 u104 104) u118 118),Z969⟩,⟨(R u38 Z1926 38),(R Z5336 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2852 127),(R Z6140 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R Z7127 u74 74),(R u65 Z238 65)⟩,⟨Z1283,Z4971,(R Z7852 u118 118),Z1283⟩,⟨Z2197,(R Z5510 u96 96),Z2197,Z2197⟩,⟨Z3086,(R Z6422 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),(R Z4282 u86 86),(R Z7382 u104 104),(R u15 Z519 15)⟩,⟨Z1414,(R Z5082 u86 86),Z1414,Z1414⟩,⟨(R u106 Z2393 106),(R (R Z5716 u36 36) u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3248 127),Z6568,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4584 u36 36) u124 124),Z7604,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5220 u84 84) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5864 u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z6687 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R Z6865 u104 104),(R u1 Z92 1)⟩,⟨(R Z1045 u17 17),(R Z4892 u124 124),(R Z7746 u118 118),(R Z1045 u17 17)⟩,⟨Z1989,(R (R Z5361 u86 86) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2920 49),(R (R Z6164 u74 74) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4058 u86 86),(R (R Z7166 u74 74) u108 108),(R u15 Z317 15)⟩,⟨(R u18 Z1308 18),(R Z5006 u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2249,Z5573,Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R Z6468 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,Z4354,(R Z7429 u108 108),Z579⟩,⟨Z1479,Z5137,Z1479,Z1479⟩,⟨Z2475,(R Z5751 u96 96),Z2475,Z2475⟩,⟨(R u63 Z3265 63),(R Z6603 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4696,Z7639,(R u79 Z751 79)⟩,⟨Z1712,(R (R Z5248 u36 36) u84 84),Z1712,Z1712⟩,⟨Z2658,(R Z5934 u108 108),Z2658,Z2658⟩,⟨Z3531,(R (R Z6741 u74 74) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z152,Z3767,(R (R Z7061 u74 74) u104 104),Z152⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4921 u84 84) u86 86),(R Z7794 u118 118),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2039,(R (R Z5381 u36 36) u86 86),Z2039,Z2039⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨(R Z375 u6 6),(R Z4148 u96 96),(R Z7330 u118 118),(R Z375 u6 6)⟩,⟨Z1375,(R Z5034 u124 124),Z1375,Z1375⟩,⟨Z2326,Z5628,Z2326,Z2326⟩,⟨Z3196,(R Z6508 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R Z7451 u118 118),(R u15 Z621 15)⟩,⟨Z1504,Z5169,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z5782 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z6634 u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),(R Z4752 u86 86),Z7664,(R u15 Z768 15)⟩,⟨Z1808,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z5999,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,Z6783,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z6826,(R u1 Z12 1)⟩,⟨Z935,(R Z4815 u96 96),(R Z7692 u108 108),Z935⟩,⟨Z1886,(R (R Z5312 u84 84) u124 124),Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6118 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z194,Z3842,(R (R Z7113 u74 74) u108 108),Z194⟩,⟨Z1236,(R Z4947 u86 86),(R (R (R Z7825 u104 104) u108 108) u118 118),Z1236⟩,⟨(R u106 Z2167 106),Z5418,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3023 63),(R Z6322 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4242 u84 84),(R Z7355 u104 104),(R Z455 u74 74)⟩,⟨Z1402,(R Z5067 u84 84),Z1402,Z1402⟩,⟨(R u38 Z2363 38),Z5694,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3229 u118 118),(R Z6550 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4551 u96 96),(R Z7486 u118 118),(R Z696 u6 6)⟩,⟨Z1545,(R (R Z5196 u84 84) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2547 49),(R Z5837 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z6667 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,Z6845,(R u1 Z37 1)⟩,⟨Z978,(R Z4864 u36 36),(R (R Z7725 u108 108) u118 118),Z978⟩,⟨(R u38 Z1932 38),(R Z5340 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2871,(R Z6147 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3878,(R Z7136 u74 74),(R (R u70 Z294 70) u86 86)⟩,⟨Z1288,(R Z4977 u124 124),Z1288,Z1288⟩,⟨Z2212,(R Z5530 u124 124),Z2212,Z2212⟩,⟨Z3093,(R Z6432 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z544 79),(R Z4298 u86 86),(R (R Z7390 u108 108) u118 118),(R u79 Z544 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5086 u86 86) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5729 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6579,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4636,(R Z7615 u104 104),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z5227 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),Z5870,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z6695 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z6869 u108 108),(R u65 Z115 65)⟩,⟨Z1064,Z4900,(R Z7751 u104 104),Z1064⟩,⟨Z2015,(R (R Z5367 u86 86) u96 96),Z2015,Z2015⟩,⟨(R u49 Z2930 49),Z6234,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4098,(R (R Z7172 u74 74) u118 118),(R u79 Z331 79)⟩,⟨Z1327,(R Z5011 u96 96),Z1327,Z1327⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5582 u124 124),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6476 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z588,(R Z4384 u36 36),Z7434,Z588⟩,⟨Z1483,(R Z5144 u96 96),Z1483,Z1483⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5764 u36 36),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z6612 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4718,Z7644,(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5258 u36 36) u84 84) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2671 u36 36),Z5966,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3542,Z6764,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3793,(R Z7071 u74 74),(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z4927 u36 36) u84 84),(R Z7800 u104 104),(R Z1153 u24 24)⟩,⟨(R u38 Z2046 38),(R (R Z5395 u86 86) u124 124),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2980,Z6270,Z2980,Z2980⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4174,Z7334,(R (R Z379 u6 6) u24 24)⟩,⟨Z1382,Z5044,Z1382,Z1382⟩,⟨Z2330,(R Z5650 u124 124),Z2330,Z2330⟩,⟨Z3200,(R Z6516 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4490,Z7458,(R u79 Z646 79)⟩,⟨Z1509,Z5179,Z1509,Z1509⟩,⟨(R u113 Z2530 113),(R (R Z5786 u36 36) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z6640 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4773 u84 84) u96 96),(R Z7670 u104 104),(R u79 Z789 79)⟩,⟨Z1814,(R Z5289 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z6007,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R Z6788 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z6830,(R u65 Z21 65)⟩,⟨(R Z941 u17 17),(R Z4827 u96 96),(R Z7698 u104 104),(R Z941 u17 17)⟩,⟨Z1913,(R Z5323 u86 86),Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R Z6126 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R Z7117 u74 74),(R u1 Z213 1)⟩,⟨(R Z1260 u17 17),(R Z4951 u86 86),(R Z7829 u104 104),(R Z1260 u17 17)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5467 u36 36),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3056 127),Z6346,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z480,(R Z4258 u86 86),(R Z7363 u104 104),Z480⟩,⟨Z1406,(R (R Z5071 u84 84) u124 124),Z1406,Z1406⟩,⟨Z2377,(R Z5703 u124 124),Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z6555,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z707,(R Z4568 u36 36),(R Z7576 u118 118),Z707⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5202 u84 84) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5856,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3439,(R Z6675 u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R Z6854 u118 118),(R u1 Z44 1)⟩,⟨(R u18 Z985 18),Z4877,(R Z7730 u118 118),(R u18 Z985 18)⟩,⟨(R u38 Z1941 38),(R Z5349 u86 86),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2883 u24 24),(R (R Z6152 u74 74) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3882,(R Z7151 u74 74),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨(R u18 Z1297 18),(R Z4989 u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2230,(R Z5543 u36 36),Z2230,Z2230⟩,⟨Z3097,Z6448,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4308 u86 86) u124 124),(R Z7397 u118 118),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5104 u96 96),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5739 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z6587,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R Z7626 u108 108),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5233 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z5875,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z6704 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z6875 u108 108),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z4911 u36 36),(R (R Z7761 u108 108) u118 118),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),(R (R (R Z5371 u86 86) u96 96) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6246,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4114 u124 124),Z7298,(R u79 Z341 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5017 u36 36),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2300,(R (R Z5598 u36 36) u96 96),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6490,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4414 u124 124),(R Z7439 u108 108),(R Z612 u74 74)⟩,⟨Z1495,(R Z5149 u36 36),Z1495,Z1495⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5774 u36 36),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),Z6620,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4735 u86 86),Z7649,(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R (R Z5265 u84 84) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2694 u124 124),Z5982,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3557,Z6771,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z172,Z3800,(R Z7081 u74 74),Z172⟩,⟨(R u88 Z1159 88),(R Z4933 u84 84),(R Z7809 u108 108),(R u88 Z1159 88)⟩,⟨(R Z2104 u42 42),(R (R Z5406 u86 86) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),Z6278,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4191 u84 84) u86 86),(R Z7338 u108 108),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1389,(R Z5049 u124 124),Z1389,Z1389⟩,⟨Z2343,(R Z5658 u96 96),Z2343,Z2343⟩,⟨Z3209,(R Z6528 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4502,Z7464,(R u79 Z657 79)⟩,⟨Z1513,Z5184,Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z5824,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R (R Z6647 u104 104) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4780 u84 84),(R Z7676 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R Z5300 u84 84),Z1848,Z1848⟩,⟨(R Z2750 u118 118),Z6015,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3614,Z6807,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z6834 u108 108),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4848,Z7708,(R Z964 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5328 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6131 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3861,(R Z7122 u74 74),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1268,(R Z4964 u124 124),(R Z7843 u108 108),Z1268⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5497 u124 124),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u127 Z3063 127),Z6410,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4271 u86 86) u96 96),(R (R Z7378 u104 104) u108 108),(R Z484 u42 42)⟩,⟨Z1410,(R Z5075 u86 86),Z1410,Z1410⟩,⟨Z2384,(R (R Z5712 u36 36) u96 96),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z6563 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4578 u36 36),Z7589,(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5860 u124 124),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3458,(R (R Z6682 u108 108) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3719,Z6860,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1025,(R Z4881 u124 124),(R Z7741 u104 104),Z1025⟩,⟨Z1977,(R (R Z5353 u36 36) u86 86),Z1977,Z1977⟩,⟨(R u88 Z2903 88),(R Z6159 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4008 u96 96),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u15 Z308 15)⟩,⟨(R u18 Z1303 18),(R Z5000 u124 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2238 u108 108),(R (R Z5549 u36 36) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),Z6456,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z565,(R Z4326 u96 96),Z7423,Z565⟩,⟨Z1456,(R Z5128 u36 36),Z1456,Z1456⟩,⟨Z2465,(R Z5747 u96 96),Z2465,Z2465⟩,⟨(R u127 Z3260 127),(R Z6595 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4688 u124 124),Z7633,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5244 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z5907,Z2647,Z2647⟩,⟨Z3517,(R Z6712 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z6881 u118 118),(R u65 Z130 65)⟩,⟨(R u18 Z1081 18),Z4917,(R Z7769 u104 104),(R u18 Z1081 18)⟩,⟨(R u38 Z2032 38),(R (R Z5377 u36 36) u86 86),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2955 113),Z6254,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R Z4126 u86 86),Z7303,Z349⟩,⟨Z1366,Z5030,Z1366,Z1366⟩,⟨Z2317,(R Z5611 u36 36),Z2317,Z2317⟩,⟨Z3184,Z6496,Z3184,Z3184⟩⟩,⟨⟨(R Z616 u108 108),Z4422,(R Z7446 u104 104),(R Z616 u108 108)⟩,⟨Z1500,(R (R Z5155 u36 36) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2516 49),(R Z5778 u36 36),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3298 127),Z6627,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4745,(R Z7658 u118 118),(R u15 Z764 15)⟩,⟨Z1797,(R (R Z5271 u36 36) u84 84),Z1797,Z1797⟩,⟨(R (R Z2698 u84 84) u124 124),Z5990,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3575,Z6776,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z180,Z3820,(R (R Z7100 u74 74) u104 104),Z180⟩,⟨Z1181,(R Z4937 u86 86),(R Z7815 u118 118),Z1181⟩,⟨(R u106 Z2110 106),(R (R Z5410 u86 86) u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2998,(R Z6286 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4210 u84 84) u96 96),Z7342,(R u1 Z414 1)⟩,⟨Z1394,Z5053,Z1394,Z1394⟩,⟨Z2348,(R Z5662 u96 96),Z2348,Z2348⟩,⟨Z3216,Z6539,Z3216,Z3216⟩⟩,⟨⟨Z669,(R Z4524 u96 96),(R Z7468 u104 104),Z669⟩,⟨Z1517,(R Z5188 u124 124),Z1517,Z1517⟩,⟨(R u113 Z2539 113),Z5829,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3393,(R Z6652 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z4787 u86 86),(R Z7681 u108 108),(R u18 (R Z885 u17 17) 18)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5304 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u38 Z2769 38),(R Z6022 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3618,Z6817,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z6822 u104 104),(R u1 Z5 1)⟩,⟨Z917,(R Z4796 u86 86),(R Z7687 u118 118),Z917⟩,⟨Z1871,(R Z5309 u84 84),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6106 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z7110 u74 74),(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4942 u36 36) u86 86),(R (R Z7821 u104 104) u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2119 106),(R (R Z5415 u86 86) u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3011 106),Z6308,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4232 u84 84),Z7350,(R u65 Z449 65)⟩,⟨Z1399,(R Z5059 u84 84),Z1399,Z1399⟩,⟨(R u38 Z2357 38),(R Z5671 u36 36),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3226,Z6546,Z3226,Z3226⟩⟩,⟨⟨(R Z692 u6 6),(R Z4542 u96 96),(R Z7473 u104 104),(R Z692 u6 6)⟩,⟨Z1532,(R (R Z5193 u84 84) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2544 49),Z5834,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,Z6660,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,Z6840,(R u65 Z30 65)⟩,⟨(R u18 Z972 18),(R Z4858 u96 96),(R Z7717 u104 104),(R u18 Z972 18)⟩,⟨(R u38 Z1927 38),(R Z5337 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2859,(R (R Z6142 u74 74) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7129 u74 74),(R u65 Z239 65)⟩,⟨Z1285,Z4973,Z1285,Z1285⟩,⟨Z2198,(R Z5519 u124 124),Z2198,Z2198⟩,⟨Z3087,(R Z6424 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),(R Z4290 u86 86),(R Z7386 u118 118),(R u15 Z531 15)⟩,⟨Z1418,(R Z5083 u86 86),Z1418,Z1418⟩,⟨(R Z2398 u102 102),(R Z5726 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),Z6572,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4586 u36 36),(R Z7610 u118 118),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5222 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z5865,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,(R Z6688 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R Z6866 u104 104),(R u1 Z100 1)⟩,⟨(R Z1046 u17 17),Z4893,(R Z7748 u104 104),(R Z1046 u17 17)⟩,⟨Z1990,(R Z5362 u86 86),Z1990,Z1990⟩,⟨(R u49 Z2921 49),(R Z6166 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4060 u86 86),(R Z7169 u74 74),(R u15 Z318 15)⟩,⟨Z1315,(R Z5008 u96 96),Z1315,Z1315⟩,⟨Z2252,(R Z5575 u124 124),Z2252,Z2252⟩,⟨(R u127 Z3152 127),Z6470,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z580,Z4366,Z7430,Z580⟩,⟨Z1480,(R (R Z5138 u36 36) u96 96),Z1480,Z1480⟩,⟨Z2477,(R (R Z5752 u96 96) u124 124),Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R Z6604 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4710,Z7640,(R u79 Z752 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5254 u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2665,(R Z5947 u118 118),Z2665,Z2665⟩,⟨Z3536,(R Z6745 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z155,Z3771,(R (R Z7066 u74 74) u118 118),Z155⟩,⟨Z1129,(R Z4923 u84 84),(R Z7796 u118 118),Z1129⟩,⟨Z2040,(R Z5391 u86 86),Z2040,Z2040⟩,⟨Z2966,Z6264,Z2966,Z2966⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4152 u36 36),Z7331,(R (R Z376 u6 6) u24 24)⟩,⟨Z1376,Z5035,Z1376,Z1376⟩,⟨Z2327,Z5640,Z2327,Z2327⟩,⟨Z3197,Z6512,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R Z4470 u96 96),Z7452,(R u15 Z622 15)⟩,⟨Z1506,(R Z5170 u124 124),Z1506,Z1506⟩,⟨(R u113 Z2527 113),(R Z5783 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R Z6635 u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z785 79),Z4762,(R Z7665 u118 118),(R u79 Z785 79)⟩,⟨Z1809,(R (R Z5276 u36 36) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6000,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z6784,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3644,(R Z6827 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z938 u17 17),(R Z4816 u36 36),Z7693,(R Z938 u17 17)⟩,⟨Z1897,(R Z5315 u86 86),Z1897,Z1897⟩,⟨(R u63 Z2821 63),(R Z6120 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3843,(R Z7114 u74 74),(R u1 Z206 1)⟩,⟨(R Z1256 u17 17),(R Z4948 u86 86),(R (R Z7826 u104 104) u108 108),(R Z1256 u17 17)⟩,⟨(R u106 Z2168 106),(R Z5429 u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3024 63),(R Z6323 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z465,(R (R Z4246 u84 84) u124 124),(R Z7357 u108 108),Z465⟩,⟨Z1403,(R Z5068 u84 84),Z1403,Z1403⟩,⟨Z2364,(R Z5696 u124 124),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z6551 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4552 u96 96),Z7567,(R Z697 u6 6)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5853,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3420,Z6671,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3697,(R Z6846 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z979,(R Z4865 u36 36),(R Z7726 u108 108),Z979⟩,⟨(R u38 Z1935 38),(R (R Z5341 u86 86) u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2876,(R Z6148 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3879,(R (R Z7143 u74 74) u118 118),(R (R u70 Z295 70) u102 102)⟩,⟨(R u18 Z1290 18),Z4978,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2214,Z5531,Z2214,Z2214⟩,⟨Z3094,Z6434,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z545 79),(R Z4300 u86 86),Z7392,(R u79 Z545 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5087 u86 86),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5730 u96 96) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6580,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R (R Z7616 u104 104) u118 118),(R u15 Z735 15)⟩,⟨Z1629,(R Z5229 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R Z5871 u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R Z6696 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z6870,(R u65 Z116 65)⟩,⟨Z1065,(R Z4904 u84 84),(R (R Z7752 u104 104) u118 118),Z1065⟩,⟨Z2016,(R (R Z5368 u86 86) u96 96),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6236,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4100,Z7295,(R u79 Z334 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5013 u36 36),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5584 u124 124),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),Z6482,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,Z4390,Z7435,Z590⟩,⟨Z1490,(R Z5145 u96 96),Z1490,Z1490⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5765 u36 36),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),Z6615,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4726,(R Z7645 u104 104),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5260 u84 84) u96 96),Z1765,Z1765⟩,⟨(R Z2673 u36 36),Z5968,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3543,Z6767,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3794,(R Z7072 u74 74),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R Z4929 u84 84),(R (R Z7801 u104 104) u118 118),(R Z1154 u24 24)⟩,⟨Z2050,(R Z5396 u86 86),Z2050,Z2050⟩,⟨(R Z2986 u42 42),Z6272,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4182 u124 124),Z7335,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1383,(R Z5045 u124 124),Z1383,Z1383⟩,⟨Z2338,(R (R Z5653 u36 36) u96 96),Z2338,Z2338⟩,⟨Z3201,Z6519,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R Z7459 u118 118),(R u79 Z647 79)⟩,⟨Z1510,Z5180,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z5787 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z6643 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4774 u36 36) u84 84),(R (R Z7671 u104 104) u118 118),(R u79 Z791 79)⟩,⟨Z1815,(R (R Z5290 u84 84) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6008,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,Z6789,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z6831,(R u65 Z22 65)⟩,⟨(R Z943 u17 17),(R Z4836 u124 124),(R Z7703 u118 118),(R Z943 u17 17)⟩,⟨Z1917,(R (R Z5325 u86 86) u124 124),Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R Z6127 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3858,(R Z7118 u74 74),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1262,Z4952,(R (R Z7830 u104 104) u118 118),Z1262⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5469 u36 36),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3057 127),Z6404,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4262 u86 86),(R Z7368 u118 118),(R Z481 u42 42)⟩,⟨Z1407,(R Z5072 u84 84),Z1407,Z1407⟩,⟨Z2378,Z5704,Z2378,Z2378⟩,⟨(R u63 Z3237 63),Z6559,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4572 u36 36),Z7577,(R u70 Z711 70)⟩,⟨(R Z1551 u86 86),(R (R Z5203 u84 84) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2569 113),Z5857,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R Z6676 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3704,(R Z6856 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z986 18),Z4878,Z7731,(R u18 Z986 18)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R (R Z5350 u86 86) u124 124),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R Z2884 u24 24),(R Z6154 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z3885,(R (R (R Z7153 u74 74) u104 104) u108 108),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨Z1298,(R Z4991 u96 96),Z1298,Z1298⟩,⟨Z2235,(R Z5545 u36 36),Z2235,Z2235⟩,⟨Z3124,Z6452,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4310 u86 86),Z7415,(R u79 Z556 79)⟩,⟨Z1447,(R Z5113 u124 124),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5740 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6588,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4680,(R Z7630 u118 118),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5236 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z5890,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,Z6707,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R (R Z6876 u108 108) u118 118),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z4913,(R Z7764 u118 118),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z5372 u86 86) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),Z6248,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4116 u124 124),Z7299,(R u79 Z343 79)⟩,⟨Z1341,(R Z5018 u36 36),Z1341,Z1341⟩,⟨Z2301,(R Z5604 u96 96),Z2301,Z2301⟩,⟨Z3175,Z6492,Z3175,Z3175⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4415 u124 124),Z7441,(R (R Z613 u74 74) u108 108)⟩,⟨Z1496,(R Z5152 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z5775 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6622 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4737,(R Z7650 u118 118),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2695 u84 84) u124 124),Z5984,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3560,(R Z6772 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z174,Z3811,(R Z7095 u74 74),Z174⟩,⟨(R u88 Z1161 88),(R Z4934 u84 84),(R (R Z7810 u108 108) u118 118),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),(R Z5407 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),Z6280,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4194 u84 84),Z7339,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1390,Z5050,Z1390,Z1390⟩,⟨Z2344,(R Z5659 u96 96),Z2344,Z2344⟩,⟨Z3210,Z6532,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),(R Z4506 u124 124),Z7465,(R u79 Z658 79)⟩,⟨Z1514,(R Z5185 u124 124),Z1514,Z1514⟩,⟨(R u113 Z2536 113),Z5825,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R (R Z6648 u104 104) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4782 u84 84) u124 124),(R Z7678 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,(R (R Z5301 u84 84) u124 124),Z1854,Z1854⟩,⟨Z2755,Z6016,Z2755,Z2755⟩,⟨Z3615,(R Z6811 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z6835,(R u65 Z26 65)⟩,⟨(R Z965 u84 84),(R (R Z4849 u36 36) u96 96),(R Z7710 u118 118),(R Z965 u84 84)⟩,⟨(R Z1922 u102 102),(R (R Z5329 u86 86) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6132 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R Z7124 u74 74),(R u65 Z232 65)⟩,⟨Z1271,Z4966,(R (R Z7844 u108 108) u118 118),Z1271⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5499,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R Z3068 u124 124),Z6411,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4272 u86 86) u96 96),(R Z7379 u104 104),(R Z485 u42 42)⟩,⟨Z1411,(R (R Z5077 u86 86) u96 96),Z1411,Z1411⟩,⟨(R u106 Z2386 106),(R (R Z5713 u36 36) u96 96),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3242 63),(R Z6564 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4579 u36 36),(R Z7590 u104 104),(R Z720 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5207 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z5861,Z2594,Z2594⟩,⟨Z3460,(R (R Z6683 u108 108) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z6861 u118 118),Z88⟩,⟨Z1026,Z4889,(R Z7743 u108 108),Z1026⟩,⟨Z1978,(R Z5355 u86 86),Z1978,Z1978⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6160 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R (R Z7157 u74 74) u104 104),(R u15 Z309 15)⟩,⟨(R u18 Z1305 18),Z5001,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2240 u108 108),Z5560,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),Z6460,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z568,(R Z4328 u96 96),Z7424,Z568⟩,⟨Z1470,Z5134,Z1470,Z1470⟩,⟨Z2466,(R (R Z5748 u96 96) u124 124),Z2466,Z2466⟩,⟨(R u127 Z3261 127),(R Z6596 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4690,Z7635,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5245 u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z5914,Z2652,Z2652⟩,⟨Z3521,(R Z6733 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z6883 u118 118),Z139⟩,⟨(R u18 Z1083 18),Z4918,(R Z7774 u118 118),(R u18 Z1083 18)⟩,⟨(R u38 Z2033 38),(R (R Z5378 u36 36) u86 86),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2956 113),Z6255,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4138,Z7304,Z353⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨Z2318,(R Z5613 u36 36),Z2318,Z2318⟩,⟨Z3188,Z6500,Z3188,Z3188⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4426 u96 96),(R Z7448 u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1501,(R Z5156 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R Z5779 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6628,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z765 15),Z4747,Z7659,(R u15 Z765 15)⟩,⟨Z1798,(R (R Z5272 u36 36) u84 84),Z1798,Z1798⟩,⟨(R (R Z2699 u84 84) u124 124),Z5991,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3577,(R Z6777 u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z182,Z3823,(R Z7106 u74 74),Z182⟩,⟨(R u88 Z1218 88),(R Z4938 u86 86),Z7816,(R u88 Z1218 88)⟩,⟨(R u106 Z2112 106),(R Z5411 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3001 106),(R Z6287 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4214 u36 36) u84 84),Z7343,(R u1 Z415 1)⟩,⟨Z1395,(R Z5054 u124 124),Z1395,Z1395⟩,⟨(R u38 Z2350 38),(R Z5667 u36 36),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3219,Z6540,Z3219,Z3219⟩⟩,⟨⟨Z671,(R Z4534 u96 96),(R (R Z7469 u104 104) u108 108),Z671⟩,⟨Z1518,Z5189,Z1518,Z1518⟩,⟨(R u113 Z2540 113),(R Z5830 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z6654 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R Z4788 u86 86) u96 96),Z7682,(R u18 (R Z886 u17 17) 18)⟩,⟨(R Z1867 u104 104),(R (R Z5305 u84 84) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u38 Z2773 38),(R Z6023 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3619,Z6818,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z6824 u108 108),(R u1 Z8 1)⟩,⟨Z922,(R (R Z4797 u86 86) u124 124),Z7689,Z922⟩,⟨(R u38 Z1873 38),(R (R Z5310 u84 84) u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R Z6108 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z192 u84 84),Z3831,(R (R Z7111 u74 74) u104 104),(R Z192 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4944 u86 86),(R (R Z7823 u104 104) u108 108),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2121,(R Z5416 u86 86),Z2121,Z2121⟩,⟨(R Z3013 u124 124),Z6310,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4234 u84 84),(R Z7351 u118 118),(R u65 Z450 65)⟩,⟨Z1400,(R (R Z5062 u84 84) u96 96),Z1400,Z1400⟩,⟨Z2358,Z5683,Z2358,Z2358⟩,⟨(R Z3227 u118 118),Z6547,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z694,(R Z4544 u96 96),(R (R Z7481 u108 108) u118 118),Z694⟩,⟨Z1533,(R (R Z5194 u84 84) u86 86),Z1533,Z1533⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5835 u124 124),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3413,Z6663,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z6841 u104 104),(R u65 Z34 65)⟩,⟨(R u18 Z973 18),(R Z4860 u36 36),Z7720,(R u18 Z973 18)⟩,⟨(R u38 Z1929 38),(R (R Z5338 u86 86) u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2860,(R (R Z6143 u74 74) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u70 Z275 70),Z3875,(R (R Z7130 u74 74) u104 104),(R u70 Z275 70)⟩,⟨Z1286,Z4975,Z1286,Z1286⟩,⟨Z2204,Z5520,Z2204,Z2204⟩,⟨Z3088,Z6428,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z539 79),(R Z4292 u86 86),(R Z7388 u108 108),(R u79 Z539 79)⟩,⟨Z1423,(R Z5084 u86 86),Z1423,Z1423⟩,⟨Z2401,(R Z5727 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6575 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4588 u36 36),Z7611,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5224 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z5866 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z6691,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3732,(R (R Z6867 u104 104) u118 118),(R u1 Z103 1)⟩,⟨(R Z1048 u17 17),Z4898,(R (R Z7749 u104 104) u108 108),(R Z1048 u17 17)⟩,⟨Z2001,(R (R (R Z5363 u36 36) u86 86) u96 96),Z2001,Z2001⟩,⟨(R u49 Z2926 49),(R Z6167 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4082 u36 36),(R (R Z7170 u74 74) u118 118),(R u15 Z320 15)⟩,⟨Z1318,(R Z5009 u96 96),Z1318,Z1318⟩,⟨Z2261,(R Z5579 u124 124),Z2261,Z2261⟩,⟨(R u127 Z3153 127),Z6472,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z581,Z4374,Z7431,Z581⟩,⟨Z1481,(R Z5140 u96 96),Z1481,Z1481⟩,⟨Z2478,(R Z5762 u36 36),Z2478,Z2478⟩,⟨(R u63 Z3267 63),Z6608,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4714 u124 124),(R Z7641 u118 118),(R u79 Z753 79)⟩,⟨(R u106 Z1752 106),(R Z5255 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2668 u36 36),(R Z5958 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3538,(R (R Z6746 u74 74) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z158,Z3773,(R Z7067 u74 74),Z158⟩,⟨Z1142,(R Z4924 u84 84),(R (R Z7798 u104 104) u108 108),Z1142⟩,⟨(R u38 Z2044 38),(R Z5393 u86 86),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2976,(R Z6266 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4168,Z7332,(R (R Z377 u6 6) u24 24)⟩,⟨Z1377,Z5042,Z1377,Z1377⟩,⟨Z2328,Z5643,Z2328,Z2328⟩,⟨Z3198,(R Z6514 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z4472 u96 96),Z7453,(R u15 Z634 15)⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R (R Z5784 u36 36) u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R (R Z6636 u104 104) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4768 u84 84) u86 86),(R (R Z7668 u104 104) u108 108),(R u79 Z786 79)⟩,⟨Z1812,(R Z5286 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z6003 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z6785,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z6828,(R u65 Z19 65)⟩,⟨(R Z939 u17 17),Z4822,Z7694,(R Z939 u17 17)⟩,⟨Z1911,(R (R Z5316 u86 86) u96 96),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6122 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R Z7115 u74 74),(R u1 Z207 1)⟩,⟨(R Z1257 u17 17),(R Z4949 u86 86),(R Z7827 u104 104),(R Z1257 u17 17)⟩,⟨(R u106 Z2170 106),Z5430,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3025 63),(R Z6330 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,(R Z4250 u84 84),Z7359,Z471⟩,⟨Z1404,(R Z5069 u84 84),Z1404,Z1404⟩,⟨(R u38 Z2368 38),(R Z5700 u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3233 63),(R Z6552 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4558 u36 36),(R Z7571 u104 104),(R u70 Z705 70)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z5854,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,Z6672,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R Z6849 u104 104),(R u1 Z39 1)⟩,⟨Z980,(R (R Z4866 u36 36) u124 124),Z7727,Z980⟩,⟨(R u38 Z1936 38),(R (R Z5342 u36 36) u86 86),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2881 u24 24),(R (R Z6150 u74 74) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z3880,(R Z7144 u74 74),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨(R u18 Z1293 18),(R Z4980 u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2215,(R (R Z5532 u36 36) u96 96),Z2215,Z2215⟩,⟨Z3095,(R Z6442 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z550 79),(R Z4302 u86 86),(R Z7393 u118 118),(R u79 Z550 79)⟩,⟨(R (R Z1444 u84 84) u124 124),(R Z5092 u36 36),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5731 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6583 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4646,(R Z7617 u104 104),(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),(R Z5231 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),(R Z5872 u124 124),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z6699,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z6872 u118 118),(R u65 Z117 65)⟩,⟨Z1069,(R Z4905 u86 86),(R Z7753 u104 104),Z1069⟩,⟨Z2019,(R (R Z5369 u86 86) u96 96),Z2019,Z2019⟩,⟨(R u113 Z2940 113),Z6242,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4106,Z7296,(R u79 Z335 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5015 u36 36),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5586 u124 124),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6487 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z599,Z4400,Z7436,Z599⟩,⟨Z1492,(R (R Z5146 u96 96) u124 124),Z1492,Z1492⟩,⟨(R Z2503 u108 108),(R (R Z5766 u36 36) u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3271 63),Z6616,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,(R Z4730 u124 124),(R Z7647 u108 108),Z758⟩,⟨Z1783,(R (R Z5262 u84 84) u96 96),Z1783,Z1783⟩,⟨Z2679,Z5970,Z2679,Z2679⟩,⟨Z3553,Z6768,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,(R Z7074 u74 74),(R Z165 u36 36)⟩,⟨(R u88 Z1156 88),(R Z4931 u84 84),Z7805,(R u88 Z1156 88)⟩,⟨(R Z2055 u36 36),(R Z5404 u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2987,(R Z6274 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u88 Z385 88),Z4186,(R Z7336 u104 104),(R u88 Z385 88)⟩,⟨Z1387,Z5046,Z1387,Z1387⟩,⟨Z2341,(R Z5655 u96 96),Z2341,Z2341⟩,⟨Z3202,Z6523,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z648 79),Z4494,(R Z7461 u104 104),(R u79 Z648 79)⟩,⟨Z1511,Z5182,Z1511,Z1511⟩,⟨(R u113 Z2532 113),(R (R Z5788 u36 36) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z6644 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z793 79),(R Z4776 u84 84),(R Z7672 u104 104),(R u79 Z793 79)⟩,⟨Z1817,(R Z5298 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6011 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3602,Z6790,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z6832 u104 104),(R u65 Z23 65)⟩,⟨Z960,(R Z4838 u96 96),(R Z7705 u104 104),Z960⟩,⟨(R Z1918 u102 102),(R Z5326 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6128 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3859,(R Z7120 u74 74),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1264,Z4960,(R Z7831 u104 104),Z1264⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z5470 u36 36),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3061 127),Z6406,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4266 u86 86),(R Z7370 u104 104),(R Z482 u42 42)⟩,⟨Z1408,(R Z5073 u86 86),Z1408,Z1408⟩,⟨(R u106 Z2380 106),Z5706,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3238 63),Z6560,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4574 u36 36),(R Z7586 u118 118),(R u70 Z712 70)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5204 u84 84) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2570 113),(R Z5858 u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z6679 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3706,(R Z6858 u108 108),(R u70 (R u65 Z62 65) 70)⟩,⟨Z990,Z4879,(R Z7734 u104 104),Z990⟩,⟨(R u38 (R Z1949 u6 6) 38),(R Z5351 u86 86),(R u38 (R Z1949 u6 6) 38),(R u38 (R Z1949 u6 6) 38)⟩,⟨(R Z2885 u24 24),(R Z6155 u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z300,Z3886,(R (R Z7154 u74 74) u104 104),Z300⟩,⟨(R u18 Z1299 18),Z4996,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2236 u108 108),(R Z5547 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3125 63),Z6454,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4314,(R Z7416 u104 104),(R u79 Z557 79)⟩,⟨Z1452,(R Z5125 u124 124),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5741 u96 96) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6591,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4682,Z7631,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5237 u36 36) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z5891,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R Z6710 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z6878,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z4915,(R Z7766 u118 118),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),(R (R Z5374 u36 36) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6250,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4122 u84 84),(R Z7300 u104 104),(R u79 Z344 79)⟩,⟨Z1343,(R (R Z5019 u36 36) u124 124),Z1343,Z1343⟩,⟨Z2303,(R (R Z5606 u96 96) u124 124),Z2303,Z2303⟩,⟨Z3177,Z6494,Z3177,Z3177⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4416 u124 124),(R Z7442 u118 118),(R (R Z614 u74 74) u108 108)⟩,⟨Z1497,(R Z5153 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z5776 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z6623 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4740 u96 96),(R Z7655 u108 108),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R Z5267 u84 84) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2696 u84 84),Z5986,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3561,(R Z6774 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z176,Z3813,(R Z7096 u74 74),Z176⟩,⟨(R u88 Z1162 88),(R (R Z4935 u84 84) u124 124),Z7812,(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),(R Z5408 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),Z6283,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4202 u84 84),Z7340,(R u88 Z396 88)⟩,⟨Z1392,Z5051,Z1392,Z1392⟩,⟨Z2345,(R Z5660 u96 96),Z2345,Z2345⟩,⟨Z3213,Z6535,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),Z4510,(R Z7466 u118 118),(R u79 Z659 79)⟩,⟨Z1515,Z5186,Z1515,Z1515⟩,⟨(R u113 Z2537 113),(R Z5826 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z6650 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4783 u84 84),(R Z7679 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1860,(R Z5302 u84 84),Z1860,Z1860⟩,⟨(R u38 Z2767 38),Z6019,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3616,Z6814,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z6836,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4851 u96 96),(R (R Z7713 u104 104) u108 108),(R Z966 u84 84)⟩,⟨Z1923,(R (R Z5330 u36 36) u86 86),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6136 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R Z7125 u74 74),(R u65 Z233 65)⟩,⟨Z1274,(R Z4968 u96 96),(R (R Z7846 u108 108) u118 118),Z1274⟩,⟨Z2189,(R Z5504 u124 124),Z2189,Z2189⟩,⟨Z3079,Z6412,Z3079,Z3079⟩⟩,⟨⟨Z512,(R (R Z4274 u36 36) u86 86),(R Z7380 u104 104),Z512⟩,⟨Z1412,(R (R Z5078 u36 36) u86 86),Z1412,Z1412⟩,⟨(R u106 Z2387 106),(R (R Z5714 u36 36) u96 96),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3244 63),Z6566,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4580 u36 36),(R Z7592 u108 108),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5212 u36 36) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z5862 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,(R (R Z6684 u108 108) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z6863 u104 104),(R u1 Z89 1)⟩,⟨Z1027,Z4890,Z7744,Z1027⟩,⟨Z1983,(R Z5359 u86 86),Z1983,Z1983⟩,⟨Z2912,(R (R Z6162 u74 74) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z4046,(R (R Z7163 u74 74) u108 108),(R u15 Z314 15)⟩,⟨(R u18 Z1306 18),(R (R Z5002 u36 36) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2241,Z5562,Z2241,Z2241⟩,⟨(R u63 Z3136 63),Z6464,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z576,Z4338,Z7426,Z576⟩,⟨Z1471,Z5135,Z1471,Z1471⟩,⟨Z2467,(R Z5749 u96 96),Z2467,Z2467⟩,⟨(R u127 Z3263 127),Z6599,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R Z7636 u104 104),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,Z5915,Z2654,Z2654⟩,⟨Z3527,(R Z6736 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7056 u74 74),Z141⟩,⟨Z1085,(R Z4919 u124 124),(R (R Z7780 u104 104) u118 118),Z1085⟩,⟨(R u38 Z2034 38),(R (R Z5379 u36 36) u86 86),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2958 113),Z6256,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z360,Z4142,(R Z7305 u118 118),Z360⟩,⟨Z1370,Z5032,Z1370,Z1370⟩,⟨Z2319,(R (R Z5615 u36 36) u124 124),Z2319,Z2319⟩,⟨Z3194,Z6503,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4450,Z7449,Z618⟩,⟨Z1502,Z5167,Z1502,Z1502⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5780 u36 36),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3317,(R Z6631 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R Z4749 u124 124),(R Z7660 u104 104),(R u15 Z766 15)⟩,⟨Z1799,(R (R Z5273 u36 36) u84 84),Z1799,Z1799⟩,⟨Z2700,Z5992,Z2700,Z2700⟩,⟨Z3578,Z6781,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z185,Z3826,(R Z7107 u74 74),Z185⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4939 u86 86),(R Z7817 u118 118),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2113 106),(R Z5412 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3008 106),(R Z6288 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4216 u36 36) u84 84),(R Z7346 u104 104),(R u1 Z426 1)⟩,⟨Z1396,Z5055,Z1396,Z1396⟩,⟨Z2351,(R Z5668 u36 36),Z2351,Z2351⟩,⟨Z3222,(R Z6541 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z677,(R Z4536 u96 96),(R Z7470 u104 104),Z677⟩,⟨Z1519,(R Z5190 u124 124),Z1519,Z1519⟩,⟨Z2541,Z5831,Z2541,Z2541⟩,⟨Z3395,(R Z6655 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z4789 u36 36) u86 86),(R Z7683 u118 118),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1868 u108 108),(R Z5306 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2775,Z6026,Z2775,Z2775⟩,⟨Z3620,Z6819,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38443 ok38443)
