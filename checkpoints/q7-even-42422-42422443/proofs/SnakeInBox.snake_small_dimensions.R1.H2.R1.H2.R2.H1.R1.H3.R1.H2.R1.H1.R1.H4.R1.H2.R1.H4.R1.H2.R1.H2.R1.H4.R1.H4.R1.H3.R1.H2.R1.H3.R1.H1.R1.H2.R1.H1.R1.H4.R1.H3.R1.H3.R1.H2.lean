import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s28021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996725959720976) (lf 57349) (lf 57349)) (node (lf 133602945179827) (lf 981902372551442516) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 134155384815696) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 909820590465564714) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1400971) (lf 927853686511222860) (lf 1400971) (lf 1400971)) (node (lf 66524279136297) (lf 1004406080929234964) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 7231952413996934955016) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 101160975990840) (lf 2105583) (lf 2105583))) (node (node (lf 12147925125) (lf 1135006070465789992) (lf 12147925125) (lf 12147925125)) (node (lf 1564847) (lf 990896932791222314) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 828743702544842772) (lf 7047274567) (lf 7047274567)) (node (lf 3522861) (lf 8560235113882099269700) (lf 3522861) (lf 3522861))) (node (node (lf 1466531) (lf 1117015864970772532) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 891820484734795844) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577312605488510992464) (lf 7305757421183091310630) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391835))) (node (node (node (lf 1597575) (lf 123156980588590) (lf 1597575) (lf 1597575)) (node (lf 4094107701) (lf 9150666042126304673878) (lf 4094107701) (lf 4094107701)) (node (lf 64327403610181) (lf 127558314950744) (lf 64327403610181) (lf 64327403610181)) (node (lf 1121531563521933496) (lf 7231952437086679138354) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154255887) (lf 15033983060) (lf 3154255887) (lf 3154255887)) (node (lf 1116998273120780468) (lf 1004423673115541524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 882780299661443080) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 1098979471933669432) (lf 8658067569) (lf 8658067569))) (node (node (lf 101165137297544) (lf 1117004865827602472) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630403) (lf 1004411580500721714) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 882786898073387028) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522875) (lf 9003002008747719229510) (lf 3522875) (lf 3522875))) (node (node (lf 7046766631) (lf 1008919578711539770) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 107759388057668) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443662515) (lf 91265371340838) (lf 16443662515) (lf 16443662515)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 837769597188259894) (lf 13221666949) (lf 13221666949)) (node (lf 134702859493557) (lf 882810539452432392) (lf 134702859493557) (lf 134702859493557)) (node (lf 999917328870719638) (lf 1099005860212703327) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 9002920932959310135346) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1225023081257508878) (lf 136354475827320) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 9224227824150620029098) (lf 1004410480183771174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 990866692060708872) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 990895278289190972) (lf 3187075) (lf 3187075))) (node (node (lf 1269909) (lf 1135043453861691432) (lf 1269909) (lf 1269909)) (node (lf 12027736550504384708614) (lf 1004411580903374904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 81371108933652) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 9003002010946742485066) (lf 3211591) (lf 3211591))) (node (node (lf 499755) (lf 927853679062138956) (lf 499755) (lf 499755)) (node (lf 131405532717199) (lf 108858899685446) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 9003056034351061729318) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3506545))) (node (node (node (lf 1122313) (lf 107214866645050) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 74774039224328) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 747672310840082440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 846777892263657528) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 9150395787665754980368) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 1004400584847409194) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 765693306419363860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490067) (lf 1098981670956924988) (lf 3490067) (lf 3490067))) (node (node (lf 778263) (lf 1008918478797242420) (lf 778263) (lf 778263)) (node (lf 127556637982856) (lf 1004413780195098684) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449731119) (lf 9002776811174164250662) (lf 7449731119) (lf 7449731119)) (node (lf 3293521) (lf 134148204101712) (lf 3293521) (lf 3293521))) (node (node (lf 16174817455) (lf 963883575726997582) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 122609103372362) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7305757423382114566186) (lf 8121147479) (lf 8121147479)) (lf 3416479)))) (node (node (node (node (lf 90119) (lf 102265520603176) (lf 90119) (lf 90119)) (node (lf 6863008549520194945170) (lf 1080983764853276756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 990907373118521426) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 1044928579018293290) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11476885643) (lf 123158993854540) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023593) (lf 891794096455729172) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567303803656110156) (lf 828737105475076104) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2056431) (lf 1098979471933440056) (lf 2056431) (lf 2056431))) (node (node (lf 1237127) (lf 123157516566568) (lf 1237127) (lf 1237127)) (node (lf 96718788228421268288241696) (lf 1044957720505810986) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 7453331363877431509012) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 1044942872669519940) (lf 3277107) (lf 3277107))) (node (node (lf 30239724216359) (lf 7527136373262611120182) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 107758515519556) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 846767996659007526) (lf 16175194345) (lf 16175194345)) (lf 3195229))) (node (node (node (lf 7158066364012550996100) (lf 1135014320159031342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094074901) (lf 1117024664016584816) (lf 4094074901) (lf 4094074901)) (node (lf 51132995510293) (lf 134148203995224) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 9002839868166017318962) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 981902379597906006) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 81371108990996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 909801896888844296) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 8117450201319434911804) (lf 8657969217) (lf 8657969217))) (node (node (lf 12349243528) (lf 1117005965339246632) (lf 12349243528) (lf 12349243528)) (node (lf 11953940565911115702338) (lf 1044932977064927282) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803303) (lf 9002920916466635718676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 945866977925791818) (lf 3440961) (lf 3440961))) (node (node (lf 3825541129) (lf 1008926175781404730) (lf 3825541129) (lf 3825541129)) (node (lf 121509793849541) (lf 1099000917779185732) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 1098969576328790054) (lf 16846315699) (lf 16846315699)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 123157517459510) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675520925874) (lf 909801897895477256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526426882133) (lf 6567707497755597504520) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366109) (lf 9002956961756329164850) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187977) (lf 1135039058432458864) (lf 1187977) (lf 1187977)) (node (lf 1548349) (lf 1004418176765280294) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 6936723450620822208532) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 945859281747066940) (lf 3318163) (lf 3318163))) (node (node (lf 1548437) (lf 7084369478396991160372) (lf 1548437) (lf 1548437)) (node (lf 13893165191) (lf 990893079467360312) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 9003001981259928535060) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 115454627168336) (lf 3342663) (lf 3342663))) (node (node (lf 164933992415274) (lf 963882476215369804) (lf 164933992415274) (lf 164933992415274)) (node (lf 1071978770998050958) (lf 111057050402890) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 801734197529428010) (lf 136905641320629) (lf 136905641320629)) (lf 3277173))) (node (node (node (lf 9740061023700435124228) (lf 1116994973108994106) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968418967) (lf 747678908379611156) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 6936741458422261956616) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606779068) (lf 7748515317645549535288) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7748434236364146507923) (lf 1008919575892967440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 846770194809847850) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 6789203541226405904404) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 909834882774548548) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 9150512901047276126260) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 105015977639996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 801732000385220646) (lf 16175194287) (lf 16175194287)) (node (lf 3227987) (lf 8560280157574954451026) (lf 3227987) (lf 3227987))) (node (node (lf 16107700398) (lf 1135020364117213262) (lf 16107700398) (lf 16107700398)) (node (lf 50033618214931) (lf 115455096930384) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 8560136020396645777450) (lf 16712130791) (lf 16712130791)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 15033720872) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 138553498501204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 115455969452114) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 93465736839210) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13758505099) (lf 113262784577614) (lf 13758505099) (lf 13758505099)) (node (lf 136901614297269) (lf 81370236452884) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766861) (lf 7748479262460251439112) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023647) (lf 990893079266000952) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 1135009369000722472) (lf 14429642899) (lf 14429642899)) (node (lf 17248559293) (lf 1099000916034355242) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 8560136008302017871892) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 990899677409542212) (lf 3408183) (lf 3408183))) (node (node (lf 127005875364007) (lf 9150503894947532996662) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1004418178778546244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 882796792335859750) (lf 7986913395) (lf 7986913395)) (lf 3342685))) (node (node (node (lf 172037) (lf 927848737702264884) (lf 172037) (lf 172037)) (node (lf 93091568025198314593337364) (lf 860268901815189512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 120959097733212) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 8560136024794692288562) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 1135024766928781398) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393267) (lf 1099000914557960212) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101313244) (lf 74774039101448) (lf 15101313244) (lf 15101313244)) (node (lf 17249050817) (lf 8560181066288524214332) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269899) (lf 138546787287080) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 122607492759602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145189) (lf 1098959680724140052) (lf 16175145189) (lf 16175145189)) (node (lf 3547567) (lf 111057922818122) (lf 3547567) (lf 3547567))) (node (node (lf 3959808043) (lf 9150503900445091135552) (lf 3959808043) (lf 3959808043)) (node (lf 120960038027460) (lf 122608834707526) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528306159701) (lf 9002956955159259398182) (lf 66528306159701) (lf 66528306159701)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 1135007172595253302) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675520925844) (lf 945830694914506760) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 189124053770326) (lf 666607517010395144) (lf 189124053770326) (lf 189124053770326)) (node (lf 114852675792889672658419804) (lf 1098976173398622258) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422773267) (lf 1116971880478474256) (lf 3422773267) (lf 3422773267)) (node (lf 4094124085) (lf 1044926379995160614) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 747678907909849108) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 1044938474623008828) (lf 3227913) (lf 3227913))) (node (node (lf 120958896783508) (lf 9297996781644673400884) (lf 120958896783508) (lf 120958896783508)) (node (lf 8486466157489704943750) (lf 122607895412792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 6789167522324991524902) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260747) (lf 127550328864848) (lf 3260747) (lf 3260747))) (node (node (lf 11745452175) (lf 8855401037858544992332) (lf 11745452175) (lf 11745452175)) (node (lf 44535523155985) (lf 111057050468426) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641205941) (lf 7231952432688632627242) (lf 136905641205941) (lf 136905641205941)) (lf 3375481))) (node (node (node (lf 1122439) (lf 927848738507571264) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651826838) (lf 1004396185324437524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 765686708812726280) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 9002893914660080746552) (lf 1056863) (lf 1056863))) (node (node (lf 1243039680132456466) (lf 1008926172962832400) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1135012671898730676) (lf 1004411579963850794) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 893029) (lf 801722103438393364) (lf 893029) (lf 893029)) (node (lf 3195173) (lf 945863679390908484) (lf 3195173) (lf 3195173))) (node (node (lf 1564823) (lf 1080962874132299828) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 1004423675799896124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 7453313359374526644262) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 120953527566424) (lf 3490135) (lf 3490135))) (node (node (lf 16107700368) (lf 1008926177123582030) (lf 16107700368) (lf 16107700368)) (node (lf 102158438020455122562727954) (lf 120952655151184) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 8117450191423830261802) (lf 16577880247) (lf 16577880247)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 138549404860456) (lf 1597573) (lf 1597573)) (node (lf 4094074931) (lf 9298140915524447191126) (lf 4094074931) (lf 4094074931)) (node (lf 64327135158293) (lf 1099000918718709842) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956185273) (lf 1044928579286925354) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1679505) (lf 1135020368882270286) (lf 1679505) (lf 1679505)) (node (lf 12953526453) (lf 1004418175557320724) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 846751503984590856) (lf 15101305037) (lf 15101305037)) (node (lf 1827007) (lf 8560280143281303289912) (lf 1827007) (lf 1827007))) (node (node (lf 10134659209) (lf 927853678659469352) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 1004406082942500914) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 1098986069003436100) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981061849222) (lf 1008926175512969270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 1004423676336767044) (lf 59928820162635) (lf 59928820162635)) (node (lf 7718199347) (lf 891803991053746214) (lf 7718199347) (lf 7718199347)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 123158390014004) (lf 10000343173) (lf 10000343173)) (node (lf 103915996995733) (lf 860280996443275272) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 1098999263142862940) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 882803389405626418) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 1135026965952036954) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 1004403883113906214) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 9002956938666584981512) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 8117477222917199183932) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 131956428636200) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1004406083345154104) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 945837292856688660) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9002956974950468698186) (lf 3260741) (lf 3260741))) (node (node (lf 837765199679471754) (lf 1008923977160769600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197556295) (lf 990900776048754758) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 1098969576328855590) (lf 68727329169461) (lf 68727329169461)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 918836589504331834) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 990866691188293640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 6272640657369000624136) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 7231970454783723536440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10403094675) (lf 810727103401459728) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311925) (lf 122606687453222) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 6789167512429386874900) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 990895279363031100) (lf 3440913) (lf 3440913))) (node (node (lf 778273) (lf 9150449850652492824628) (lf 778273) (lf 778273)) (node (lf 15637979273) (lf 882808887433527356) (lf 15637979273) (lf 15637979273)) (node (lf 110016824881924623630630988) (lf 765703201487142950) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178833) (lf 120953527566416) (lf 3178833) (lf 3178833))) (node (node (lf 16040452239) (lf 1080987069562355788) (lf 16040452239) (lf 16040452239)) (node (lf 1513254010252525584) (lf 1044946171204460618) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1135043461982863540) (lf 8117396148228301717546) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3187075))) (node (node (node (lf 5033517067) (lf 123158390112320) (lf 5033517067) (lf 5033517067)) (node (lf 31339772813353) (lf 828743701672427540) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 6936777487219280986120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 909828285167910968) (lf 909407) (lf 909407))) (node (node (lf 1220755) (lf 819754091852234792) (lf 1220755) (lf 1220755)) (node (lf 516143) (lf 93464864358442) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 6936804515414115024916) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 107759387934788) (lf 3326245) (lf 3326245))) (node (node (lf 999903581216882830) (lf 9150548929844295155764) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 120410416455883) (lf 103361341546556) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946257) (lf 8560118003799113007142) (lf 62129856946257) (lf 62129856946257)) (node (lf 3227993) (lf 134148204101720) (lf 3227993) (lf 3227993))) (node (node (lf 11289920813158069854226) (lf 1080987069696573518) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 133605092909203) (lf 12818677840) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 8560181056392919564330) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 819744752043212816))))) (node (node (node (node (node (lf 90117) (lf 95668450738216) (lf 90117) (lf 90117)) (node (lf 102816485367955) (lf 123159664312404) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 115461539430482) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621024345) (lf 945849385739747370) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1663115) (lf 112163272949836) (lf 1663115) (lf 1663115)) (node (lf 35737953542185) (lf 882810540257738772) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 828737103596027912) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 990893079265935416) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 864791188308672552) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 990885382885965866) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 945863681135755332) (lf 3359023) (lf 3359023))) (node (node (lf 434217) (lf 1135030263480287284) (lf 434217) (lf 434217)) (node (lf 129207314800843) (lf 1004411581708681284) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242064) (lf 846767994779959334) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3490139))) (node (node (node (lf 1204363) (lf 123158389964846) (lf 1204363) (lf 1204363)) (node (lf 3825639445) (lf 1080987070501879898) (lf 3825639445) (lf 3825639445)) (node (lf 48933972254741) (lf 7248535640) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315186360) (lf 828760193340211250) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301739535) (lf 131954482479188) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 1044916484390510612) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 882780301003620360) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 7453367414664683094076) (lf 8658067521) (lf 8658067521))) (node (node (lf 10067542152) (lf 1135019264605519912) (lf 10067542152) (lf 10067542152)) (node (lf 1663171) (lf 1004413779524010034) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 9002893894868871446548) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 1044943972449714246) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174537) (lf 123157785247802) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 122608700719172) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 990883183661285414) (lf 16577880275) (lf 16577880275)) (lf 3506535))) (node (node (node (lf 1105927) (lf 918841538581725238) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 882780300131205128) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 1099005867393450088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 1044932977064804402) (lf 2072701) (lf 2072701))) (node (node (lf 10035389081661512728584) (lf 138553498820732) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9224227824150620029082) (lf 1004411579695415334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13060808272824844976194) (lf 1044909887589253128) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3195139) (lf 1044938474622943292) (lf 3195139) (lf 3195139))) (node (node (lf 12684845205) (lf 1008905284254859310) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821735768159698950) (lf 945860937456959544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1098959680724205588) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 1044946171472969802) (lf 3227975) (lf 3227975))) (node (node (lf 892971) (lf 8043708269816829296716) (lf 892971) (lf 892971)) (node (lf 131405532684431) (lf 122608834936902) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676543674628493180980) (lf 1098969576329019430) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3539313))) (node (node (node (lf 22541129293831) (lf 123157785894970) (lf 22541129293831) (lf 22541129293831)) (node (lf 101717107859607) (lf 1098983321566609416) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 8560036922513145774088) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 9002857885863061717048) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013756563) (lf 9297969740255699828752) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 860288695306485802) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 8117333085738890510356) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 891820483728162884) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 9150503893848021368884) (lf 778255) (lf 778255)) (node (lf 15570878600) (lf 122608163618876) (lf 15570878600) (lf 15570878600)) (node (lf 16175194347) (lf 6936777503711955402790) (lf 16175194347) (lf 16175194347)) (node (lf 3342673) (lf 990907372917162066) (lf 3342673) (lf 3342673))) (node (node (lf 16174669969) (lf 981897974504915022) (lf 16174669969) (lf 16174669969)) (node (lf 50033618231379) (lf 1098989372571549770) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 7453331375972059414570) (lf 8121147447) (lf 8121147447)) (lf 3441021)))) (node (node (node (node (lf 155655) (lf 105564055535656) (lf 155655) (lf 155655)) (node (lf 8929061901273753084066) (lf 1135026961187029076) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610195) (lf 1004423677276291154) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445145505848) (lf 93465736773674) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13624369291) (lf 123158994116684) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289750364200) (lf 1004411578487455764) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1567320846287716428) (lf 7231970428395444469768) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2056415) (lf 945857082723811384) (lf 2056415) (lf 2056415))) (node (node (lf 1499287) (lf 1116992771199516712) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705601568) (lf 105014769844266) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 846758099175309332) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 107759388000324) (lf 3309875) (lf 3309875))) (node (node (lf 56628540153895) (lf 7896071254737473241142) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 122608700489796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 9002857875967457067046) (lf 17248952553) (lf 17248952553)) (lf 3244381))) (node (node (node (lf 1409359877) (lf 819754099167117364) (lf 1409359877) (lf 1409359877)) (node (lf 7852236853) (lf 1135039062526099568) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045589) (lf 134155384815704) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 7231970451485188653106) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 123159664943190) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 122605479493652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 909801898767892488) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 8560172059089269456956) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644171) (lf 119852807913512) (lf 3959644171) (lf 3959644171)) (node (lf 11953868503918561476612) (lf 1044957721042681906) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145191) (lf 81369766690836) (lf 16175145191) (lf 16175145191)) (node (lf 3473729) (lf 111056580640842) (lf 3473729) (lf 3473729))) (node (node (lf 7046897705) (lf 1135030263882940474) (lf 7046897705) (lf 7046897705)) (node (lf 13758980293) (lf 909835982755938374) (lf 13758980293) (lf 13758980293)) (node (lf 16309182643) (lf 945847187119161382) (lf 16309182643) (lf 16309182643)) (lf 3260777))) (node (node (node (lf 4765048839) (lf 123158390030390) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 105012487913480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486510676) (lf 6789068426640514777096) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329366077) (lf 990889780731117618) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 1135039060579942512) (lf 1204243) (lf 1204243)) (node (lf 35738222026805) (lf 91265841168422) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 7231871355800711905300) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8560235109484052758588) (lf 3326211) (lf 3326211))) (node (node (lf 1810581) (lf 1008906384169156660) (lf 1810581) (lf 1810581)) (node (lf 15503909063) (lf 1004423675531460664) (lf 15503909063) (lf 15503909063)) (node (lf 1126030764498567338) (lf 1044916484659019796) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162443) (lf 1044950569250865232) (lf 3162443) (lf 3162443))) (node (node (lf 1433647) (lf 981896874993287244) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 122609103142986) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664576181) (lf 801734199408476202) (lf 139104664576181) (lf 139104664576181)) (lf 3309941))) (node (node (node (lf 1188972292462395396) (lf 1135009371618508858) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7010591510958326464662) (lf 1004393986301149204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 7231889363602151653384) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 882806687940509752) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1220629) (lf 123154966675472) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 882810541734133802) (lf 139101174472885) (lf 139101174472885)) (node (lf 860261) (lf 6936777493816350752788) (lf 860261) (lf 860261)) (node (lf 3326229) (lf 8117477227315245695044) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 963869282075836468) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 103360469073980) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 9002812839971183280166) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 990907373990936658) (lf 3277139) (lf 3277139))) (node (node (lf 16107552912) (lf 8043744299713359953998) (lf 16107552912) (lf 16107552912)) (node (lf 102158438020456222141603906) (lf 122609640030288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 846770195682263082) (lf 16712130775) (lf 16712130775)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 15033983016) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1008926177660452950) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 122609640243282) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283625) (lf 1098971775352111146) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1679499) (lf 963883583041880142) (lf 1679499) (lf 1679499)) (node (lf 12953526455) (lf 122605479264276) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 846751502642413576) (lf 14832853197) (lf 14832853197)) (node (lf 2023615) (lf 1044936275599753272) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 918839882200645672) (lf 12282159239) (lf 12282159239)) (node (lf 17248559289) (lf 860288695843356722) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 846758101054357524) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 9003002007648207601732) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 1116992771199762486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 107758515585092) (lf 1679437) (lf 1679437)) (node (lf 8255348851) (lf 8560172046994641551398) (lf 8255348851) (lf 8255348851)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 107214463991860) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447603) (lf 666607518017028104) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 120953527591004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599003) (lf 846774593728774194) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 123159933378650) (lf 11745222791) (lf 11745222791)) (node (lf 103916399583387) (lf 860280998456541222) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668572) (lf 1098953083654373384) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018097) (lf 891816087560699964) (lf 17249018097) (lf 17249018097))) (node (node (lf 1532059) (lf 981902372551442472) (lf 1532059) (lf 1532059)) (node (lf 15369609413) (lf 1098983324385181746) (lf 15369609413) (lf 15369609413)) (node (lf 16712016101) (lf 945837291514511380) (lf 16712016101) (lf 16712016101)) (node (lf 3178821) (lf 1098989367538090058) (lf 3178821) (lf 3178821))) (node (node (lf 102816082649227) (lf 1008919579114192960) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 1004418178912763974) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 990883183661350950) (lf 68727597867093) (lf 68727597867093)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 1135014320695902262) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 1004418174752014344) (lf 1499191) (lf 1499191)) (node (lf 189124053770324) (lf 7748299118475156291592) (lf 189124053770324) (lf 189124053770324)) (node (lf 114852675792889672658419772) (lf 9003001997752602951730) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 6715425569931664982032) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860085) (lf 1044957720237375526) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 747678909252026388) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 103361341489212) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 7527136372163099492404) (lf 270363) (lf 270363)) (node (lf 15637995717) (lf 1098983324787834936) (lf 15637995717) (lf 15637995717)) (node (lf 8389533805) (lf 6936741474914936373286) (lf 8389533805) (lf 8389533805)) (node (lf 3342667) (lf 7248478288) (lf 3342667) (lf 3342667))) (node (node (lf 16040452267) (lf 9150548943038434689100) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434513) (lf 122609103208522) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664461493) (lf 7453313361573549899818) (lf 139104664461493) (lf 139104664461493)) (lf 3424633))) (node (node (node (lf 1122437) (lf 107215269298240) (lf 1122437) (lf 1122437)) (node (lf 9076653868811560468630) (lf 801722103908155412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 8117333079141820743688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 891813886658396216) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645083369476) (lf 1080987065535823888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532543) (lf 909820589593149482) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 8560090972305744085012) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 107758045757508) (lf 3227941) (lf 3227941))) (node (node (lf 1826967) (lf 1116991671688134708) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1044938474623066172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 828753596270444582) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 1098999263142838360) (lf 3539287) (lf 3539287))) (node (node (lf 1466419) (lf 8855419053356566134862) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 122610311200848) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 8560172049193664806954) (lf 16577781975) (lf 16577781975)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 810743601377476654) (lf 1138823) (lf 1138823)) (node (lf 3557187605) (lf 1080987070233444438) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076869) (lf 120952655151192) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284712) (lf 9003056036550084984874) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1679493) (lf 117660831105108) (lf 1679493) (lf 1679493)) (node (lf 136902151184565) (lf 81370236518420) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 9002857859474782650376) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 990893080339775544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416376981) (lf 963882476215304232) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 882810542271004722) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 882786896731209748) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 909835981749305414) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707295297670) (lf 1117015865104990262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 1044942872669577284) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 891803992932794406) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 13221568645) (lf 1080962877555081268) (lf 13221568645) (lf 13221568645)) (node (lf 134702859460787) (lf 860288693024784392) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164759) (lf 1099000919389798492) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250203) (lf 882803390747803698) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 131956429054064) (lf 1187857) (lf 1187857)) (node (lf 138001260109979) (lf 846767995786592294) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 990866690986934280) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 8560199080687033729084) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627467) (lf 136354475212840) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 882810542673657912) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 9002956945263654748180) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1098989367538155594) (lf 3293509) (lf 3293509))) (node (node (lf 1053944579064422562) (lf 1008926176184057920) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929465358) (lf 1004423676470984774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 8560280133385698639910) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408241))) (node (node (node (lf 13355901063) (lf 918841538850160698) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 1004423672310235144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 6789149491433807593480) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245757) (lf 846777890384609336) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013707411) (lf 7896017190651223769104) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1098969576328912934) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 6936741465019331723284) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 9003002003250161090620) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 9298023803242437673012) (lf 221207) (lf 221207)) (node (lf 15570878660) (lf 1004410481660166204) (lf 15570878660) (lf 15570878660)) (node (lf 1957999) (lf 765703202024013862) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 1098999263142838352) (lf 3211601) (lf 3211601))) (node (node (lf 131403384971407) (lf 1117015866581385292) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716465226540220432) (lf 1044957722653294666) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1117027414004498612) (lf 8560118005998136262698) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3219847))) (node (node (node (lf 9814001136677396004875) (lf 1080971125838446656) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 66524279136309) (lf 1004403881905946644) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 801715506368626696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 909828285704781880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147925139) (lf 864790088797028392) (lf 12147925139) (lf 12147925139)) (node (lf 1581247) (lf 945849386612178986) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 7231952420594004721684) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 1098986069003206724) (lf 3162407) (lf 3162407))) (node (node (lf 4362346513) (lf 1008926175378751540) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 122608163848252) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722695761) (lf 828753598149492774) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277145) (lf 1044956067077619804) (lf 3277145) (lf 3277145))) (node (node (lf 11289920815357093109778) (lf 1117015866715603022) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 133605361344659) (lf 7248535632) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 891806191956049962) (lf 2039929) (lf 2039929)) (lf 107212048072720))))) (node (node (node (node (node (lf 155653) (lf 98966985670696) (lf 155653) (lf 155653)) (node (lf 133603213615283) (lf 1080981565829988436) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 115455096979538) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 93464394596394) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476787339) (lf 963882483530252364) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023605) (lf 882786897200971796) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556749) (lf 828737104132898824) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 1044936275599687736) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 918834384642424872) (lf 5838921751) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 1004423674591936554) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 7231970434992514236436) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 9002956971651933814852) (lf 3408175) (lf 3408175))) (node (node (lf 1315106070263562244) (lf 9150666023434607001652) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 120410416439435) (lf 909834883244310596) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209296) (lf 846767995316830246) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539291))) (node (node (node (lf 1335435) (lf 1080959579020197934) (lf 1335435) (lf 1335435)) (node (lf 7852204085) (lf 1117015867520909402) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610133) (lf 14966161496) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410180968632) (lf 828760193877082162) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5301985295) (lf 136352529055828) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 1044957719029415956) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 9002893888271801679880) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 882808886426894396) (lf 8658034801) (lf 8658034801))) (node (node (lf 12349259924) (lf 963883575726948392) (lf 12349259924) (lf 12349259924)) (node (lf 1728707) (lf 122607492530226) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 9002902902068126203924) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375425) (lf 9003056051943247773766) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999399) (lf 8043744288718243676218) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625501773) (lf 1098986074036666436) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577880243) (lf 1044926379995037734) (lf 16577880243) (lf 16577880243)) (lf 3539303))) (node (node (node (lf 1543577607) (lf 927841589735833654) (lf 1543577607) (lf 1543577607)) (node (lf 134702859460757) (lf 1004410478170505224) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 134148204101727) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558109) (lf 1098976173398556722) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1225023081257508872) (lf 138553499082876) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 9224227824150619963546) (lf 1004413778718703654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1098953083654602760) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 103361341423676) (lf 3219847) (lf 3219847))) (node (node (lf 1548443) (lf 1008923975952810030) (lf 1548443) (lf 1548443)) (node (lf 14430101703) (lf 105015709204536) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 8560280123490093989908) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 9003056054142271029322) (lf 3260743) (lf 3260743))) (node (node (lf 7315365931) (lf 1008919579919499340) (lf 7315365931) (lf 7315365931)) (node (lf 1071978770998051014) (lf 1098987168514957382) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187076642734132) (lf 6936777505910978658346) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3178869))) (node (node (node (lf 9740061023700435124228) (lf 123158390063162) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135802102669479) (lf 1098953083654496264) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 747672312182259720) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975676) (lf 7453367412465659838520) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161240211) (lf 1008911879311458320) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 1004403883382341674) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 765693307761541140) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 891820484265033796) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614215221262) (lf 1008919578308886580) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570862216) (lf 945859282216828988) (lf 15570862216) (lf 15570862216)) (node (lf 16175194343) (lf 801731998506172454) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 115455969394770) (lf 3162451) (lf 3162451))) (node (node (lf 16174817425) (lf 123159127425102) (lf 16174817425) (lf 16174817425)) (node (lf 63227757764691) (lf 1098989367538212938) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 846770193803214890) (lf 7986667575) (lf 7986667575)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 112161125400616) (lf 155659) (lf 155659)) (node (lf 8929043885775664726162) (lf 131956428636244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 1044950569250971730) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554793) (lf 1098971775352045610) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624500363) (lf 1117004870861127756) (lf 13624500363) (lf 13624500363)) (node (lf 106115288719541) (lf 909808494965243924) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977997) (lf 7453331357280361742344) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 8117513249515194957880) (lf 2056383) (lf 2056383))) (node (node (lf 1761431) (lf 918836583665713192) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705568800) (lf 93465736896554) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 7748479269057321205780) (lf 15638257863) (lf 15638257863)) (node (lf 3375413) (lf 1098986069003272260) (lf 3375413) (lf 3375413))) (node (node (lf 10847144907794660253702) (lf 1008911881861595190) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8634004080183119200394) (lf 945863686705791044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753663541480) (lf 882796791798988838) (lf 140753663541480) (lf 140753663541480)) (lf 3277149))) (node (node (node (lf 73733) (lf 837768497676632116) (lf 73733) (lf 73733)) (node (lf 64325524299797) (lf 107764958093380) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 1044956066809110620) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 846774591849726002) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 123159665205334) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 1098983322371915796) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 990866690986868744) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 882808888305942588) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 15033073704) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 105015306715186) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016103) (lf 1044916484390387732) (lf 16712016103) (lf 16712016103)) (node (lf 3506497) (lf 990902974870585418) (lf 3506497) (lf 3506497))) (node (node (lf 7046766601) (lf 918839882737614912) (lf 7046766601) (lf 7046766601)) (node (lf 14832738507) (lf 1004413780866187334) (lf 14832738507) (lf 14832738507)) (node (lf 2007157) (lf 8117513239619590307878) (lf 2007157) (lf 2007157)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 1080963977066709046) (lf 9597689991) (lf 9597689991)) (node (lf 1098979476296319124) (lf 74773166686216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 189121973370964) (lf 6936642379230459625480) (lf 189121973370964) (lf 189121973370964)) (node (lf 68727329235005) (lf 1044932977064869938) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 1135043458626453624) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 122606687289382) (lf 4362575931) (lf 4362575931)) (node (lf 1876131) (lf 747678907372978196) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9002956967253887303740) (lf 3178761) (lf 3178761))) (node (node (lf 14832607381) (lf 7084387492795500675124) (lf 14832607381) (lf 14832607381)) (node (lf 14430036103) (lf 105015709368376) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 9003056024455457079316) (lf 7584194667) (lf 7584194667)) (node (lf 3195211) (lf 1098993765584617552) (lf 3195211) (lf 3195211))) (node (node (lf 11142328850567594852366) (lf 123158993207372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 945866978798223434) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 9002812842170206535722) (lf 139104933028069) (lf 139104933028069)) (lf 3342709))) (node (node (node (lf 1188972292932182022) (lf 1135014320964337722) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 9076653869361651925158) (lf 860280997248581652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 7305676339897124077576) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 8560172056890246201400) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 46732801122323) (lf 1008923973939544080) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980123837) (lf 882798991828877354) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 7231925398996240449556) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 8560199085085080240196) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 981883680853753908) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 122608163684412) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943791) (lf 6936804525309719674918) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 9003002015344788996178) (lf 3408215) (lf 3408215))) (node (node (lf 131954281660560) (lf 1008923978100293710) (lf 131954281660560) (lf 131954281660560)) (node (lf 102157552558725185994768402) (lf 6376063056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 9002857878166480322602) (lf 16712130743) (lf 16712130743)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 131952334995496) (lf 1204357) (lf 1204357)) (node (lf 3825639475) (lf 8855419057754612645974) (lf 3825639475) (lf 3825639475)) (node (lf 64327135158341) (lf 1098993770618060882) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 8560280135584721895466) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187973) (lf 123159128072270) (lf 1187973) (lf 1187973)) (node (lf 136902151184567) (lf 945860935041040404) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 8117414143935113560072) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 101162318233656) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 123158187737128) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231151800) (lf 1004403883919212594) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 9002857866071852417044) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 1044942872938086468) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981531652258) (lf 8043744286519220420662) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 122608700555332) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679251) (lf 882796793678037030) (lf 7852679251) (lf 7852679251)) (lf 3514795))) (node (node (node (lf 565253) (lf 981891933230809140) (lf 565253) (lf 565253)) (node (lf 101716973740181) (lf 1004384089891045384) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 122610311331932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 9002857882564526833714) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 123159933640794) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 1004396186532397094) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668572) (lf 945830694444744712) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018081) (lf 9002902924058358759484) (lf 17249018081) (lf 17249018081))) (node (node (lf 1794203) (lf 123159664312360) (lf 1794203) (lf 1794203)) (node (lf 13758931077) (lf 1099000916571226162) (lf 13758931077) (lf 13758931077)) (node (lf 16712081641) (lf 8117513229723985657876) (lf 16712081641) (lf 16712081641)) (node (lf 3195205) (lf 945866978328461386) (lf 3195205) (lf 3195205))) (node (node (lf 129205167055019) (lf 123158187900992) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 108858027212870) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 1044926379995103270) (lf 68727597867061) (lf 68727597867061)) (lf 3244397))) (node (node (node (lf 11208351879) (lf 864793393975787578) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 74773166751752) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 666607517547266056) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 9003056040948131495986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82814444134824463330082835) (lf 7527082309176361648144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389107771) (lf 105014501408806) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 9002758786880050085908) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1098981670956761148) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 864790090139303988) (lf 270359) (lf 270359)) (node (lf 13356277897) (lf 1099000916973879352) (lf 13356277897) (lf 13356277897)) (node (lf 7584194637) (lf 7231889380094826070054) (lf 7584194637) (lf 7584194637)) (node (lf 3408207) (lf 134148203937872) (lf 3408207) (lf 3408207))) (node (node (lf 11745419407) (lf 1008926176989364300) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418129) (lf 990902975072010314) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135043461982863588) (lf 828755795293700138) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3449251))) (node (node (node (lf 1187977) (lf 981891934036115520) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 1004400583371014164) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 8560054936911655288840) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 891813887195267128) (lf 1007711) (lf 1007711))) (node (node (lf 10182981059645083369476) (lf 1117015862554853392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516155) (lf 1004413778987139114) (lf 516155) (lf 516155)) (node (lf 958565) (lf 801722104780570644) (lf 958565) (lf 958565)) (node (lf 3260709) (lf 990899676335702084) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 1135006070466052148) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 1044957721713770556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 828753596807315494) (lf 1974385) (lf 1974385)) (node (lf 3178841) (lf 127550597431384) (lf 3178841) (lf 3178841))) (node (node (lf 32439284441139) (lf 9150566958536455831630) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 127550328922192) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 882798992701292586) (lf 16577781943) (lf 16577781943)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 1204359) (lf 1204359)) (node (lf 7852171315) (lf 1117015867252473942) (lf 7852171315) (lf 7852171315)) (node (lf 64327672078421) (lf 122610311200856) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302812360888) (lf 1098971775352274986) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 112159850840196) (lf 119859854393428) (lf 112159850840196) (lf 112159850840196)) (node (lf 16711622837) (lf 122605479329812) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 882780299124572168) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 1044936275868319800) (lf 2105473) (lf 2105473))) (node (node (lf 12416376969) (lf 123158993141800) (lf 12416376969) (lf 12416376969)) (node (lf 680003) (lf 882803389875388466) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 8117450179329202356244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 9002956972751445442630) (lf 3440955) (lf 3440955))) (node (node (lf 3825541159) (lf 1008911882130030650) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710789) (lf 1044957722250641476) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 909818389563260966) (lf 16846332147) (lf 16846332147)) (lf 3260771))) (node (node (node (lf 1220741) (lf 1080971125033140276) (lf 1220741) (lf 1220741)) (node (lf 134702322573461) (lf 846751500964691976) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 127550597431391) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 131956429316208) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001260044443) (lf 1004406082137194534) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1044909887320686600) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 909830486070214716) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111115) (lf 138553498501160) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 882806688410271800) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 990873288056700948) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 8560280153176907939914) (lf 3342661) (lf 3342661))) (node (node (lf 1053937981793255562) (lf 1117015865776078912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 1044943972181205062) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389300) (lf 990883184735125542) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 927843788759089210) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 1044957718224109576) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 6936723444023752441864) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719069) (lf 846777890921480248) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 1008905282241593360) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 1099000915765919782) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 7231889370199221420052) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 1044938474891575356) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 7600977391653600460852) (lf 221199) (lf 221199)) (node (lf 13289160840) (lf 1004411581171810364) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 8560054953404329705510) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 127550597431376) (lf 3244369) (lf 3244369))) (node (node (lf 8781505959233624260750) (lf 1135030265090900044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884099088) (lf 111063493083210) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135041812513980596) (lf 828755797172748330) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3375485))) (node (node (node (lf 1171595) (lf 1135012670153392192) (lf 1171595) (lf 1171595)) (node (lf 35737953558569) (lf 860290892853379092) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 9002812823478508863496) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8560199078488010473528) (lf 2105595) (lf 2105595))) (node (node (lf 1220741) (lf 918833285130780712) (lf 1220741) (lf 1220741)) (node (lf 1564859) (lf 1004418177033715754) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 828743700665794580) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 945863679793578052) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 9150566944242804670516) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 1098981670956818492) (lf 113813212455051) (lf 113813212455051)) (node (lf 70926084186193) (lf 9002839861568947552294) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342681) (lf 1098999263142969436) (lf 3342681) (lf 3342681))) (node (node (lf 102816619602099) (lf 1135030265225117774) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 14966161488) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 909820588586516522) (lf 66528306077785) (lf 66528306077785)) (lf 123156242235408))))) (node (node (node (node (node (lf 548869) (lf 100066497314856) (lf 548869) (lf 548869)) (node (lf 102816619585683) (lf 123159932780628) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076883) (lf 122609640079442) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943288) (lf 990885382684540970) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624270987) (lf 981896882039767116) (lf 13624270987) (lf 13624270987)) (node (lf 66524279119913) (lf 1004410478975811604) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492372788973043788) (lf 8560117987306438590472) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056439) (lf 101162318168120) (lf 2056439) (lf 2056439))) (node (node (lf 1237139) (lf 100061195714600) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705601592) (lf 1044940128319766570) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108203214782563847118569510) (lf 7305757411287486660628) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162419) (lf 990899676335767620) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 9298276004821570879540) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 1004413780731969604) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132188991568) (lf 8560136018197622521894) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3178845))) (node (node (node (lf 1597579) (lf 1116988376039227438) (lf 1597579) (lf 1597579)) (node (lf 64325255864341) (lf 1135030266030424154) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045637) (lf 134153237332056) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 828760195219259442) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 138551552344148) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550665770) (lf 105013293449236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 891787500258377736) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 882808886963765308) (lf 8658034753) (lf 8658034753))) (node (node (lf 12349259912) (lf 123159127375912) (lf 12349259912) (lf 12349259912)) (node (lf 1613893) (lf 1004423675128807474) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 909808493958610964) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408193) (lf 1098987168515063878) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 1008923976758116410) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 1098986069003329604) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 91266713518118) (lf 16846315731) (lf 16846315731)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 107214598209590) (lf 2617319431) (lf 2617319431)) (node (lf 846777897163571348) (lf 1004411577682149384) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798001593970114710) (lf 134155384815724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492573) (lf 945853784188928050) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1187983) (lf 1117024662070427760) (lf 1187983) (lf 1187983)) (node (lf 9224227823600260169882) (lf 122606687223846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 6567788569145960087572) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 1098981670956695612) (lf 3285391) (lf 3285391))) (node (node (lf 1810587) (lf 1008926174976098350) (lf 1810587) (lf 1810587)) (node (lf 15503843527) (lf 122607895248952) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 990873289130475540) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 1098989367538319434) (lf 3293511) (lf 3293511))) (node (node (lf 892989) (lf 8855365009061525962828) (lf 892989) (lf 892989)) (node (lf 999912930287337614) (lf 1099000917913403462) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 7231925411090868355114) (lf 139104933028083) (lf 139104933028083)) (lf 3195253))) (node (node (node (lf 1188959098322862084) (lf 1080966176089964602) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617327796375) (lf 1099000913752653832) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 6789167505832317108232) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 882806687403638840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161436819) (lf 1008918476381323280) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 860290894329774122) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 9002776801278559600660) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 909834882237677636) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 8855364995867386429492) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1004418178241675324) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 801731999043043366) (lf 16175194319) (lf 16175194319)) (node (lf 3195219) (lf 1098993765584666706) (lf 3195219) (lf 3195219))) (node (node (lf 12886327440) (lf 1117005965339295822) (lf 12886327440) (lf 12886327440)) (node (lf 63228026216531) (lf 1099000918181838922) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 846770194340085802) (lf 16712130803) (lf 16712130803)) (lf 3539325)))) (node (node (node (node (lf 9518817189505810874372) (lf 13086916648) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 8929061900174174208146) (lf 136354475212884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 1044957723190165586) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 945849386142416938) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187979) (lf 1135019269370642508) (lf 1187979) (lf 1187979)) (node (lf 12416639157) (lf 1004413777510744084) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 846751502105542664) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 945857084065988664) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 123157785034792) (lf 12282159251) (lf 12282159251)) (node (lf 12953559225) (lf 1098983323848310826) (lf 12953559225) (lf 12953559225)) (node (lf 15638257831) (lf 846758099712180244) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 8560280149878373056580) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912192706764806) (lf 9150449851752004452406) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058123378647646346) (lf 945863680263340100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 7748515307749944885286) (lf 1990771) (lf 1990771)) (lf 3293533))) (node (node (node (lf 4630585349) (lf 918841538447507508) (lf 4630585349) (lf 4630585349)) (node (lf 7852171285) (lf 12818677855) (lf 7852171285) (lf 7852171285)) (node (lf 1761367) (lf 1044957723861254236) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 846774592386596914) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 1080981571400237142) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 1098959680724262932) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1044909887320621064) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 9002893916859104002108) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269907) (lf 136347495596072) (lf 1269907) (lf 1269907)) (node (lf 11953940565910645915652) (lf 97863783407666) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803301) (lf 81371108868116) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 1044946171204337738) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 1008918479602548800) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 108858027147334) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867123) (lf 945847188461338662) (lf 68727597867123) (lf 68727597867123)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 1116992774085738550) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319574676) (lf 945860934235734024) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248486510676) (lf 7231790284410349322248) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68726792364093) (lf 97863783350322) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 123154966315024) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 1004423674323501094) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 7748380189865518874644) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 990895278289256508) (lf 3211529) (lf 3211529))) (node (node (lf 1810621) (lf 1008908583192444980) (lf 1810621) (lf 1810621)) (node (lf 127008023109831) (lf 101162318291000) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501035) (lf 1098959680724369428) (lf 8389501035) (lf 8389501035)) (node (lf 3244363) (lf 120952453791824) (lf 3244363) (lf 3244363))) (node (node (lf 11745452199) (lf 1008923977966075980) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 1004418179181199434) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028021) (lf 6936804527508742930474) (lf 139104933028021) (lf 139104933028021)) (lf 3252619))) (node (node (node (lf 9731907719) (lf 918841539252813888) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651925142) (lf 765693306889125908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 7453250292487068925960) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 882806689282687032) (lf 1056879) (lf 1056879))) (node (node (lf 1243022085866012676) (lf 9150548910053085855760) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980091061) (lf 1004410480452206634) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 801722102901522452) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 909834884116725828) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 123157382594612) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 990895278490615868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911055) (lf 7231952430489609371686) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1098993765584830546) (lf 3424599) (lf 3424599))) (node (node (lf 131954281660560) (lf 8855401038958056620110) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438002440724053245970) (lf 14965997648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 882798990822244394) (lf 16577880279) (lf 16577880279)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 136350381572136) (lf 1335429) (lf 1335429)) (node (lf 31339638579221) (lf 9150566962934502342742) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1098993765584724050) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641238713) (lf 990885383758381098) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758505093) (lf 123159128334414) (lf 13758505093) (lf 13758505093)) (node (lf 16711622839) (lf 945837291984273428) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218701) (lf 8560136001704948105224) (lf 139103322218701) (lf 139103322218701)) (node (lf 1958079) (lf 1098979471933505592) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 1116998268757737512) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 846774592856358962) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 882786896194338836) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 9003056050843736145988) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583015338118) (lf 1008923976489680950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140427) (lf 990899676537126980) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852679219) (lf 9002893904764476096550) (lf 7852679219) (lf 7852679219)) (lf 3162467))) (node (node (node (lf 1122437) (lf 123157383241780) (lf 1122437) (lf 1122437)) (node (lf 134702591025331) (lf 1004393985495842824) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 1098999268176199772) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 882803388868755506) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 1117012567442522202) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 1004400584578973734) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181712606) (lf 8117513223126915891208) (lf 17181712606) (lf 17181712606)) (node (lf 17249018049) (lf 909830484191166524) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627475) (lf 123159932780584) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 860290895269298232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 8560235087493820203028) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227973) (lf 8117513259410799607882) (lf 3227973) (lf 3227973))) (node (node (lf 129204361715851) (lf 8043744292016778559552) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028331806795) (lf 122608834773062) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528305913909) (lf 91266713583654) (lf 66528305913909) (lf 66528305913909)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 878307492936286266) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 122604674023432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 9002677715489687502856) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 1098976173398786098) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 7600869285471334072336) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 91266713640998) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 6567806583544469602324) (lf 1990891) (lf 1990891)) (node (lf 3440907) (lf 8560280145480326545468) (lf 3440907) (lf 3440907))) (node (node (lf 270351) (lf 1008911881727377460) (lf 270351) (lf 270351)) (node (lf 15637995657) (lf 882810542942093372) (lf 15637995657) (lf 15637995657)) (node (lf 8389501005) (lf 7305676356389798494246) (lf 8389501005) (lf 8389501005)) (node (lf 3490127) (lf 1044956066809086032) (lf 3490127) (lf 3490127))) (node (node (lf 16040452263) (lf 9298140910026889052236) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884099148) (lf 1004423676739420234) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 9298276040563618513076) (lf 828755795830571050) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3539321))) (node (node (node (lf 1138699) (lf 123158188548160) (lf 1138699) (lf 1138699)) (node (lf 35737953558581) (lf 860288693830090772) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 765686710691774472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 891813888537444408) (lf 974943) (lf 974943))) (node (node (lf 1243039680132456452) (lf 1135030261064368144) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 516151) (lf 105014769614890) (lf 516151) (lf 516151)) (node (lf 827461) (lf 9002812830075578630164) (lf 827461) (lf 827461)) (node (lf 3309861) (lf 1044942872669454404) (lf 3309861) (lf 3309861))) (node (node (lf 1826959) (lf 1008923976355463220) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 105015977803836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 8117396146029278461990) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211609) (lf 1099005860212703320) (lf 3211609) (lf 3211609))) (node (node (lf 11289920815357227335731) (lf 9298140911126400680014) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 120410953375891) (lf 127558314950736) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 9002893906963499352106) (lf 16577650871) (lf 16577650871)) (lf 15033720899)))) (node (node (node (node (lf 1335431) (lf 107214061338670) (lf 1335431) (lf 1335431)) (node (lf 64324987412501) (lf 1135030265761988694) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076821) (lf 127550328922200) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284664) (lf 6936804531906789441586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 15033720916) (lf 1171471) (lf 1171471)) (node (lf 16711688377) (lf 990873288258060308) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520908) (lf 7748515291257270468616) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067577) (lf 9003056044246666379320) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416360585) (lf 1080976068271767592) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 1004410480989077554) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 8560172037099036901396) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 990900776921169990) (lf 3506491) (lf 3506491))) (node (node (lf 2751782921) (lf 9298023806540972556346) (lf 2751782921) (lf 2751782921)) (node (lf 59929625469003) (lf 107764958199876) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 909818391442309158) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 1613957) (lf 1135014320561684532) (lf 1613957) (lf 1613957)) (node (lf 103916265447573) (lf 1004406080123928584) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 127558314983528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 9002902918560800620594) (lf 16846119099) (lf 16846119099))) (node (node (lf 1225023080250851336) (lf 136354475565176) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7010609527555859234970) (lf 882796792805621798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1098953083654438920) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 103359999246396) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1135039055815114792) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 1004410481391730744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 1044916484390453268) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 990902975944425546) (lf 3162439) (lf 3162439))) (node (node (lf 1053944578863022218) (lf 1135030264285593664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 1044957722384859206) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582258228) (lf 1044926380263669798) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 102265520816186) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 105012488142856) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 747672310303211528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 8560136028093227171896) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 8855247882485865283600) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187765) (lf 860285396771553322) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990819) (lf 765693305882492948) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 9003056046445689634876) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 918833285667848244) (lf 778267) (lf 778267)) (node (lf 127556637982856) (lf 909830485197799484) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584210991) (lf 765703203366191142) (lf 7584210991) (lf 7584210991)) (node (lf 3260753) (lf 1099005860212703312) (lf 3260753) (lf 3260753))) (node (node (lf 12953444497) (lf 9150666036628746534988) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052884082704) (lf 111057922941002) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1135043461982748852) (lf 7231970447087142141994) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3391869))) (node (node (node (lf 1269899) (lf 1135014321366990912) (lf 1269899) (lf 1269899)) (node (lf 66524816023607) (lf 846758100181942292) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 6936804508817045258248) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105591) (lf 909828287046959160) (lf 2105591) (lf 2105591))) (node (node (lf 1482901) (lf 123157382332456) (lf 1482901) (lf 1482901)) (node (lf 1564855) (lf 105014769680426) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 828743701202665492) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8117513256112264724548) (lf 3457325) (lf 3457325))) (node (node (lf 1400995) (lf 1080987067951743028) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 1099000917242314812) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 7231970444888118886438) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359067) (lf 1099005860212736104) (lf 3359067) (lf 3359067))) (node (node (lf 100617462112403) (lf 9150666037728258162766) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 134148203995216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 8560199070791429079082) (lf 66528306077753) (lf 66528306077753)) (lf 123158389719056))))))
set_option maxRecDepth 524288 in
private def p28021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1002828c06b209f1eb4369c7930da541360858270a09705f42878194a0930bec1758314858b0bf4162504785fa18d416250458a9202340df50438ae215b4270444f8862113a195c317065512de35c84b6a08326144be9021130d40fe274832ea07b1a1c33e8622a0770434221503982ce048a81bc4ef06611cee3c9873aa06b059c09350338f261ba2818c58b0b121a6a817c1810212037c0cc84d1041940b633085d8a0571cf4375c7230dd5240e28c8902a0530bec35e8314a04f1af425a50258d6219a2811c55f05f202840e650218d4218a42a884830cae160c80fc7df0fc21eea80ec6a30611406e18b83a309de0cb280cc597084a033480bc0f303f21c1c37150159fde1aac34d5013864212bc2568350a0231af47da500f8c22186434d500d884a03ca383c7d90e0d402e2a9855513b940260d4819f1add401e27a84f11e3140168028ef909e63d82802c4ed09de3bea801c0e70809096617b8258a00300bc19680671fff1b0439a4ffd805e0cb27fdc32100ae02dc1a8419782fa01740eb81969ff309744814ff781060e2a7fac13502620e2a381c7eb0e053fc608681269fdf18c431784e09fd705f40cb4fe381060e32481c17d12050e262a2838d0712009431b84e099533274658839d19513f8627c86170a6d3f7e31984950cd10f2625780b707913f76041838e9fb3048c0418fd3807a035c0144fd182160a4c0934fcf8c5a04b41544fbf85fa18f4745c5630d352d1e25582fd0c7e1a6a5a2c5ab01ce083237dc59b09c217a42ed46cf89d60612364c50500960d02363c6f10d831f6c36740d99d2a1b040e38e5d0d8e133426584c7168a2d1c0e18fcf01b23fac6eb8d75037a0acc0cf81d1190a00dc7d446c18d823a4c27d8e6b1d2a3efc3608e930dee1b2439d84fb1cd60c5c01a84e306591b1e3608e9309f639ac01a84f91d2e3a5427184cd098e06140e18fcf1fb91b0674a86c7190a3a2c6ba80470a0606b401684cd098e070c7e78dd71fc206f437781cb0d821bec0c64e91809201aa745ce9501b3133426381c31f9e03646eb46258c6a1a6a310c6250cfe188267fc6ad0cc51dae05d809c8dcf1cfc39946c79d2a3f3c7ec8e9709c6133426584c71fc63fbc3738e6b00763a540148ff119fe00c47458fd11aea140c7f086ef0dea1b0436387970f923fcc748876b063614ec2614fd19fb23a5c7f184cd09961b9c735803b00523a2c74a8fd11fa63f7a3b5ce7b07521daa745c5950b2e3a2c0738e249fa33fc467f80311fb23a5c7f18fef09c6061437a86c70f921b9c7358e951fa23fcc1d78e909fe7192421585c29fa33fc467f80311fb23a5c7f18fef09c6061437786c10f2e1bd436386e71cd63a547e88dd70a7a3fd473d831b098614047f94ff589c6132c263876b8ed60e3a7e8cfe3099a13147e84ff386aa39d27f8cff11d293fae26684c703863faa7f8c1c7029239727f7c4cd099608bc10e8cff1c4a00e406d80288dcf1b9c1c98fed806e032404e46e7806e00d47f18fd91d2e138c26684cb00523fb439c873b0d8e1b2437386f71fe2375c7e98185045e3fba7f8c0350196070472e814919fe08bc21680f49fdf087467f80db1c493fb618b8fcb066233fc20a80dd1d153fae0df8dd69fc73fac7f18e5c9fd7071c74a4fe9828205e27f3c7370f6b1f3c3da4fe58aea07aa7f1c04f009a2d145a3814502f13f867ec8e9709c613342638e95034206140e18fdd838e08747ee8dd69fbf070c6eb4fdb8c96170a7ecce951fb23f6c27e8e6b006a3a5427184cd098e070c0e38dd71cba06f40df81cf055a35d471281a1030a086c0a48cfe9fbb06fc72e82ad1c493f4e26684c503423f4a7edcfcf1d293f6637b86c90e7613f47358035062e138c1968fbf87463a023b5c76b0856106474884631d151dae3b587c91f7e170c3248e909faf1b1c3e485c29fab17dc08b826e9fa735d47e8c1cf032d3f3e0e180811bad3f3608c81789f9713cc019842d06613f2626e84c91f8f0ebc19b4fc588323f0e06780f49f8317dc08b84429f7f11542318e8b063a165406783f09f7b03d47ddc6f51f731edc3734fb78c1a184c34d4fb5895212da7d9c50f04c601640cc4fb1823605e27d0c08101b3073c0de40d781b2035c0bc4f9b9f421bea1e4c573079119b62578573079919ae335867d0cd93e460c0823d1f21001e00380031f353ebe2cb81f89f5b042c14781209f5712bc1e44fa9922e05e27d3c6fd0e8f1e4c3a34fa5839e07aa3a5c7d90e953e8e18f83368e7f1b0439f4fa18fb21e9a7cbc31f1f2d3e7e3a0874c9f3b04340bc47a98d8e1daa362c6c50f5116ee29184bf0b751c2636387088e831b143a04f9b8a760dca7ccc74f0f9e1da27cbc4fd066d3e563ec86fa8db71efc36d4f9382220454014498f8226043c01449178212041c014490b8c6604d423b490380ba0662185c2f30615177e11a80db041917662ef84c90bb109de481828504ee0a0c48549039206263c13c8916920709ec14389029cd33e4c203841b1cd13e4e735840f1d153e4606d85a104193e3608581269f173e347c88f8a9f133e2411082151c593e4611282151c693e361108f8c9f1f1a1433e813305853e2e7c58f8d845608647144f8b9c3e08747314f899c46086472d4f8780aa01640bc4f81807e3e027c2c409083634d27c1c31708460caa7c0c3ab066d) (ReplayFast.packedGroup 6 0x117622e89808ce706b4658445d92c641b434e898505921abc35e898712b2154422e88e102f60f5418587270e561edc3de85830ce6407432b445da0da1a7434089630d5e0b2485884b1130a261c2a8848f208215744b480ad1f560f2c1b3834508ba25e2858c98520da1a7434089630d5e261c2a882c9079e25a40568fab07960d9c1a289790962117623e848f12fa25cc31483e30cae117439187e4a15f0de423c50ad86f20f22853c33906b9421624c84b4a0f30de4337c13f0c7e11e22c3c345078d16062c3866f0b0141b67da8980a0cb166c2ed504d8dba1cb281fc49b096940de0758122a05f04a408582a0a04f1ef42c2501d890a25ca806c50f20c11b7e06186df0b0940063d487389ffb18a422f4ff382de049a3e1c04d009e05e2380c7010fcd1b7e36f87c29fb3159c1e54fa189e642627c1c5670b193a2e1a284448feb039c2d5820e8fe70c8c7ec47f182fa3a2a3f7c32520d916ee27385ba8fdb05f485347eb85fe41323f4c17d20c91f8618b90008fbf334483c47db805640323ecc4ed1fe51f5625190848f9f00bc81f433786460cda3e4c4a9204d1efe085902e8f2b0bcc80e4793862e40da3c1c3171ff90e26191838886ef05fc7d0430d85e60c320e6c2f903990d0618d837686770c6419d42f786320d0212dc2f704b50dce18d837284af0bdc12b42a785ea0a9a184c2f306110c1e1798306860b0bcc182432d862e0cb2398c0331f050ca618b832886630c5c19843ef863a0fba19ec31906790cfe18c833e86870c641a143eb863a0faa1f9c31d07e50fb618e83ec88c3128c23043bb894e0eea22ec4a308b91cbe398872e8e431cc439047158e621c52380c7310e011b7e39886de82cb1e540b240d58f2a03523abc7950ead1c8e3ca87828dbb1e5436e400f8e46003a37cc7230df11b5639186d48f1f1e4c3c747618f261d823dec7bf0f791bfe3df86fe8f331f543cc476f8faa1dba3dbc7e10fbd1e063f087808e371f8438d479b8fd61e6a3bfc7eb0efd1c663f587188e1f1fac38747a58f6e1f223c6c7b70f191dee3db877a8e2f1edc38b478b8f9e1e2a3aec7cf0eb91d3e3e7874e8eef1f6c3bb475b8fb61d6a36bc7d90dad1afe3ec86be8ecb1f643b2467b8fe219ea3d1c7f50cf51e863f6867a8f3f1fcc33d479d8fde19ea3cdc7e90cf5141e3d285068f331e8428347978f46141a261c79d09851bb63cd84c28dc31e6426146d78f2e130a365c79f09850596376816481ab1b8406a407b8dae01ea007c6cb001d1b0e361800e8d7f1afc00750ab80823e8a154c2f505510aae17a82aa88bf128c22f4433894a10ca21ac4a508690dc618d837086eb0c6c1ba436f86360dba1f8c31d07e13e162118f84a12f05fc84b508385fa420a25bc4a9096d415617d9054a0c71a24831506182fa41827e3c31f1f8d40ee256903aa0af0bf482b5067864a419a824c29920913fe628c8ff89feb0c8c7fa4ff786463fda801c5ab20053f761918fdc9f970c5c7e54fcf85ea3f3a7f1c3231fc51b2618c86c89f9300fc7e4490b892a242a0eec30103b90f3625783cc837305fc0dc41bd82fe06f20ddc17f03753e061918f8088e712ac239439186460e421c5c3230715177e0c085de878f12bc1e343c5895e0f121e5c4af079509b617f826c84e30bfc138427385fe09ca1fec32507f90b1e17e82c685830bf416042bf85fa0afa0ccc17d033106560be8194833705f40cd41bf82fe06fa104c181041108360c0820c880b0c9420243ff864a0ffa0c9c17d0325111e2568446888b12b42224443895a110a135c2ff04d509be17f826e84230604108420b8302082a107c181041d0d461908350871b0c8c1c6438f86460e3a201c325080510fe256843e888312b4220431585f60c5223dc4ab08f511de255847688eb12ac23a4479895611e2258c4a9096112d625484b4a1230c84848508b852e422a82fc32520bd41160bf90449f8312b47e04b4583022d127eac2ff1fa93ece0be8fb2a15301047cb50a7920606642878360832f14640cb50a5999633546dc84231b2d428e815832ea143033c83a46e98f261ba4079509f89f214dc84ec4d10bad1dc63ca87708e271f54389509b823e0d9284cc5c1065e1cec3e54db1819a41d2667cccf1b61425e0e880850379425681987caa127014402e8360a123017428c8350a11f02cc0578028865f0c5c197508d89a600847f5508b85fe17b4085826e9b2341fc2c64cd199a2102c21284211a3133466688419082a346a668cd33085a3bf2200c3250801332e6658d91085a3342665c4250842332a667d08b199e10b46c7508b883210546655089821a41ca843c4191dfd4216096862d07c6117a841c635058142062248934a0ff15942b184e0a0fb0bfc085826a8fa71f543e9507b8a1e14da83ccd231e1a103478250779a923c4c20b8f6ca0eb0c5c01980f320560cba200c5ab080141ce25685f3069611126d8ccd51b62105c6cb50719562306420b8ba88803039c2004e8b8d5a3a2c82e84e0896712a435784b29f8f00fc7e342c385fa0b0a837c167024141b620183fd0222111219bc3a9066d41ae090906982ce0542833c0dd0805419682e9060a0c71a04334506180a2066282fc4ab095a0ff282ec5170a261a6a82dc40d082e328282cc32501ba100282bc63505853a2e3568e8aa0ab1ac418a5053864a)) (q (ReplayFast.packedGroup 6 0x2c2a575c1851472079a3ebc72f0fad2a561d6916c9507131c26b85d494fb115c1f84a778e763f2a531c73d149f1bac0794a31946213dc2788b9e946328c48b94a41802a008c04e4a3b80360272518ca4115d645945598a3b033a293c54a8a3105fa0bfc2d0820b047629f40e38aa6949f2acc51d819d0176290401a91650446061437b90330da62cdc5318a77082e03245274a7794ee2acc01a819d0446454253bc0cb2325298e8b2842d01923f0c5274a3b94822bac51c80bb006a459453b80751476298c216822f21cd298e54180bb22ca2acc60a8b1314c528ee5598b4314762c4e20b8b1294ef459454a8a77150628c6556841501762acc0648a311627011c8c74a8385fa0bfc2d08237041528e68ad8ab3033e032451c4a4195d645940f98ab3171a2a0c0188b1322e62c6c59d8185033e290259dc419019e3ef258dc0bb03e62c4c0188ab316362e9411b8b3b033a061437b86d3166e29060648a40966f011c0324b13842608bc58d4aff883216547ed4aeb85fa0bfc8c3911109ae08e457f8b57184e07045754aff85fe0bf4888823504260c0417d803515fe1f3437c818522ba467a57fc2ff05fa444411c82350426461c26b8f9122ca07cc6018be3184e2c4c59b8ae30c022bfa59bc1c1166e18045b44b13806a2acc589819d21cd309e17e830103752f8e8b282ff1f22300c01a82fd2222084c8c384d70b1e2acc346816b233a06740c286f70e760cc42e08393029611dc61b8fdd07362f8a601cc03182a10246134c0388421054601519d85fe0bf488882350426461c2c781f3162646742e0519f956606740cf8a3aa33b0bfc17e9111046a45940f98b13082a2d0a56ac30105f607ba559c6970d0a2acc56a519b8af614828ccc069209e148251cca390386297a8cbcaeb03862e7a8cac5010a413e7e7cf837296a7167c8294b1385fe2d4c7c88b12a2e345c40c25193819e0bf417f91650422168460a5191844a06128c7c02f065e3ffc034518d8e8e1b2a8c5c02f23131cf436a806aa30f0bf417f918581b608428c1c42d1b61460601881a9226d45fe26b85d6a1cf439c0c24b1b85fa0bfc5d29159163545f63b8879ea2eb00b410e86cea19f433c2904ab3a2ea2aca8bdc53f06e545e60088fa2a2ef139c10f9176a1a313ac86886ce9f77033410d8fbaa2ef165c8b5517585fe0c04825517386020bec0f351718dee1cec196516f8a020cea8b6c4631fb945ae2fe84250b81452e27e8fc695ab0c0417d914a9567456c55981c315a945a62cf85d4a2cf00c4079516585fa0bfc8b1c0e70b5608428b0c4fb22bf00fc7d1515d8192079a8adc2fd0602455280bc597019a405c14080f3212a17028acc5a10415455e2fe845ca2ab02040dc4fbb81e63eec3675153806245460798fbb03090fbe2cc80d307dd453e2e087a50de945362cb85c0a29716340f451498b3e419a8a3c2ff060245160288192a2871aa4860514187f2111a2d2c5a90b49195e3158656a27f33f41178e88a27b19fc22250b39f560f2c1c190b2a27704340915139805a06a427a8225226f01ac363c6c7030944d609f863f08ed44ce35a84b4a09b4134186513189ee0cba897c98f005207fc1374fd3810205fc7e9500ba01628ac2ab89d8a25b44b474e86011efd44b62fe86051d4144ae0ff90c2822f045c22346098bc21822894c0e501c205e2893d0c3021608e4092512591ea0f444fd512385fa04cc0bc512182660b1288fc13506fe11e2880c1bd0ad64402514ca2911ea0f4c4fd511d8ae602dc1e550f7820a43da85fc2cd036242fa88dc21322223e2a393c71b0e4d411e1739046a0af04cc82b51198b42176a86ec79b21b9445e023818ea22b151c0df51138c52195a888c0db0411443e08b8444a21b04342225023864a0c8c23a47058362408c38282aaa21704cc0a850f78bca09624c3c381027a11e24c2c3790cfa1a0423c898182d23eaa382c71b0e0925f60868e8a92e705a423c49638d8a1b824acc6c50e69117622e84b11301117e1a283ca88bb260425b8981207e261c22e82db21ed11768858963130a260481f8987091e25f431485510d4217644b9847d08ba195c3f287e70e461cbc77090111da62564205830b02a6117a885c4991301442601c87c30051441e1a283c4a20b0d5c09151039daa343c2168ea6a20315247d550ff92060d8a87ec10b024943ee09f82c2a1f3131c26b85daa1ef40444ac50f583863792318c631037d43ce0e38e0aa1e30d141ad4caf995e068462f50ef83823b12876c4f90bb543ae82283b0a1d3126486650e7a18e0cba81fc6af207d439609781310051438e2aa8582a1c3167c82c50df82f2099c0ee47558f021d5286ec7b90b05411e0999046a1b713f42ed50d98cfe1a1c33450d78d460b6c86050d586d215841dd45a58b4a1a6a869c5610399434629190cf8d8a1bc2866c6b909693e762568f9ca1971a8c185865721931edc39350c182f6430285dc0fd217542be09a90aea18f1be439e44618c5a0da423050c58c7e11ea861c10b04dd4306185904d0181117622e8980a17f04b431682aaa17301d404a90b8a17b04b423050bb81f200a285cc917024542de0b78122a16b143c85850b3868e1382858c0511fd541b62b4858ca083143c7f5445d896e11744c0501d826a11e24bcc55d0775117622e8969893212c2470c62908c1) (ReplayFast.packedGroup 6 0x28da809c5010a061c2c5ba91cb161213fc075817302460a3c1aa9012a1372b0c84cc0511601291e2fe84b9097e4262385c5010a061c2c8a88ac88e17426c8e6870b0a06140451b84b909fe146c01681ad030a1bdc3698a4706c51c2e58485010a0612fc27f851b06aa2b0c83080511602094c59080d303f21c2c819916723a7047c29e509b981e473458484b90a36426a8e8c73721431ed42ac509ba142426c29e51cd8a02140c8e88b7522a247345648409181d474628085030a36102c21291d315914736280850322a22b2420391cc961314042818acd23a22b248ea84070812102c5848c0f22962dd28eac5030a022ae428d81ab159a181434886830c4624ba8e8c51b23a2474e8ae853ca13300d484c4ab79642424455b51d182e603ac0924ac9895a12bc56490911765473e0d58184a39b452c5845013a0c22b0a523d013008601aa51bc4ad095e291c8488a36a39716b428085030d061a4428d861b22ae2b328b2c53d0b5a1a0c3488213044a2ae48e48ac316ba09741879164a39312b425790911683052455e4ab9895a12bc5a09091157145d60d69174a3873e5436651c1834206b451b50e7806a439a8b2c61b054144de04081bc97b72f6c10a822116312f6e59c821916292dde207839b16ed1bb602391368a7b14f455546cb84ba082a29ed1c317b60f9c2758a930a7a459455891c106361bb43da86e10d8a0e642bd851f0ab21b2c3248a87185e2a825edc53d17b546e625584af01060e4229ec53b0a7a2a3c8d68a7097b746e41f386950d0612a42558bdb150e452c55091c5151e115c2c68a93238f15ec51151c5895612bc1d58ff697b72f6c8e1ca8f235a070c5384bdb89d6459418e8035073a0cb439986d70b3229d439a86c5152615ec29081c314e206ac0d081ad14f629ac5ed8a348d971bb436587b50e7615642d98328a38312b425585950b2e2a6488b8a74a37f1e9c28f51bd988e30ec3278b7ea3772f8422b8c12a373454454c5197895a12bc2818501232d46de1f189e4a36b0ed450551b38a06011c0d3818ca34f13a419651979786424456c5193861e07c28c3c4a9095a12bc4f65165895a12bc281850114d6424454550958c3617f45074c43883a283a61fc4a9141d303e25684af0a0614045fbcac121222e0a5edc05104ba073c0c94bbfa2ba2e42566c4ad095e2b348488bb6973b115c5034b75895a12bc56e9091178d2cae25684ab22c92c2625684af0a061404567909117752b4e2d080db047a083a552cf9116611e763e9879c94bb0eb47fb4a0b8096141419f49e98b2a42547e243e980a6404a1f3cc3f13d22e7427784ad09562fdc5ba8a0b23260f9c6078325200645448ae83ff1656310c55280cb043e41d21f3cc3f13d22e742778b0917b60e748c383e907ce2b4c52e8bbf0e660ca25dfcc3f13d22e742778b0917b60e7429d831b0e960dcc1da8bbf00a6404c27f86d695a730fc4f48b9d09de2c245ed839d0a760c6c25684af005e1e0c399874b06e60ed45df909115a6011c35f519396ea2c245ed84a9095e0dac4f24b7593d2464c5ce49e996ea27a4617c68b0d0612a425583af093e053c3324a0b895612a450349e993d2303c5ba8c43187e2c245ed868b0d0612ac61786630822115c3248a0a984314ec1cf845706dd27a68ae8aa516122f6c25684ab07fe417c00e84d10992404c5df91a716ea310c61f868b0d0612bc7e38c2f0cc610ac32489e896eb465c610918702e610c45df8355024630fc0e3814916e93f5e7eb8738a363072c05d81e6a35f135c2024b09987e46b40e18b08a35b12ac25791ab811a15241c851a98b42083a8d3c3b517ed469625684ab222d425684a85c2a33b19a41208662a1a702948695193a32646745525193a2ba464c61051a3889a46863bb8734a30f461c8cfc6950d0616328c9c409181d461e8c39193095212b425789ed139e0f3c5fb519d885a105c6219197a2a2303a8c9c4a9095a286a813c6a90aba05ec1e990270619461e5fb84a9095a12bc4f68a1b07a602644765173808e1f828b6c4a9095a12ac5095027a04e1caa8b2c0dd0809457625684ab223145462cf905ea23303741ff5117864a400a888c22f03093f6e03a81f09f8718fc09f82c49f7b1acc31146258d5a18924acc9590a4130de15181be9863012c0c64c278a1e2c0238dc71b0551305626b81be98070ab48224be38d66186c5d2c68f0b192e7e18782f0971b17f42254b7788ae272a5b4c4cf1fd52d5e2a4838e9687073c7f54b3b826a127a596c13508f52c4e005806a961f0ab41074b0b843a33ba583c50100920cfa580c25d03312bde31a866495d7140c88b4ae78a02148a571c25d04192b7e0868440954f174c33241178bee045a53bc35100a60d92536c23d223128e6231906684ab0954518d15b232d09565738a3104a9241e12085d884ab09544838a3908522a9a51cc255120e053c0e18c30920f456c5368429029e2c0212ad15b09ee00d45598aeb15be29b410d82550342439a12ad15b15be086c583825515c62c4c587915b09ee00d418082fb15ee079c51c8b0b030a0e8c53b86f684ab2acc17f8255033a241a589c2ff05f6090430b82a0954f070c5534aeb83862a9c59684f7006a0c0417d821b15d603347de4ae796262cec8ad8ae69677070c5bb4b37819a03ba58dc25505152c4e0e081c722b6))) (q (q (ReplayFast.packedGroup 6 0x3912585cb0b1a61309611a823302a1303e82e8f8703312fde2d2820e97871e2c3b44bad975a0e9c1ce8eb8975b3aa41cf8ea2973b129450e423183ea08c22b5c56b09c1160e2a986a10b052dd62d085d496bb02040df4ad98d021a243314ac78d56186a502c40d084a108c56c8ba893d300c411789e893e72f9c8d68b108e132b1c8a889f3063a452c38449ef89fa457a384d1c50d2a1a0c25684af0a3616343848bf318162f5c61a857b076a10c44f747098d2a1a0c28d858d095212bc5ae91bb140a2f3c3848bea940b12b4218840708ae28142bd8bca96bb2d7434a86830a36163425484ab1826471c5f54b5d895a12ac2188407140127ce563914b238a454418e84ab095e146c5e98c1d180e115c8cf8c2517de15ec1da89f294fb033c53e4b419fee2f4a1f7c43107dd2cae11b820c960f033410d907495df0a4c0924ad9a2a22e42564c30f1fb52b1e18e83390a360d6a562c5a10bad2b0e25484af13c92b0611181849573086c1148b18956f020451bc1cf03712826000832e8f9f452c61747098af60ed44fc43e5861e0a821b6c36d22a20f942118417180d130e1e7892687cb0db48a883e5172210345ca436d806213ac1f2831d06321c2c25684ab095e1f3c5608ba9045e10645c8832520060ffc82f8b1f0196008c00e84d10b1e135c1c88b8706da291483082531fd607e438484c3039e14fc57747cf89d60f94075831d06321c2c25684ab095e10b48388add064a400c1ff905f166a032c011801d09a2163c26b821b07222f9c3e781f904a606621b6c4eb0632012458486ef0e7e1afc36b836d160d1f3e38484c30a76311a1f2c3e50992417c27e8c2f0f9d0f967e383e48f9f1f3c61d841918151f3e215841318310f961f2915107d230ec2128c1c87d310ac20f8c2a87cb0f9420f8413180d0f96605840d18390c7628d8b2b0a7a0c748ae8ac8863b146c59583e9146e00b4275870b063a0f945ba85950f9e2b0c50486d70dde2c248ba822b22ca2ada504c53923722ae45d647cf895a12bc84883e516ea165418e84eb0e162b643e786d70f4e2b1a3e7c5390a7646e456243e5863a2cac1f2851b095212b425584af0f9e258c27e91c51f8e467c5049091158a2e745674a0989562f0c5a08bad1762115c2bd8a088f9f2cac1f283e9146e06b4275870b095a12bc3e787350d8a2b1c8488bc323362ec2563c3e9146e06b4275870b15b2466c5634963895a12bc5fb43e58a3614f425684af22ba2b245ae909107ca303c5c143e58a3614f48ae8ac9095e12b42758b5d212230fc18e83e9146e06b43858327238a2d045e18bad08ae2ec429d916d23360f944b14c3f96ea104420a8bbb185e2e0a5aec51b0a7a45745648b5d16ea102c5664b5d8a3614f48ae8ac916ba2b04607c40915992d7627e8fc7159e101c5664b419706452c5dd4b2b87d22bc60758abd82e6048a523d0cf03090fa65238ac307d2133c1bb8c0e956b1bdc81980ee948f291c8a8851b15e214f456484af095a42441aa8ac1159a108c2748033065e1cf4375805307d2135426984cf0a3614f40678033157a2ad40e18ad8957b00dc0b9816d010200a40df80e9055a03d41148abc95e312bc256909115b2071c5a04a4787d2134c34184ad0d2212bc28d8b7515e2291c8488355159a186c56085fd084230fa578c4ad095616542cb8ac920062ada523cac316ea139c1f484d1099e1c2c28d8b5d148e14f459591b915922eb418e86d7157314fc1bb8af0948f2dd427386830d22146c0758031045e291c55c861d0bfe06ac22e8185049a1bd48d287a520322b22523cac300a22dd45ae8707045e291c0c981cf181f2bc40e18bc296bb139c3e28b5d045e45ac5664b5d8f4e139c385851b0a7a2d7408f8ab90bfe148a5aec51b0a7a06ac8e443e9a0262adc84d8ab907d22b0c28d8b5d2132303a5aed013156e426c55c83e90d061a4428d91cb15e2465c5c190370a7a47345ba861d0bfe117411c81c116b94736341869109fa188c5365197a0262adc84d8ab9035613ac01a81850dee1cec01a83e9095612bc8d383931fee465a8e5d013156e426c55c81ab09d60fa4561805102fa146c81b853d0072036c0408029063e2e0c01a81850dee1cec8d391ad232f2eb41ca8bb0a06f404c55b91a51592426c55c8031035613ac0c286f720662b34067840d01e5406620c85c0a0270fa4561805102e61a440f9901304de066261bc7070dae07ec29c8c36a0270fa45619061202600c410d82530952146c1478acd06b640645ba914b1776107c4b750138a36474a385c51b09fe140c2809037146e0fa4385853d20262adc8cb91c9823e2ae2809c4ff0a06140481b8a3707d21c2c84d90131571426e1f4909a8e17140c2809037146e1c2c27f8ac32133086c1118ab721322ae281bc70b0a02140c81b8ab70436140c28091cb158640dc55b870b0a3614f410c91c8a397018425684af0a3642441b15197842a1c2a81bc06102e6049c0308173206e1404281851b0a7a465c8e58b751f22097456181c72391472e28d85030a021c2c1159164956f12b42578ab6a0271c2c280851b181f14f4110814916b91c2e28085030e162b32584c1ad0309291e129825d164203340fc470b8a02140c8e6870b16ea2c245238c0e96131404281870b16ea17f4348851b0d06186c8e68b09202614f408f892f035a) (ReplayFast.packedGroup 6 0xca294cc3991cc94a5e0ce8da49afb06846be4d779aee068474c5295838637e2949c3cf11293a9e7538d8522e14a466d081a11ea14a3e08e817885d701d4175528d868a443a945c7df19a2108c2048d3a9b0b3b440d08d84a513360c0d08ec2a50f01449395285890e4a0e3c58736a2e313dc01a9170a5033b7c0d08d8aa4ff35fc0d08eaaa4fb3c5c0d08d96933736340d08ef6898724e4261891c931b263413e82891335144e28981949b73332c6dc527b9242244c13f8904997b32f40d4819d18c932f6644819f1af5318665e81a118c1330e6d3819f196126f64de8dbf033e330a4dec1ad034231924c6c9bd0502263293cc915121209fc49d5275884e0cc28bdc07922f549c6206841f1ed934d6212841d081634d2909c425189d467648b812085d70bac34b86890d2a1a3c8189271063e49d4909914b190643348ce8c5b102149d618f817d05de2a9a938c6890d1e1a5c34a903106c9321e067841720e90bae3448681190e0bac631c665229619a2175cc87063e1a047da927105d649d42e585cf047609042848c62a4eb321c93886890d023f1c3314d7989d63dfa643c68124e21a2417786650b9e14241b24c63a4f2316c408927498b735e462d81ab033a318a62dcc5b190d35e60d48d78a4f31a3c0be8513208609b40ca4d79835a067c6bc527789d613c427b8f14a4eb410c0f452738a263faa62dc1a118b549c62e99212a4df35ec0e18d50997332e46278c53082a315a65cd26f085a105c65c526f994a106464f4065833e0192936c5970b8549ae1d1922ea4d331d40d08c58a4cf16542e15265a4ca325c0d08c5ca4cb067c0d68d86a4bb067c92e52638486048a92fcc85033e35d2641c5d319052a9e34486810cca2a9c641c5cb20fd317e64181a918bd320e6b9819f190532be92f8cae98bf067462f5261835a067c6ae525f835a067c6d24065808e019292ec04724b713c4032c02d00c949666fa81c11d59495e48b81269da707047695255a4aa3c2c78c840b1e05495692a840908423dba92acf79082a3d92929c049008e366a911c5ab244549462788184a49f091c330824ca49b070c6ae524b8386319a6e8c1c31ba1366602480471b31467634486812339492669a84151a39477e27b91de9d731aa42bf44338bc210ca754cea907420e5c7514ea99d720e5475447a386420c7c1ae47118e224262390c2f50bc609ec0fa87a30e2a1c84923d0990e37056c154418f8096063a388c71b0e2141ce83984e0a4771a9c91d524588fe1e82921c3d113f118263eb8608a48308a46984e899d0a17f4744523f9d023d542ff8f509c3f33e410d8e1ea447039c20141fd83fa488c161523d9de63d4c1ce8f2aa4131a243479208a4771a7c4df43098d4e0c22288c51106a148e62d0820ca46f02b41e352358152017a919c0592449262e2f0898aa463349c697839d1a2d2dde7958ef31e922ddc7a7522f89de4752912c6970d121a543409224a45b15041c6522b80fe01f40bc52298a8606f2913c08902f1489682e819aa433245c90c8028a447059c13752218936433290fc543037548761e783691e61486e2ec8f78a3870b9410291c294ef29dc1ad521981f60482100c28f04011e8625384610c5a1e8287dc20521f51fc634b86890d2a1a3c83f87f102fe060490c426d84de09b40898feaa43309cc0b382c6a42f05f40c0826ca42b150c89b52138d121a04908c2ef0cc91e863c087a08a13142429b456b8ade15aa907c205058534e669c84091a41080610090c285231a0434785c90522187a906c59f0bb5482e05c8178926316dc2da8930a3f711148fd843e8eab02140de40a588c21d54052520988f6059c22352078b721172902c49d0cd1480e24a901ca403008c00e80b8820b041421a51ff8d021a3c30d51fd85be084412651fb8222100a8fcc16704e51b0e36086c288f311e4239813920a51b1e833903a80cb1b1c032504f8092413c8ca51f7856e05e28fac035030947ce1738668a3e300b401a8c6a986314146184e2d83ea38b2157c0e3055d2a9e3448681154d47be000832ca3db01640cc4b0f84762c3a8f5c14f076147a61d8809ca3cf0b845ae51e58922198a8f1c05d1fd547862a985551245477e02391d49f37140c8d98f9b0a410abe157820ea3bb0ab45ae51db873a1e0a8ecc0db0419413e8278068a3af17fc7bc4405a25210128eac02f00d23ffc3c151c382660b0a3cec3ad1fc5182e3ce860aa337020404e5197a38601a249fc0370139247e48f8557127d46060e5913692b325641964faf819a3eba80bc01b0379089e11390168fdf417c3f751478bde465a57fc4e5233508b61168afe9f7700c47dd51278446460286ac28f224d1fa68a387e8961313ac5844ac180622b0253ec41314f9189617e8624814b029486a4461825a11828e6c4f723992bae0d38aeaa28317bc8a0511f8926447a857c493215d473e0568fd8a0931ac4824490b8956242a8e6c0350659472e17891c982660b1a8e3c4e90f0527a620c89e8a377108c197519f88c60e3a8cbc4df09ba3e4c014834d088945b61be80b1078d45ae2748035239d443e2fb910ea2cb1424285869aa137168411b85da9637067410a8b1a9687143c5a150998bc60962838c13508ed40de2498402a027015c0bc5003845208646784c3f815205e2617c0cd22a52c2e585821b045e)) (q (ReplayFast.packedGroup 6 0x18c53083a325f600d45578a49152a2942031c47d0e6a1d6c399874b1f2a138c253802f200207341d183d907ae1ccc3a592fb09c600bc80084c700f6018c8b8822f029603565468a95152d01ee39e86eb0afe1294399873f094e0cf4017873d0daa1e6489c806b033e1ee438e84a50e7e129c19e81c70e0e0c5c27186790cee19d40af816100f6070c2a682ab0dae07dc283871504b501ee252873f094e0cf43a592fb09c6400418b86790cee057c0b081630386153403d86d70d7e03543cb4799894a1cfc253833d09c600bc36a83170cf219dc89c806b033e1e642a686d70f73165c0a58a8914f229cc7fc8a688aff10b411780f083ef165c10e81f6839b131c33c84a70946058c3388c4525ae31042bf837106de1ee40048079097a1c0c58681cd06ee2b5c0cf818c9693138c5a4802f0f06400480d8c449693298401a901a890f1ce43c6848714c229641d1842715b5121e2438421084e306a243c4e3005e400439c878d0946121c5a48c45185312246194b498e721e341d18adb153e071c0a48b6e890f1cd43ad87390f1a138c253848707462b6c61483d7017615d40e3822f16de45c40d491931691121e271802f2002128c6228c3325ee4b5c1178487017615d48b8864d03522de48c98b4ea5e310b49784af395e61cc2978c4a7094612944f190f114012bce97983a326061d94579841518712bce97983a30e964bec26484e315e62d9419492f10e712d96210842716c94bc63c6877b094a113456d8b659836301451c8bd095f7072c0f54adb89462b6a579d2f307461d2c97d92f1098e4b5c2ba81c715f6070c97a8b5f260a2bca57dcb65038607c48f38afaa5eb473439e81c70e721e343758575098e070c97f92f5260e10b4078530794fe4c168f381f0a5eb089411792f4a5ff128c537842d152a154c2438b02a5eb29fc8c98a78a5e70184271867902b2058c33880352002311497b92d70afe1f0436e80bc988b0e846225001882a4002978c0bb25e2109c20a92f307464bda979c0bb09c6129c01a8c4525ea0cb2622c39518894bc605d84e318520e841d18395006a3114800c32f200230e2622c4c7188330cc5ef8a95182130e625184a50b2a0faa614c4a707b24b441944c1780a22d0a5e1c4a3094a16542088c1717860faa60bc4a30c9210442434be5963a3fe455f4ba7810600a25bec08100512abe25184a5082a1654557879295b719242434aafa0020faa398c731155e4bcc5d34aaf96fa2abc56d8c1718521294206844d25fe2f163b2877495b71cc456d84c7188a0e941cc8c39152a2f9256dc7310726457a532c77b0e89246e37c8ac0923301f40418faa8e631cc45d3930514ca2b6c62092f10eb21cfc3a5916f178a311497d8be5075606b425384a512320d1448d52fb894e128c29d836ea5e32b6c9788c409d2301a436a876295b71cc45d384fb16fa2abc9828a650056129c97d87490e8a1d0c36a877b0eba4c1c1eb857520f60d4c56d8bc5033e3a4297dd30514ca1cc45d384a7094a4bea983c4a50bf6114461453058e622e9c98293070eb21cfc3988ba722de0d545e2516f894e12948b753078e622e9c978930586b23102978c4a725e11cc65be8aaf0e6230a2981c73323994c060d58ac08e63129421191a30e614bfe25184a5019e0fb297ec74b0f0d4bee1a992fa96fb31140e3814916f941ce18f833320e54bee5e292f980920cf297bc4a7239a4bd696883d8a5e70e8c62252d7894e4b5a978c3d70af63112977c4f7231300bc8c4832ca5db16640fc52eb88ce100c1ff92e98bde4432037c06f024d0dd629d8374a5cf0f4c4b252e58b8e17342b552e385fe17b434d4b57811a2d5a294c52f0a5213827c3c017004a02720cdcf8703354b86117821d19d94b7e3d5851ea22b17cc22242b5856a445296ec5a504154b6e96d88a7119a16dc41f52dba40e22942da8832a40f16cc90352d98b4e168c34d52d7a39a4b441eb52d58a1e0662969c3df25a31d7439b52cf8b3a166c34d52cd8482185c816460982f61a9c304830ca59718a42408650a59305ec16d830aa58f14d42c652c582f60b3418552c3943e0b3c4d352c18bd2179c27052bf8d6e0a6c95740c382f6030a36fc17b01461aa42ae83d30dbd4af614b87eaa57717ac95cc3451d164ade0b783caa56b14d47de52b38c2e186433240c3a09a030a958c34506c54abe17483149d2f0d1488e468d804a0e3a12ac68d04aa052c0a48668958f171c5634e259c4a087474b49418bd61112498c2e5224124be498892e826303f407c8301211e05e409890ba925f117449785b912814ab60be81dca55705ec1854f6d89020f8c7b64f0f8216048255ac031156a0612780cf0f08263c02954c323063e0ec28a1c59f07f91c6e1e991428e230ba414c831482ab05540a9871084b31ca439287130e321c6c12c52a78d1219f42c652a58a5614c47f752a38a5e14a47f740f78e120f9a078c0f7000a03c21ddc15d077546ee01591ba93d313d44f4422d89da08b287dc63f21f52c260168b08a5431ad47da42018be208028e1c6392385480e3199202a3c714648f151418222450288fc63b223d415e17390568dd3033c37450df8602437a93dc5730ace07a24c4d27b254226244d852a184fa0a244c849898502262294fce93034235d294ec1ab033a36d26b9ce85034235ca94dc5591fce) (ReplayFast.packedGroup 6 0x24dc4c0c189199525ce88a8e8b0d1e17bc1e2837b09c11e2e3c58b8f085a2a5a3c5c4150f151ece1e283c70d1e1e660b784468f2f0f141e3868902d211ea3c8c4a51436129491b877911da12441ea89ce8f1710645424779878a0f1c344897288e711cc23a868913011d7e09f90c48e8f128c5034637894a280a116c4a7094608b2283d2090789138e31b863b09c1121e2b38faa88a311445cb83a3186511461d0848687b34a8450b43bd8d1e0ef422343378a1617bc270422d93ea16cc4fb41f7839e478a03dc73103ee096c2bd84e70a36018c03d875107b208b419b850122de1d1c3d6851f0bfa3f1c5c9433797022eac19b803b06c50f662bd84a7074a0f5c3ac875f0e7e1e348b78adb083a2ed2116c4e718360f645dc407b8e6207dc12d857b094e129403d84e3045a11441d28bc3180a17f420e83d70f66112a271c4a517262e3c2fe840b0f2e112a116c07b03ee15ec03187310ea2138c6028bd1075242ac54d841918721d943e2822d029e2daa271c1f70af61d44031873109c610942058a97179a0ea485544e38e6217f40fb857b09ce018c25385070eea1de43bd87770eca1d743d587c718720f5c28f8393097e42ac2e0822f152d114660d8c0908161e6203dc73103ee15ec3c584a700f60f5c3af877b08a101ee0fb857b0f161d44398825b074a138c5c28b9708c62a5426b906700f62a12271c39309c51e2e0fb825b00c62e4c3c583a51f8e306a3c5c1f704b62e4c3c5835514a91e2e39881f709ce1e4212dc57b07464b5a0fbc73109ce07dc1c9878b04b62e82001c4a70946000a3c5cc2303ee1cc43c5841d075e30ca3c5c1f707261cc425185070ef21e2c1d78c288f7300ec7d147b38eba1de23cccc1b1812141c3cbcbc518711df62fe89e68ed729542128a328ec32a7c2128c1a8e2b10742158a9a8a9b1d743a141f783ee138e031915e83ef2e8439884e703ee00d480041f789ce07dc5ef839504b7096c61141f789ce07dc1b38c110a3630cc620846309ae419c9788aa887bb129c25180790a7e0d020e6c4a709461294509834513e101ee2738425006208bc28387750efa1ddc39f86f90f8e45bc980818522ee2e0459e81a117c901de97d92fd15b5018e031873100ee1534271807b0e2a07340d683dd1612071c117814b029e29fa1eec07b0af61d4401f84e3094e1bdc37887610d8a0f7429380bb0bfa0dc45e847158af61d4438a81cd007e129c5ea80830f2e1bdc3b0876b07b91e5e58481c7045e2dbc0a48a9e8f2306b42bd84a707ae1d8c3ad87610df21ecc3d68b090a4e14842da84bd0ab11d46253839925f60f5c3a6c75b0e991c562bd84a7074a19241eb875b0ec21ecc3d68559097a06b457f41cd8af6129c1c983af07560f5c3ac87630ebe1d843a586f90f1a1eb497d8bd5035a2c240e68ada8a9b01dc398806300f615ec253854d0e2a0e4c1d783ab07ae1d643af874b0ef64bec283841d17a91c56031873100ee153438a84b70e62018c03b854d0e2a17f427d87510f1f129c25289ed173a159c3c4c6b30b191d46398806300ee153438a85fd00f613ec26384a70ea20d543c489fb0ace3f642c6816f22791e2635987878bd6186a3a8c4a706c60d147f189c50732292238ac0770e6217f4031807b0af613ec25384a506661c543a88a1b256227e23a8d2a1094e12944ff92b114411c5603b87310bfa018c03d857b09f6129c252871513a2271c4ef91ff25751c56398806300ee01ec1d283990d7e2f540a781c716bd1afe0418fec8a9b131c03d857b14aa15341d2839918362f440a78a9516d63014325814b13d22a6a2a6c4a707ae1d641aa873f22de2ed203dc4c909c6308c2fe84510eea1df43bd873f0df21eac8b78bc10a9a2aa403d802d035a45d406a8523165e2d3c28185df04ba2b5a2a6c22f161201ea228c5fd094a1142283c4a517190f66280916f0bfa1cfc8df407b86aa298203bc06309f630f439884a300ee0e4c1d783ab185a2f64324854c80ef018c01f84fb187a131c39884a30a0e01ec616864907b2122c03b80830f0e2f643a5837480f7128c0a7807b16e6192c4eb848f13b90f6625384a30c92122c3c4875b0ed60f62283c3a5073230b45ec8a950296053c6068aa316e6192c4f440d583564642031c0d500c62e840a7850681ab018c3988ba1172e0e9432484a301aa2e142a6d2fb0ea21e3424540d58106018c3988b9717420e9406a8a43006e2e5c5d08649145a133426584a3094215340a281490f86122c54280290f2210ac018822f0196293a06ac0630e622e5c5d083a5098e00b42a681c315da41141bb82ad157e2c740cf821d24a21bdc3c780d48a9b2e84283c1c716b1121e1d28ba086e3020c04e40d595b610745c940638e62138c03180d506e207de1d0842704b607dc194437189c630cc1d1825b183507de39a875b1846129c1d1857b07ad035639884e301aa10548008c3900661ea439c83290746052c55440038e861cfc3a7873306e2000c19640d58e62018c23e84c701aa0e8c1ca8c4081ab138c253825b01aa07dc7e5425b894a10842fe83292342112a06ac4e3094e035419481f78e6a1d6c0fb40d5894e03540fbc3d70af6308a06ac4c9098e138c25384a30eb21d6c3a58735065a000c1b88b6501a907362db852680f7128c24a903f13a9018e39884c715e62d2439984870e96)))) (q (q (q (ReplayFast.packedGroup 6 0x119e27e84f906b5117e01c85ad0cee05643388467002e133445f845f10923e8c2ed904906b621dc28d827f0ccf0c343eb860688cf0c8c01c8467045916e627e8f808adf0a6c1e1844707b211ae34384370399111e0ba816f09421a6c1a2844708d60f12248c29b06f2441a233c4fd08a1117e26684df0ba910e651683a3145d0fee6088ba1082e00f4554425b8072128496785d50d3613e42348c2d172e096c61943f58b3e40ea1e1c29b08bd0efe967859f0b3605c422143878646167c23184e1096a22221b7cba11846102420d8c1108c630ca1a7c03909fa0a461488bdf072a2e8214dc68f12f90a461cc83a3170904e6340867f2571018e26884d5069e08b201cc03900c6045624784b080f71a047da4063807201ec03187310cea057c252836f070e0efc08a89d1079204e419283f5068a0d1c455894509c60f0c7d586810ace15ac50d8291143a16cc2db8a1f12ee0bac2b783d5139e124483c8667134e0b243824291868a1294340868f13a20f244a2861f126a478c1488ccb0312265c14a927a852312944a2893507f625dc148829b047e265c4dc90fb03124acc9618aba87f712942dc9203143d0f0e252836f07ea0d14455834702720c941df80630e6212840ba83c307f641642d1843912ee16dc2dc8b9d202a287a21cc3fb06de02c425283f5068a22ac09c832506920374080802887f705bc1df83f50e6201ec1c3910502290fd609c832506de1cc401c8387077e27441e4807b022a018c25084a506ba1de41e283c708ce1a3c34b856702de02c474587911156251450f856b0b6616e41fd8b9d12ee44241488935201a26044cb41398e6200e41c383bf13a20dbc3cb873100720e1c1df89d106de1e2c03184a506420d141a483471156138c23d813d027226621dfc36f094a10e41df836f094a1d421dfc36f0072018c252832507ea0dbc2528438870f0dbc01c8063094a0e1c1df8439063e12941faca0307ea227c11643bf894a0dbc03d83870e620efc38a83530ea30f645014715894a0d8c21cc34514050efe25384a506aa0d6488e8bbd181a30e43b3874106761b2427f90b115a10e1e21c873100c600e41b783bf070e0c7c03d87150ea20d4c1e29237078e1a3c2b7816f016202d4745836f0ace0c7c01c8063094a22ac2b58a1b07f600a41ea8335139d1d4660f842515451c561df831f094a010406e8fa309261de41a28349115600a427189868adf12943fe88ed068a0fd411644398e62018c01c836f077e3f1c23943bf86f23e8c02087150ec2118c1df8425083230121dfca9b08162a5a1c3c31f06de00e403184a509a213541a3856f045a0f141e58379015a273c7d188ed00760f541b1852b14350dbe4ef84390ea20d4c253806300f600e425289ed112a225c1df838713ca1cc425184e313c60fd427085390ed62ed452a8bd100920cf43a1874f06de0e64611476b894e018c01c873108720efc4f2841d13ea1dac4e38a5893eb129c031807b007212944f68895112e10e41c389e50e62107427189e307ea138429c875106a6128c4fa8bd517721d84024833d00821d0c7d1874f07260dba4fac0631f8e10e24e3c4a7215612444e389fc8ea3129c031807b007210e41c389e50e62307c5ec841d084a30b455190ab092230f44fe85530ea1278e23d816708820d4c60f840b18190e1e253838713c9275e09c8028870f10e41df84a7112e225425289ed007201ec031873113ae307c1b1840b069a0d2c1c38c0c93af018c21c84a7112e225425289ed00721cc44eb83f513be13841c3837f22f1277e25284a7211227b24ebc43906a6129c2528adf13d90e1e1fb83f508c613841c3802900821c543b04439894e00e439889e5087227464e88421083a102c5cb8463171d27465c98415084e30142318c1a928f0a74094443993a2129c1df835d094a27b44a384390245274625380390e62271c90189fc938f129c4f285b901fe25924ccc03d0051251e253873100c600e41df836506ba143425289ed069a279444a889709c61e2c23d8167027a04e422180290bd627ec2db810112c90efe398806300f600e41df84a713ca04541ab8946822b045460f4947894e279425289ed021a1cc401c84a5094e27b422289410cfe1a1c4fd85b313fa1254253873113f616cc33189fc877f129c25289ed06aa0d6401d8c1f13ca3e8c20e8c2d092227f408689410b6627ea116c56b078a0f2c1c1816f222a13820e6c169077e11ea01cc4a70946129401c822d142627c40e683d9888210fc0b7868f079508b625184a5045a0f6425284a3207e08b450c89990e6108b681f80390e62251c21f92a1068a08b24a3c67f1f691a3634684e08073128c2528039128e271c81f8a18938f00e425284a3128e1cc47da86b5142e26662d98a00928f00e43988947068a2664950822c933340fc01c4947a5423ed433f86810d5e111495b822d894e128c11689e2822b10845cd40398946281c25184a713e2073488e8947094a284c887899900c61cc401c89d5022a288c1ea88f1246e02b41e5868f0a8211141c7923300263e8c49b81891596108455f4115839a129c25189f1094a284c2b38fd9078a4aec0b78087071e289474585450b6616dc33f8a27242225ea01cc4a3094e27c40e6911d128e1294509910f133222cc192916d12e605bc7c9811507960cd4912835d0072) (ReplayFast.packedGroup 6 0x17542ee92bf136605641b2851b0a6a27e42a88651203e3ae212ac4a700c600e425189f102be12540e685d5094a27b40b1c5eb2219056603084a700c600e425189f102be125424989c513fa11f42d686750ce209541d186510fca1b740ac807511d105660ac81630179095625380630072128c4f8815f092a073426b85d5094a27b42f5863b045a124c4e284a1145a01d447483d513f2158c185869a845b073403184a7094627c40af84931f4600ec01c90a9094a44ec4f6415f8072018c25384a313e212944f681cd02be22541e08897223e4224270415f82be07348af415f8072018c25384a3039a19d40af815902c609541c9809911d208b41d884f10386071c12d89a1208a0aac5818aed15d21c7c0a486dd14de02f421487832506122212dc4a5094e27b444b88950126026c7c984a313e2447c1e084a10c7e44d41fb89e504b60c2417382e50bb90c265b78b59085229fa12dc2fd01363fa40a4908f0eaa4482116c22d04ab129c0318451138908b601c8063094e128c4f883c1039a225c44a8393223e13840318ba109fe129425389ed239a0d2c3998bc10e7e0cea0e6c4a700c6225c44a84a513da128c4f8803909fa13e40e6822d08a227141c08255187a30cc5d091cd0e661ce439f878d22de2f041a6809b091200a420783f71821095601c84fd045a114427c82550af630b45cd91cd0e721e342518553091509560e68063094e128c4f8803909fa08b422889c50702225c44a84a513da27e41eb87590e7e026c12a907107ee00a4021834d067a4b5c5c042558cfa1a241c3422d839a131c031879c839b00e427e8063094e128c4f8834f138a124c1d8406380c604e412a822d00c61a0433e80390612096c4c283790cba3eac0e685d502de438430a812484b70c24252825b115622b412a822d00c61a0401c89cf0616286c1ea88ed015a42ca185c6b30d5a1752184c25b094a018c01c84fd04aa0c244e784510cba287c1a78a030aae0dba184c67d215d096e08a825580c60e0c35e830b04aa08b425184a504b609d4184438380c6128c25283828617018c25184a506160e0e09c8a128617095425280630d72128c1de8a150d7a26dc1c18039061613e461e851d12650ef609c8062870700e42d6867702b219c42bd86668617018c35782550bf608b42ea8038861319fc08686c70249095603181390946129450986b5142d08b6031822d0d7a1abc35a830b0072168433f85ad0cea128c0ac8671094a095450c89b7142e12c423e8383061209d413f90c313290e0e25184a505920b3c7c789a4861319548648308845b0c2c25180630cfe1a0401c859f094a284c1a2822c861700e42cf80630cfa41c403180390cba19f4340859f039a0de433a81590ce2129412a848f0706287c50184c90d0216b435986bb0bb226e48e192c3061507361e281cd1f550e0e2528a1b143e280c2cf89cf1676154423d836f18463044854840d1551095603180390b3e19fc81d422d8f320f2a031c0390786018c2cf822d068a1eca116c03900c6167c1e1822d021a0ef2116c4a1077d018e1e1803900c613f427c90f080c70f0c1ec822d1f6a0954250889f00c508b619283230642141a031c56b00c608b427184e107063eac0ba846b0d350f667da82550e8d0f0e7da82550c6d0a6e14a831484b726dc144893284ab3ed412a85fb053600e425184a514260f0c12d83c10baa13f422889cf06f20ec21e0c59d0b3e41c212dc29b094a0f0c50f88ab115a128c50980390942096c27e84f91f06286c24989cf16760d3c21c83d50aa20e1423188ed07f602b47d4425b853612942518a1304b6124c4e7425b80720f0c12a85fb0baa167c2ce847d0946129414d8a1307262cec5968f810946129414d8a130072167c2ce8b2d070a166c1e18a1f115622b412a85fb094210e412d85670782286c2a883fb1f510f0e25184a50536284c1e184950946129450986330cd10f0e25184a5142618cc01c866107860de44e785b908a10f0e23c859f08e50d1e09f863f058509567da829b094a2e7445588ad0946284c01c85ad0cea12840ac867104aa287c1ec85d10b924afc2b589b907860c2e1a387e70e5e0c2a1eccfb50536129425080390946284c45688ab173a095450f813512ee0f6422f84670bba111c16c89b909230a7c18a4467894a16842ce908b0586265c4d382d303ea2c5a22fc29b1f6a129425080390946284c45688ab173a09541ec8a1f0592111c2ee859d094a3ed414d8b9d007212842518a13115a22ac12a83d9029e41c2223c039094a13f427c84470f1e286c2a98c11082e2e821ecc4a3094a284c09a8b9d007212842cf840120a6177484580e1098e13e43c78a1b07b218fc1639123016e1d5212ac63325ca17342e7920307061bec34d8f8104a9111e01c84a509fa13e43c78a1b0aa62e845548b7921c20534608840f18650f6625289a712ee265c10581f5165215ec5974347915622b432a8485139e0de485783c5068e138a1e1c4a505b6287a14dc3c302de0a6c1ec8fb5094628942f58e8a87b30a6c1e1816f007216b433b84a302b219c42fd8fb5116a22cc1a284671d1625cc1ec859b088e45242ea85db0a36049482482750cce26ea223c35b0f720d8a1c3c4f90b190a6e7da83c305361244223856f08d60f1423183830be617ac2fb8175094200e4967845f070e)) (q (ReplayFast.packedGroup 6 0x20f611582291a8520d629a835a9063067c6da482f89de476a3f3c31f06460c9477484151e691b9e373832e8fa31a1c33e861e831f14140c747bb863e0c946688f0d0f6f350c20b8f668d431a1c332465790a6045c458458386420c8c91b446789324aa2184c32106460c220efc46703c6119c0ef87d110fe21ec1e6887106460c942c1875f10ea02644378553064648722c1c87f10f61a842ae885705aa026443783cf0b0640843dd88750f6e1db423e86568fa3119c0ef8323240621d41e6887103c621ec04c886f0aaa4872233c3cd0f221f9c42388ab03c2119c418883d07a61f443e0883d1062157401380190b0621e441f47d187a6028c3ab89791072126424787d1105d119e0c188351025117e233845e925f009c04e48aba0920ba495f829909ba132c0a585d504a1227e132819890f3127404e48739096045c45648478ffe20d601380190932027232bc5530cad20ce46086a51179203e17690548fcf009c18f8019064647a23edc39d1e591f5e1e888968fa30da441a479190f212dc3c847b98d664b1a3cec48f0ed91e66190832515bd1e463c88797863e0c843cac25b06b50f362b983cc8f234a8443c43cd86420c8c05b83cc8f1f3da420b8d448f170ec4445476d826a408a38dc48508fe22e2184c56707890286450876b02662184050809911061e2c18f8323059a0c22050c76b026621840b487fb0f9221cc0508321064640fc86683c7114e228c44882cf0e35028619083230142028c3b6478b8f9221ca3b5c76b0f0220ca336c0b70cd91e0607f81508ef3211c08b889a8edb2244336881e8ed7060c40747618e4e3f3a3a8c2e902a11d1e14b90fc8e63344c1178ee08e434b441ed471f852641f238ecef31eaa10b469547159df634c420b8f4c8e1f48ac905470d9a860874678426784ce47da382c6ab0c451bee263917e8dd30e7473c46c78446108c2bb46af8d56177233cc59f080519de04280870a9519d634786810c4519c62e385cd09c1199e8eb8f748cab04c40924653a20618fe31f8d050842345231fc423084a3aba31dc6b115ed18de691841d1a3917de2fb8d410842353a2fbc423085a3de22f9c1bd0372151c161405382fe014c190803716f917ae1d183991dd916e668f84251e2d110e1e889b287f30f44493434b86420d2c088844307f213822cdc40d0dd115de27b90e68adf159c2884507815a121a27fc10d0bd6110a24bc50f0921125614089488923042c8f6448ba14603c2244c1a1186111a62a28469071d11ee0468549037911e696c840288e7167c235c4630805119e10e822b045e33aa22fc45f043608a471a445f9a2a086467b4451842624ba223c5ed257910f635b849088731ac4176920487f7131c26b85dc87eb452c0a843f192a20b344ad43d99f2e093a1ebc03314c50f0e2d28210878307547f54157887a0d42062c1cf16d20dda05fc0bf02ae03121dfc17102450ef6051871a870f18e4907438388fa1f221c0c4c509a217721b7c1950326133c80b410385a6040a14dc6b705350d3e0dc8085244d0c2e23283fc86133aa45d68ec4854f034c9764291a5c238f410d8d2284f7133c263853684b7134c265853684b31354266853684af05fc95642558a061482116c2fd05fe08d410441cd839a350478584171ec9073669c8423081a3c0a0b0cbf302c2095452d81cd186a096c0e38b7104ae2f5c1168b99073a12b425783b104b2060c0cf81a9159e2d2c848824117760ed44ae425b8086011c07b8b43159d09661168b9904ae2f5c61a84f704aa296c8c591da84af46b40e64255986a00dc11681c3160a46b404080c923d108b61168bf28463052455e422d82c230d40e38b71045a2bc412a422da38a2f5c8a88c0b095a12bc1aa8bbb183a05241da8431154207ee20689e082c305840e6c22d1609058661d8257045e058411891ad17ae0c6c0e684f50102096413d8b2705221c1c61b81fb04b60a8c51b8ace852308bc01884f50dde0614153829106ee2b3a153c4f5045e00c437781850dc605842678291159e073c8588a5b0fb63072148c1a1033e0f9c1ac8a5a84f702041178031235a2f5c18d81cd09ea46941568c0b037e06e429c81cf159e096c36b86e31f89096e385850507ce0d4c5dd42599876095c117803102c246b45eb8b99085a30d41ce87930e7a1bac8b34257846209560a48aa084632dc40e38c34845b070c61a4161819e03340b041cd8b2e16540b0cb27234a302a0aac0cf083216541f8410384f607d4315869f0b6a07343ee865302061c740e182a6820716d4315869f03ea09ec0e687dd0ca6195423e85e30fa2181c28d870d046203ac12c81550f2a084c12985fb0e26095c84c81a102060584390855b0aee08b43e482a1024908b649c89150d7616320aac27b03ea05520e6c70f0e32491a0acc4810fa904563c0876c80c7091412081248073056408a81cd007213f411684a3094e018c0ac84a513d609547d1803b215244ea12ac4971f6a4a8433f83f50ba907360ac81cd045a126403184a70946270c7fb8290845b12c40ac41cd822a056209ec13d13ad057e01b8ba682b31294253806313da0564268834b04a905660ac84a700c6128c4f8815f0926073444b88950072138c270859f1fc62cb20acc063094e08b425189f102be124c4e2849513fa11f40e680390b5a19e433a867109ae) (ReplayFast.packedGroup 6 0x96c1908323064a1ecc45642f58032221c24c88b482b304cc96d82e50f01045e010831f064a3bf426e84cb0baa045c010831f1e19045e052883506460c942d9886d0ebe22e41f186c2822b124c3af885a820b00843f384dd0996175401083231e75006608284b70032045c38d84dd0996175408a8393014a20d418f8323064a21943af849f118a05642d983951e25045e08281150612029408b8865208e160c01384d903c606f212dc7991125056618f8323064a3bac79b84151e81045608a8019063e0c8c1928ee71e52105c2078d271e5a053475b81c71e61045608a879d022a04141848019106a137426581590baa096c2d990cd063e0c940a5871484b722e41b4889882b3045408bc49b219a041208ac0a506460c9449a8105061222d41b48896820b20fc0648321063e096c1af40198032229c052886102660b9c3b5849b114100661928323014a21843af889d08c20e4c41a802700321a7c2ab8105022a045c3c881e50139045e1928323014a21843af889d08c220d434f8557020a04541848891022e1fec1e880a321ad045e179830911220c94191875f113a120c31484a303c6207c2b0879b0fba0b6c8894115863e0c8c0a7811505b63ab476283951d79045645184830c52128c190832303be207c17c855f0f3e0eec86e889107aa48dc3fd410589ba132c32185d5064a0c8c05288610ebe227424180a1022a0b9496d40a5861a04142ab8105061a029408b8461106a1a7c3ce889d0906056417a814f063e0b5475642f5863e3c420acc79d113a120c3158159217a1dfc3ee82d5222505663ce889d094618ac17a839506d222441e68309103e228c2af90dc822f02944504115863e0c8c08b40a5820a0c3424288350b66137426580a50baa0c7c1918115022f3d04789839d1ef9045626e84cb014a1754010814b0f75041641a830d09ba132c05285d500420c8419281150f3a056444188870b66041408b888507c63d9a082c15911060c3408a883500421e7444388430bc604141dcc79911090566233811582b21db408a41599116124c08ac79907720c3441a8021114222b438988b510960416082811502b10ee64508321064a045c32b8835061a1a7c31584dd099602942ea82f5064616cc4568713116a05641f187231e723c743cf83b91266225c18488bc861b02941868771111d0c360528321064a1ca408b88b1094a1de441a84b3114e0bd4191871b0f0a22e43ea88c50e4612dc46586a5061a1e7c2ad88988f0b02943ce88c48e3711f43b6871a8e53029445388c50f3a1e14447871b014a23143ce88b9106a0bd4453877910a61ca444c8785111e12cc18684b711950c3617a86a506191e16052877192d22312394c4a3096600841908323064a0f34184882911961ca4352879f0ee204143d988b08ef30c8c19286270c5a2cb445c47298ac2157c44c830911951b0e3cc88b0814b0294192890a8cf71b0c03545838fae1ffa230c83506420c9433d430d8aba1e82052d03f116a1de42c1888b014a20d435388a108fe0c2444b846110ea1e142b0872f10464b1449740a59116228423f81df0f22208c1848897014a1ca418645838ef2160a3dec79911591de61c98879255104161f181048cf717842f187788b07160c44588bd10660bd441a88b5094618b438989330ffe19ec1ea87bd21c5160e4458583112e20cc43988b510eb0bd441a8713248a2282439c55d117920d641a88c090df34c420a8d16906b12dc41a903f119920d626e84cb0c86175419288a5106a0c7c446887b118d20d641a839310dd20d6954903f09ba132c2ea888d118e229418f8325119a12142a88f6b1e2210547be44b386420c942f084b290270b841f94797861e34523abc30f24c91ca618487d68e270c8419285e10bc621ca1ddc7570e460f3c1b483bb11c11aa6172910a8caf129425188a88967178c32b40218f320082186c1e50ffd008618684b32266008445644d39f0a34742068efe80430c34899876d0d5203fc389830d063e0c9445a883907c6204c0108297088e42340ef82831cd23a32010c813061a008426983251096066413c87291d1a36b408f819f196d1ca618f8325083639a46c7811f033e327a354c30d22661db418f83250d523e1445a83e31a32107c77f46a9861a44cc45044b3861a1aa439484b309622282259c30d09ba132c18f832508924a2c46084b30ba91ca6186876d09ba132c19280ff0bb61c4c22488c1116e12cc46692db1ed91c4e0a480a08d530c3426e84cb063e0c9444d88ad096625a425b88b10baa21fa2f2c4071a310c363cb8799115620d445e8875102622bc3ff8933128a12941918325029e051c4a8843d10961e442f286a902f609f418687290e4a1c4c3cd90f70c4e07cc59682c3116a18b44324835863e0c8441a87970f3221d44554797896e4a843cb495182961d1a455c8ad12a240fc4554951a54222b24a4c1670249156e2ad83c4928b0bcc17c81df104524d63af8864926715742af8897079a208a497c1e30ffd22be18f832110ad22ae44d88b109ba132c18f83250baa22b425b849910ff22bc442887b8aa2495243cc49d111521d64508449118121c618f8321106921be24c888c8f2b0c7c19084b70f29215e03a835c908f05b434d475389ee47d21f9c133057d0d0625284a307e5003e0078753068120fe00c8393125d))) (q (q (ReplayFast.packedGroup 6 0xf640d8817f0b061a7c25981cb013237ac0f690e90e3e005c323854f03023714315871b0e2a1cb439286dd0e061c6486990bf055605740a980d1025605fc45987f70ffa225405e8379005a011c0078de28d3f095c1ec81b10b0605fc6f5869f1f0d0f6600b87570e3e0f6442c848510bd0f6612b84b30eae072c04c81ed21d2218a00bc7570e3e12cc12b81cb0dbe005c2ab88590132079a00bc7570dbe160c0c0802502fa005c3af8e331b123b640a58f871fda344c05d8c9904360f3441683d91d591d7e3ab86df0b063b6424c88628dbf160c12b817f036237ac12b84b30396079c34fc58304ae06c438f85570192026434f86df10191d5e0c0817f07e5160e38f84b3030205fc16d83f30b051c7e259818102fe21f438f82cd07e621aa38fc75f1002095c0bf88190e3e0624428875710d606c43b6c6df019231a238fc17d02fe1c7a3afc257096646c238ad2ab0ff9182612b85b78396079a183c10b04e509f60c0817d060e09d413e881089b3095c0e581e889671c5426c85b704ae05f40bf84b30eda154c394860903121d7a3b6c4b30e2a095c0be817f103221ac0c481b11aa61dae0e38d5e8ebf07046af4715830205fc40984d90b6e195c42887150aa61ca612b817d02fe36246f580c9036232640cf880889b316dc0f28257102a23243948189109a1d5c43381b105aa1b7c0ce80c909b11d5e0c0817d02fe0b0415f868723f11ca60c0817f0e36204c433471f9aa6070c6c4471b84ae05f40bf81b105aa354a32bc18102fa1c7a2dbc6570b6d1c5642882d510811c4e0be817f0382316236fc17d02fe067c6a946c3830620b234fc25702fe0b540d88c688caf095c0e5863d896e07aa304c18102fe0b5440988088b6f230c2db818102fe0b54409886289b3133426a84d918fe0a5429b45b7902216dc45d86bb04ae06040be817f1026218c0d88d530312060c4248483106d16de12b81cb1fc909f613e907d1091156e94e929e89b305f43ab8c5a84af095c26c8810897b3d640e18e0684af12f412b81e309b2156c3fe456185de1e022adc4bd04ae05f42b4817f03ba05bc26c855b024603fc294455b84ae12f40be817f03c213642b481dd00c221dc0bd809f030202f436d872b0996230c356905710c64b1435392c7117d132e35192c8854b1ab42c64257897a16dc26582a50c7a05f426a8f870156095c2b080c9195e18240a78fe115b2156a31ec5b709b22222265c4d91112136445d84d9097a132c94942a582fa0a9431e80c9195d18f62db84bd054a158405582570d121a0426c84d51fc21994064900b0c1305f4661456182fa032462f42a58cae0a942b0863d04b115862b0817d0c1235ca31ec4d9087a21da304c17d252d0a9632b8561054a18222b0c17d0a3606ac6b942a582fa060462f907d00c212f426582a504fa1fe436f8844854b12f42b084cb030205fc72d8e231baa18f4152902710b9195e30484bd0ac21b0c0f8463d89b21ff22dbc4bd013216dc30486570c7a158434f86c38d8610f412c46c382fe0a6414f82930d86147476181c11c111b0e0c0884f08ba21a41688e2c8d3f0604266817d09aa3e2421e907d20aa14dc6b9869f09ba117234fc2810a3a214442082d51d8518f631e85b68caf13643fe84d9097a132c1e988948c7b136417485288c13136445d45b7813207c22d9cd7b03423a72294c183106d136625e84d90a51030e05180c28b0721f416a88548a533ed435e85288ac306040bf82bf058205a434482568a5314a487481f08abf40440f8455b8aaa155c4644529897a3e1c26cc0ab00f6095a265c0b70ae6095a25ec4bd03d212dc41044bd830205f425e871f103912f6265829f097a137440d44cb8996136440144dd830203fc174824689b3209c0bf828109b2209412c851d1bb6070c74e44d98d760c540c182e91035132e14c881b097b060c40144b3830205fc409449b853e0a642ec40c38d4e030a249c019011e42ea241c28d255d119e33f82df0629081e10382c688c315cc916443585da40921e6c4f700c90eee01984f3044d0ee616182bf06d3151c89b432580321acc29a8d9086470bcc35385e122fa10ca190c1cf03d10c7e25e91d0861b420449643098a0613ac0d0852285f306847dd42f599a21f7c94587b684b7006431c863d0a51077e05b80ad03cd056e14f81e882b31d9453e4105853e07c2052d24b1911028627b9006803322bc0508871003102863d181eb03be0c0c7ed40278d6e1acc0f6402185c20c5200cc01901321e540528865020a006424e80a10f2a20d4010802709b20b9c8238133037a077c3ff87bd0f0220e408bc5b7050a1822050c105014a218417380a080331e5400c411587c610d40ad8ffc820b045408284dd0996175418f8325022e3bec7a6840f082e3d6c0a5886e822f1e5408a82f51069006600c888a820b041408ac7951141041608b810509ba132c2ea832106460c9408a815904b612d434083c505f20ed478e840f1e410be600c92a91101096e00c8115063e0c8c3c54159822a029441a85b302b221b208ac835022a0c2424c825b05eb16cc462425b89ba132c2ea82f9022a0c2424c8117020a137426585d5082e0c3417a83e304b50c3619083b502963492184c4dd0996175400c8835111e221c2d982f907c60ee217cc021064a3d9a08ac019014a0c8c192811484b7) (ReplayFast.packedGroup 6 0x4ac04d80930f66120c17282e902e605dc07483ff80e200a20bbc69502ee12b425583fd07fe134426b801d03322d740ee81e690131ff4402c1730249200e4b68183125520060c1892c8ffb052424147fb890225ec0c18936890720045b187fb10061ff423e816d02a21a2c25482dd05b60b542418457090220144b789a3235a24c2241c68b0d0612a40b684ab12f626ec4d48483255e470c2ef82c29007200423e816d02a245745f548018ff611f40b6815122ba1c8c04c8683095220045b3880b1006284416e82db0c9a25bc40489b490171a0c25484ab144e0b7416d864d12f626ec404cc1904864aba401c4a9095e12044fe88f707a628ac4018bcf076a2ecc391847d0d2a1a0c2c683530761200e8d68afd038a304a400c4a9095a12ac257880113e246dc4f648018ff61c8c04c87fd012612a42558801140e23ac22b87e7100a200c324864d16f52016254816d08fa05443418b610c9a0b5416e82db17ce268c4b789b504860082400c7fd095212ac2408407082223c41e98a23100620041da872308fa1a54341858d07620d4c5db480388fa1a5425584af07221ee454191bc90032d843278be08ffb12a425684ab143e289c1f18a108ff711f434586830cd11c8e25487230ff6258423e816d0ac21ff23fdc4a90e461fea3ffcb611646052410d8a8e8ffb1c8c25484ab13aa277424089cc8ff7060c48e47f9845e30623fbc7f71562087453a47f7845e086c59a47e58da600aa3f1c01114751dbe2ca85971722469458f47238e461dbc1d2839f17951dbe5f0839717f91c8e25584af1fed12d625a88ea88cf0a5c2f684470c46143c8588f8c822b1f9439187e30ede04520fec28d08ce07f433e83148fe3022494747e787a628322e4c5d10b9213723efc4f3084e0e9c3248fd70f251106108820d04763f0a21fc211041a08cc7e14111887e044422047dd89f2185c56247d787a625fa3eac22f19d118ce31991e4825704ac3dec4b70f6d1eee00b880c8f6f005c40846bd8d7a42123d9c69f02451e8e27c85dc8f43016c809479f871e1514334479d830e417428780f68f3702d40144799851e43f23cac08f012a1a7a3c8c3d3119d10fe21f910f0bde08323c5c3ab1fc6131c7c040018002002c0794785a31a0cfa30ec0171015149e34786810c39149629384b90a4900ae015806a8cab3e9c618401980321952338c0190ce1057e00c815e89c70064271433780320cda09ec01902791e0600c90e48eff0064951477980324b02098c01902611dc600c92a48edb006492b476b803246723afc01919051d5e00c8aa68e53006490c456b803215aa392c0190fe11c7e00c912e8e37006485d471980323f4a38ac01920851c4e00c91088e23006485c4703803241fa37fc01920291b7e00c8fee8d8700644c7469f8032245a270c0191f2500a600c802889bb0064270413982723ed2151c6750f7106c62b387b881a306847ae4017801e095c0e580d103620c3c00b81e883631a7c068c0d104ae072c26e81e681a3095c0e5818102fa05fc36f907d0dfe079c0f5870301a2204c36140d184ae06240be817f054606c40c180d11aa20a0429a845c8e07060c41546ff8dbe1a7e03a869e8dbf095c0e5800f061e07a400b81e68d4713bc3f040d184ae05f40bf8189030603446ae81ab1aa11a7e0be817f197a070c34f819f035249ba34fc17d02fe319c0ce8c588b4f4984934451582d6211a06ac4eb01a9137614c84dc840f04dc10341578a2a055a185c5a706151a361498f0e8caf13ac980406f821201ba323c5e7158d18ae04082b4845b036c116403980722a42304c039171116de01c8a4c8b0700e45fa454f80722fc2294c03917f5136601c8bc889ab00e45f444c380722ffa259c039175d0f6601c8bec85d700640e58257211d09f62129270802f005c007814f0132433444488c30aae0bac37f872b04fa079443b427d801e0b24351827c85d7003c16482570392060c0d8883705ca218a155cd59033e31c20fac4ef0ab1034612b81b11059005e007922105de14a2007c257039605f40bf800f05560bac00b86ad0362354c0fa80d10312060c1ec81e683eb003c81f8810802f136417582ab001e095c0c0817d02fe1ac400b81b11aa637140c481f50a9d005e32b82eb0556095c266817d09aa05fc40381b1002e354a175c2eb025602640c0817f001e420c175886710b20aac2aa872885d706040bf800f2106488443142ab830205fc0079083207e0aac166886285570aac007903f10ed0aae00c82ab0132003c2db903f030205fc841825709be133401284db02fa13540f286b110c63fb47ef81b105a21a3441b82eb087a12cc12c84c30b064984389800f0d6206040bf908304ae219c40a82d1031220ec241884c8b6f095c0bf8609055602642db818102fe003c84188590aaa05fc0e08e0a8b6f06040bf800f210616dc12b817f10ce18260d890f28b6f003c81f82ab030205fc84181e510c60b3443b4583a5262222259c0ad1f550aae12b85b7001e04ac35682ab09660b442a7c711100912ce007812b0d5a0aac12b817d02fe12cc0c481b10ed512ce16883d98e22195c41542ab8c12003c09586ad030205fc84187110d8620220aec219198d054e01c8af882572bec12b40d182fe1db200bc1a11bd210f429b400f8d3e12cc12b81cb013207b4874887704ae)) (q (ReplayFast.packedGroup 6 0x2f82184c5a1161d030e0618bee82e705dc019814d1f89030e0b980c308622fac0bb915122ba46946008b2507c22a4a0b9c17307ce0c742e08177029a06842bb4173822e0d5c5d840c3a30e0fbc257811702e612a42568a1d00ea23b4184811700c212a425682750532030c4dc45c182ee0c9c34c840922a22faa257c14d095a11742e0896a87df053425484ad12ee05cc14e830981fe04920d2d12513b505de1848b9502ee1a645d4868309521a440d2909507cd06965c5811706ae05dc5c1869915860ed40b28b8682ef045c25484ad095e45443458b9102ca2e1c0bb8357170606942188b8b076a27b20d2c68b172905de3458177167e0f9c07b81a5172a1a0c34886230d4d05de8a8868b1722045c0a6811f172a2a1c0678a050062459c7dc86f502ee1a2c08b8b95023e2a1c502814d22a22e4406791670dc61d941ab84f90c2e2e0c1f7909b163d05de1f380f703421b3a0b2c04502c212ac2578a5c822f045c0b28309172905965f78a57029a0c9c1ae8339159a067c8b884ab095e0e4c1ca8b40822f05dc0b2870914ce1bb40a685fb0c2e0f9c08b870b21a200d41848a448ddb05cc93186ec8e1305cc091915d14a6102c07f8800822f0f9c08b80f682cb05dc0b286ed02e603fc09146ed829a117440085c1829a12a42568523889225da118c4c90a6d059614e85fb029a148c30b8535005a0c2434c816509ea08c43b785c10f9a1be40c2819f214e258a118c5fb0c2e14d40b284f5005a05348988fa10e72165c2ca87a50b8a08c4187867b038e0c8a118c14d046219ec16d89548cf72d9c8d28b1882cb05345d48577033e19ec56e8b7f02ca0c3c1908b108d33281434c8ba9156210248ae8c188d332814210840b177e2a1a291c5fb029a1a0c34883e70c361c2c3848117005a4342245c02d033e1bb21f0c4f309150ef68d28ae0861301143e7816083e700b48988fff00d505360228161029e053429181f3061208a48e9430987c207cc07b83e7034213ac1de84a9095a2d9c3918b6d006210343458b5b065e1cd4362830d06111a2e022914b02c107ce1f084f9029a148c30b81f321362ae408f8a748a4701140b08523147e08a40a58a348a471a2c291804502c21a6429ec14b0a791a661148b6c8a471a2c1f383e101ee069c38581f309d62af407587230d32148c3d38f9515d6094c0e38aa48d33069c25484ad06191a2e1f084f9029a185c0f98abd01d629b439181c716610f861f08b7f0cf7071c62344a180a2309a1f0c22b07c101ae0168047033e01aa1f0c22f0e450ef61f0915122ba0ef2241d1a516690536250814d16aa08bc3168a7a82db008c0df414d894207cc58a821302e61a442d0814d01ee061c1388f910416120c1568ae503862d420a6c80509f212840f98b150b42060402281610d321a2c0b9868302da1a440a68f9115a619ec13841f38432086c0f984a1008a0584391872714f614f496687f68e4f01140a681608e4718b454046a7895212b434ac30d127519ee3538a6c894319ec13a81730d2212840c382710d29128633d827502e603dc27c81250cf609d402281610d321a2c0b9868302da1a44250814d242e09bc13885a114da2b4c353c79d09ba119c0da82c48cf718b433d46958942049233dc223044a2ac2316c04502960582250c275008a05847c8814d17b5122e10f9182854f1c1c1534483890629ec1108a808907088c1148b3888b714341a8431b89ee088c18d4459a22e2eca22bd1af07210fee26790b087d300cc245432b806603d607a902b06550f5e21886c8877b12ac25687f7222e1fe454c43b789ea0874936436b895a12ac5919117179d0c8e25684ab1662445c609431b8652431c3a943058b2e1f62179c3d71f950aa63a984f7218e0ca20bbc173024d04b63f389e4822f061c8e040ed96462c941da8b20808b12a40bb811701da25bc0228117025a2f9c1178456825b045c076804508ae1c8c1c991ad2372471426b905f025a0aa40678afd0386304a154c03309ee0ca439e86eb01ea08bc4f981658386311a096cba917222e8c32489e8822f011422b9151022e104c2148bcf238a2e4208bc11708ae05dc3918099090612a42558a0714220b9c4d1862d025a0aa208bc483008a05dc16484a90c860fec8dc8be1038625bc57a91dd0ffd03b61f48456808b05dc25484ab10061fec22b880302ee1c8c04c8483095201140768983030624f2076c4a905da03064ab81831229011625480450e4e0b2434a84a902f6045c05183bd2182030435386db0e560c1411180ed12fd045e16484a9095612bc08b4045859212a425584af101205ec022811793e227f44b282e70446086c4d087610609011620f8695095212b425583bd008a284c4bd8a23022e1ee45124045876e0ed4051841f08260c6c34a84a9095a128422c845b06d601144bb87d7064603b63dc845c808b05ec17980310446060c07683050e5a1b740b280bd008a19ea404c4a90e4f23740c188ce85530b24475896f1422088c10d82e705da268c4da82a902f61c9c182480382ee200625487fd900225ba22bc1770ffa12ac404880b153220345478457100520368d68a7103862aaa405c80902ee1ff425484ad095646948a187f712dd20263fe84ad0956202c54c914310122ac2405c4071539202620e8a9c82ef20242418233051e1c8c0b687fd0132) (ReplayFast.packedGroup 6 0x704730476f9abe07046c4423f89ee0f943b78213046608fc2458d6919a60f846e14887819231da442c047033e49aa441c65b0ba90abe11982ae9103070c77c487f838631c243ec1c318d91d6634f802901ae0492033cce51b9637d41f08e1c800f0ed41ed87590ec61d2c36a800700cd21862a3814c8d170bf415b8860892b1a2c22e8289092921ee28585f890f31ab433248778a7a101412748758b5209222f8c223044a34c2137c5f104dd21ce2f890c290e305bc092486f9f66048a40dc4d716b9066e17d8fd1206a066a179c42d05e5152e2a584dc8697451c1a591408957051404a84ab103521b62548fe090d700f409448698a7a176a2ebc4f90a7a175a433c8391a91066e287819a8e5304043944865844a45c2410c68f0d02187a31cc2fd029a059431c434f90420d3a431ce1b22f63d12430c11710bf037c3c3485190a2147a316c1450b8218b4008809c90bb00041a8485b8b4a414a42cc37d1f55215610382f085631bfc0c942738d0e0ac4139485389d62ad2428c687056209ba389c1cb04ae051404a8712905720ac680484f86460662426c265029904465a28110909710a434d48498d3610b483b484781d200a231cc63909b9211624089ba8ccf44b433348438b4a21061de9052907f44748d5483b885a10ac78348398846109420f8f128be317d42f884dc906f072c12b830103660acc41ac69f022d20ce0e18c748a8b15140a6482d9f2e1882415c21b1c4d20a62fb8f0a904f183c30a814c904b19ec0744823880a177a410c2b3022d1c4e180869f0e2517fe41085ff1dbe180476845ff8bfe181476a48219cc6397c2fe8e5c903f02042f9481d801e1ab43b886648a2f145c44f438d81060e342678ff5030e2acc08b86c30335206e0cc87810d86045a40ac16902a1204e0a381168daf1b54015400987b61d6439f874b00121b5a2a6c54d07b52036216822f0aed202e731822f19f12026481835e8f431e8476348058d3e0fba401c4e912b1200608e85c08fff047408b47fb808e140c8cc47f98b8202723fbc781022d1fce06d80288fe3031c08b47e982d205bc07447e789c60e423b0c69f0249193e3b091628c9b193c3268f608faf13d401891108f9f299422547cd8d261a1430f47c38116021c25747a1845e342a3cec22f1da91e1e202820c872315141c8446f88de14523b7c61704820f9212dc2fd04b605323b0c66f222d1cb614f86b70c3d1c36386822f04363942393c72704460854677472799fa086c711413b82761c8e09b80288e1f0464027870e8ce30bfc085811688cf0a5c2f686ab0e0a187c29685330ce205e42b684668e333f0c91147138156045a0fec2df03f91c3e09585c10e350ca627b83288e170bac0ee4709839e11ea37fc05900aa045a376c0e70b562b8a027c04f009a0cfa35ac4f7160d087e10f8fae8d4f11144a090648d371a6c3538d3b084e3462353c40f0822348a34dd2491a911a6604481168d2317b486a843c844f13d410d8031229a089c48d87cc8d1709dc47c845d04fe23ea000c0010f411a0e00087f08cf7000496e462d80021c3a23cc00108f10066000801884cf0004133434f80020d3a1e1c001078518960008bf68263000409845c1800248aa2d2c00125b114f600092ce833700040cd451f80024b8a257c0011f9912b60008c0e8957000461f44a980024592241c001206111660008624880b00042d243ef8002448a1f3c0010e310ef6000912886e70004389436d8002437a1b5c0010f850cfe0008fe88647000482e431d80021fa20fcc001201d05e600086fe82ef00047db417380021fca0b2c0011f7d05860008fb081af000406b414d80021a6a08bc00102f103de00092d9080903d61e4910081db0ed40248e9107b5030e35a8786808b0e849428328800300040618177022e059402283570c5a2a3c5458395076a4734399873f0e9646d48bd8a6b14e2014406240458002011429e8160800305940bb80c300020e8c1ca8be0800305340bb80330002033c20b80f4800303b408b800106ae05dc01980c3064e053407b81f909de406c399874b02ca05cc8a88bb3179e0ed429d8373001a12bc502907482e705940bb8033018607e480d873301da03dc5f38c1902e6120a0fcc0ed063a311a0b9c0cd018603b408b800106ae2f1c1da814d0e7e1c1c3a591b500122b740b981f8863b45446094009898212fc004417384a6403207bc0c302ee0e8c1ca8165188e45445e740ed818605dc07b80ed072a05941b6836a81db03b41b6832281db05dc2798033085a0cbc399874b022e00041ab80f702e60db40b280c3095a12ac1b5917b01da0ed422c417382ee0f8407b817709e600cc216832f0e721e94399874b0e7e045c00083570186053418e91ad06d614ec1de85c3097e05cc1da800986e6002419f43bd81ee01140b0864b029e19ea1b6c3e102ed03de0bb84f301ed0c761de8afc8003059400040f7829a321a000c0c302ee00cc1f383ef234e1cd436284e90e1600045f0857b0a3e0c7407b8be70bfa2f4a18ec3e7034212a2000c3e7095200040d0831c8003030c0bb803307ce0fbc8d3873d0dd61ccc39f870b029a46d41b683b500020cfa1f7c17701860e8c1f744af98564544603417382ee1cf43758173176646941f08b20895305340bb87530dee1cec01980c3203645c41f7c39502ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31dc1af81c1193208fc655874d072e053c660404989d6025a003c04301921a140f18575000e063c43e80bb038613c40e3802d1bf237840ab8d57028a1fc408582b0800f15d402181e3239e1a1435c80c9031e031c05d80ad071608fc0328049038613c404b8dff1c120e64003406587160b2443f8065106508fe1d581451fc61fc426d879480cb1404272803f038600241d5838d0da231641d2823e80130c6463780650a760e64004438b854e0e260e184f1038e025c6f442a78386071c634427f83863822136c16704c60ac2133c61d002e205c90b827f100d08fe0d0891c831f4554040817f018e0d7c01f8804812f00b404b4173832a099c1364157834e1fea056c043015904fe26284d10ba902b603a835e812f06b4827406d90d61db2034c1c11931010e29a804280cb31bc1da8c6c808701a41ab835302ae02ec03288910085019617d82ff156628c452f83cd042609dc1508b4c808701a425b835706a6055c04b8345008622646514043896e1edc0ab806906ae025c09f81e3008611ec056834900ca32f40cf876f105e08fa032c06d0176055c0348357096e025c1a284f7027e05cc1d081e3008611ec0c7804700ca463c10986951ee2052c2fb902d0a99063e25b86951b6d05ce66186951ea504fe034835703c6010c23d806d02ae32c444383a1038203de660814f1931025e03683930086020c03483570a6214ac1c48fe30716031c24184d709b622340c78167002205ca036c06906ae0d4c0ab8575017601b404b80f680db0ecc09f889307b61d8c3ad86d50e6a47346ca819f008e01b209fccb10e42328a07bc4b70f6e02ec0ab806906a60d5c0f1804308f615d41ef80f7028a225207bc6cd1961010e034835302ae010c07b8a3117ba0e545fc40f780d2141c063852b01ee007c00781451f3a0d4207bc0f702ae01a41a98043027e3be47778df5072e0704788814f1d5904fe0ab80690a0e04fc04a84e0827f14fc1ca878a81ef141c388404380d20d5c1a981570176010c04bcab31462215c52f4043896e1edc05d815700d20d4c4478507112e010c3ae88948087025c04880bb02ae01a41a9858b0b12031c0f184b70a6214ac0bf913722aa135c31c888d026e04fc15b802900860d3407b887b04a60a9c44ccd951e16067c34a42a789ee473442b91d50e6635a46d78183054d225e05d815700d20d4c1ab888f0a0e14ac38888950f761384008803d22760d4244ac89503821dbc42b8eac89c314ac0a2885d028a1fc404784e0912b37d442b8d5e91273be466191df1b4d1c462c5858903c601a41ab85310a5605fc8aa86390e222232447c06906ae055c65880bb0aea0d4c366c6cd1945215e27b9172831f063c09a87f08f1738040e08ebc8a9b3b4c708453fa1de382a034c069072614c48af885681db1f5c697406983c601a40c390411566016437f80c90282048a034c857239e1e2c29585310192215c01f888f02ae15d405d853f0a9a03b4449819f00d1224e6cd8d9f0e9b0ed41ed874d22f501a605d857502ae0324295853110ae00fc447853f0a9a494c01680688a9b055c064852b0a62215c01f888f096e382c0e087b70a9a3b1229fc53f196122460f191e2871b05f41d5838c82af055c0c38ab303c642d482080590fc31fc4388c1412071153604781490e210ace1cc854c82af055c01f853105660e4c7d146d198d2053c63942b3838e070c0ab84b706a6473c1ac803f0a6214ac2ba80bb0566223c3f088910f6e1b42448c78b1aa637842a68de28da3055c1ac803f011e1b423f0c7e11ab10ace0e381c302ae0d4c1ac803f03c614c4295857501760acc4478c6d18b215347c08c6e911f162c2c481e302fe456c040913722aa135c31c818f0fe248d439142b38b16162443f8c8f149605fc040913722aa135c15986390fe2063e270818e905f042c0b9475d80c2023c04a86d182921eca1efc0830a6214ac3f3888e831f1b0c43d4157831e055c0e181c707be0e941d18df1029e377a1efc1c3031e055c2ba80bb105e355406491f118d6067c023806980d21b443ae83de905f055c2ba80bb0d9b4b4c8e6454da36a0ed42a6418f82ae078c23d81c7031e0e941d183991dd6053c751418f838e13c40ab915b03c6455423d80c90a0e44dc2a385750176063c1ae84b70906223415982b70d9a221492e819f1c56086c48e8d0502960ec2366c0bb1afe4b4c3c1418f838e055c8ad81e322aa11ec0648507226e151c2ba835d090622340c782b3239a322a0c7c0bb25a5055e05d8157019221fc0e181c71bde35646f2925d033e011c109922f074e381c0a5902d19be08bc706415783c6455423d91370a0e03242a384d722b602ec27881c702ae32a40168483112249740cf8213031e011c03486d50e7a1b3475282b311191b36417918f1e5610848768f32831f366403486cd0daa1cfc7ca873d031e3b8c4178f1a831f141417b818f085e094c43d48919b1a0e746ce4157838e078c23d8507226e151c8aa915b06ba12dc44881570fc3067c04c891c82af456c0f19155226e151c23d8507038e22446c187e10566120c02181570fe1224664782b3111f120c446c7f10002055a3f0c4f101761f846c640ed805a357c6fd8e01033e03b229fc88718ca329c65580798a7e01e2445c4ef084e192494d407980f20ed47cf91b48e431c848e648899bba) (ReplayFast.packedGroup 6 0x15362a681c70386379a366c0b703b903662ba8c851aea497c01680d91d2613ac5848503219d036606c8e951d02494437786f70e7e1cec80d8e6b06a63e0473a91b51cf507f60e7836f03ce07f40dd86cd037122f60ee81e69177020c1c8436f839e0dba0d1c09903460a9a45ccb43039e405a45bd11d03d522d621084231a0522ce27c8536818f079c0f880c703b922c62a1854702ed144e1e283c90a2522be06f8210915b478c1ae45c5a3da11122dfc5c5097616fa455c1e123c522a640785d8914f1aec01048a5901e07c2451c1b503cd2286040889f83a648a23d1cdd503863a1a17dd0ff18b505e6309860d02f214f43d141e985f607a22c0c5530b0122760e18ce091371adc35981f091331aec18a489781be083a44ac6b706291ee68f0891e8e470f5446e456b8ad60f120d9c2c1058606cc39143018f7207c2167c94f059e260a0f4c30103cf07a40f345e5843638aa269cf8509a6107c2f245f18be218da449d0450791224610d8e4285a7267416989be81a303446d3488f84564902446c3d52485110e22188e4910f13ac0d08503148d221629a885e90ff28ac47b83d313f921f67ab81a11b4521ee6d481a11ebd21ae77d821d1c6d219e66681a11a59217e0f3906d03e107a600381e88da30774288c5730a211a6e93d85108d2f051408b4693898a427206fc0df0d2d1a1634986850c45149e293869b08561b42425c63509511abe26284d10d5d11ae8cf84d708d511be237847881c748e42d0809781c6037c04b820a8a8b0e3c2a0c5410a89212642483d5079e235a424c8df07a2259a41dc97f25ce237241cc51f109d20ce2a38543104d20c61179156905f478c1ad45f58bea42c240ccf091a7e10b47bb481791ce27141e989d890231a1c33e861a84631344118479192721e4449348079daa343c2158ece88cf119c114821919e5119e718821b1a21066e85a819a84b71acc12d42ff85fe119a08ac48102291fee212883a8fe305c442f4713811e1c4a220c5a108811f860078794877710b41dd47dd8b422caa3ddc2370fb91ede01a91308f17118c1d484c7071e008c264840284cf061c133477981ca4baa3b1c1a71f351c7e90b871e8eaf003c3ab475d845208ac681474d80fa02e2374c74d07461ba23a6ce7f072a3a1a2f8c41b0be118de3a688390c6d1d6e670842d1c251d367838f0d0856346a390cccb1b2d152e003812b0a951a0e04286828e230a3c3f545f18842219a26dc5f1227d0a162d084da84df09bc0be826a85071c44390828505062482390c913050e26c2388c8fd0506254a368c41310963c12366c4cf00363faa34bc0e3022d040e47e8923120a243408189208c7303ec092461d921224f447f893b0206243a101c203057d15be8018d0f043638ba2b2c4d70a8e21ec0a6454b8e06152a2b1c77f10f1149e83b8849210e1a6a23cc3bd08f1141e3bf81f889c3360c0cf8c8e89b7167c07444ab8dfe3faa24ac53109b90f7e29e90ec85070a0c144845c87b718d443c43cd8b8e1734381858c871b31840d68830871706a40ce8c5c87130e240d581a9192d0e2672f81ad18fd07960f281ab033a361a1afcc4d033e3322080c10101f600a2191c53505450ace939858c84ef4024640426d8d6616342b185650b92149a133cab30645059626784d70bf2059211fc6b30b12184412d41e59ada068472f41e388020bd20c7cd6f034239b20b9c1ab033a37020abc569250d03de3bc825a812f0bf408b404384ee1252003c04301ee0324003800f012e00fc047869f0fc1044e0e381c31bd1016e356858d0d12318a003c04301ee03240f1800723c6016c4de8097007e023c0a2814f0fe24334408869e812f010c064836480b7032408981570086001c02d856f0b1a1ab404b4157808603dc06381451f39044e0a4812281ef1a1434b858c815b02040bf806c8133070c0e38d52812f1e5400b88190132155c3dd406980d231da024cdcf03863982004c67f1749001e02181e30aea001c2c685650192031c00480491e46329c90a8dfb0d2e02ec01684eb0382055c7598d9b02fa49cc00d80590955012602180c90012001c2c681e3242a158c8e78575017602b40c7811301ee01247ae8f4303821d341cb80971db903de6588cab03821d341cb80f6822702ec44380491c31002602180070b1a078c90a86970012044c93986ff0386071c0a28de08227010c003858d03c648540049295019221f42ba80bb09ca070c01681571aad002602180c9000e16340f19215018e15942b191cf0aea02ec004851324e6044c00d8173009205f434b84ab054d05ce2ba804303c6473c003858d0ac6032400492730036144c0899215018e1594419817d0d2e02ec25583888013485405d817309ca14041af818f009202ec43f81c3001105ce90a80bb04fe49340b9818f03860acc6ff418f87563f8a0b9d215249a20cc13f80bb038622146f94065806a140c0d08802800f473c02181e503c615d433f86850d660324003806502e6329c79180c7017600b427581571b3609b43f8818f1bf605140e08eb2831f0fbc8aa417380ca39dc1338ca71e46031c05d802d09d6055c6cd835f007e05cc6fd81c11d6605143f882b1011e1b0a0b9d13722aa133c0b940658176063c032835f009202ec7ae8e1903823b7411f8f430e9a0e5c04bc14f1ef501960c780bb1962)) (q (ReplayFast.packedGroup 6 0x116e22d835c91fb31340d68d1091f73b5476484191a1d1fa60ee87e90e1523e6067841322a523de36784eb219d23d63698b128a5f25bc4c1848112f503de29780f68c77446c3ae41b7815e06da2a1c2e30c75076e2a181da8fe706043f9434b89920d2a3c2c3190f0915962a1856481ef1acc07b404588360112479c42320e91e7e041879e9117263493c4667874e222a102c2750ccd06ce10281b291e3227c0b6412d825a23aa476c85906930d241e54755913e053216bc2d705a20b744cf42d381b647641698208877f0efc3aa485da09207c2108ca41208e08420b6c16d029907b605b81ec8eab40e41b0913b10b90b6616c8cb883b7076c3aa48e983b207b2405c4cf0bf1105620a92668ebb23943ae880a87ff01cc1ff48e7a47e3a2430086051ebd23961118221044a345241ec0df04111e7641e879c91c311244e7479d8f3a343a46fcebf1d8617f476345139206144a05ac3c923c602d246bc40d084a3b32467cd3d1ee610647b148cd81ca00a21e5c79b0795232e682822f1d5d232617e820890b300a43cd8858918f1e6c0af83c6866f0cdc88645a9841216a416248b191d623dc24088f0902f0ff417a40b5878e0f1405a9272879f0f3c40b42bb84be098415d8515022d22360c9904b21250f3e44688e9079e23ca447c87f0b6a28a23cdc0b10f352226659819f1b5121d606f83c2860f0c1c15045e38bc6262a430cd8d033e3272422c7a5076d19b612786af05e90b662458cce85a716a489042bb822e0aec44b42cf8cda07ba165c2cf05a60b6416589aa89ff13fc7e082a0859f0b3c4ab4803908a26fa3facca5033e365a3d0c5df041a041c09147238e46488a394d1d90fe2048a391cfc30fe91c6675881a11b01025e04b820c8dd3447448186cc8cdb1b34481866c8d5f1c648b1469b8d362582351c88f0f411a6e391897e8d334034481835a82431c6c09042b9828641ba0b6c547057205b41e1465585d6079a320c6bb03cd0966023850304b117260e587628b87155c2e145c5810a1a62291c1c319bd144685086f2895b0a1c13c89928957026c049869e8927036c312434d884e19241a644438d6610ee003885e879b1acc003812b07990b364df82cd1355024615c8090811b17a4046426d800e04ac13641a390ea068a1fccc55085a32fa1a6c34d0f250f9e32a8a0a86a3456c4308b5c8497101429e824a863f0cb418f8802869b3f9c0fa40c7818e247217dcdd11cdd012644481c7009109668288520810f021c05c42498b4a0ff20ddc8eb11da112447a41a384924614128419b888626ba093d10f0b89036622e852312dd031e1fc88ce815b1ba473792991ccd02462a3864080f7099c255406d88762102020c277001e0104814807b206a03647f9811702123fc4056806d096e3ed43408919018d01ee0f3903501b201047f98117021219c496a807b015a077202fc6b920d9010609481490082049c084812900be003c0484041825205247f980d9206a3e74020843d0d2a02b42a640c786c6424434d80c6814b1aec7c1405f82523fcc037805f01b2066c3108675207a052405288991179066e0948ff300de036402090351f3a05240bcc6950a9902ae086910f222a066202fc05f024e04a40a487e080bf02ac02f81290d4607c20b8c17f116217240bc40d982e2049a055c53500bd023634385e70a9501be0bf803d0102456c34f833e80bf3fcc02f80ab03ce07c403781270216043496a808d03ba142434d84fb06b9023602f80ab03e201bc04640ab80be096409481270212124c02f80ab03d6142427d8ff1024e0424288835c8157017c7e8812702124b540568ff303ba07ac0948259092502360f48ff307ce04a202fc05f0b123fcc05581e7011a077202fc05f039e066c0f340ab8b1609dc18a405f8156079c0e885890b1607a40948041206a3e347ce80f901fe017c34a80430f0e389406c405f83a214c42958007025616242c582fb0a7a042402f834d0aca1372055c5890b1607a47e88ff103c20c5417081ba814b04a481a8f8d01fe049c25686af23d9024624981f080833e34048804121fd024662d8041808202362878491024d01a61538068808304a404681e903ce010408480b3067d0106046812903ce005c0f48f8d06a214d40f881270156041c052804100520f9c04880c721522082052c08d1f1a0d44094853503ce07c40558cbd03d20294394827703451ca609481e703e202ac0f483e686a3023409481e703d20d4427d88c703e2142405583e7018d0d46046872902de0434463812903e2079c00b81e9014a0d4402148c78e5205bc046812903ce07a42c488c885f713e4295858b0b120bea394c08d03ce005c00c42fb8a7a13740db81010bb5023617d808c8d47052421e42fb887a09de0a48128836f06dc0ee408d811a3f4417d408d824e04240b78fd10252005c046827709f601043b680911f4509de96a81e9197a1ca4052c277197a02ec62f83e707460294351804724dd023609381091fa24b54094816f03d2231c0f5808d09f61424464c3e703b91ca61f381490345023646381eb002e3fc47e8812702124b540b7835d011a01b21a8c72906ba023628683510a220f2404681dc918f04a435d8149062906ee2b281ba916b22d467d84251ce123162bd8524918744743c848c189521372366c5730d9922fe7a981c31c09) (ReplayFast.packedGroup 6 0x74449742bf8c2a183c28a820d00ea04741f7813305fa0a7c03e82bf0c220b1c3448300857f04cc1c082be841b083428a829f023a0fbc49781d90f123f6a106c515023a0fbc14f820d102213fe890838183a2079a106c4af0266145403a8747053a0a7c5a284ff023a0fbc10683f50702169c1ad420d82660b9c82b864702a2083445ec49d1481145614e84af0e8e22f428a9056917b12bc0918107021242dc14f829d0e8e04cc48987dd12560b1c3448381033222f2495c6551226185414f81e703a61632489c29f00ea2f8c0f84655853e212a257c0f901fa12bc14f811b0caa0fba3b6c08503b606f40fc44af85fa04cc02084af01f203f403e837380ea04ac1b9876c85a704cc16982be919b0f140ed83c69193038c16348c38356063a41cc29f004120d61878040812f101404b413d827a100a3f2c75d08b91ebe0cc84d1115d19fe26e8715036d0656343867f04ce0652130c67f04c21e1a3a4c89903d51b5e2ca90188ac7003c2e78562869f40f433a883880b3073c062805500b20d3a367c6b320d90a260b789130ff200dc85b419b834a066c14480c68d8307c40f59011118518ae27a802d044a06a40c2426f851e4182015ce45005639541378d6b0342140c3158c7d00d61b543d78aff1cad18ae315803119ee01d4599870e8c5701d41378d6b0056395428181a109d6391401b8e570af614843d786f90d9e070c0e38213119a373471a814f0c560c3c0a2892f232633fc0e88671125500ae72b802b0292254a015ccf700561b0463e83591c7a108c72846c184de35ac0cf80470d820e4c36b92ef1c791b5e36086d7075e394a36bccf70056107c72846c1805633dc3608e410dae38f427d8fa300260054728841f081a394c2358e488daf09bc6b58047033e391497783a31cad1b061378d6b008e067c72286c11c7a0e5497746c184de35ac023819f19ee39141a98e3f236a1b5c3a4402b80561b0463e87e506a638f23f2c26f03e635aa360c357005709bc6b58e3f009633dc0158e570d8238a44648c7d033e257471e88350fca1bda41ace5709e2001c0958cf700622ccc0c2845f038624bc6e6803f028a07440408834919333dc72b8e3f09e200c4722826f1ad60d6471e832f0e661cfc8da8e410386071c6e68e35006e20de0418549226e425c41b81be8d8313c41378d6b1c7e012c0188e45033a2b0437b873b224e31f41ac88c8805738fc4aa8e3d12be38fc1ac8c7d025209bc6b5804b19ee00ac36086f112c613c472b496384de35ac0258cf70062061422f892f061e072c0f88c310176465a4afc26f1ad6067c1ac8c7c92ab33dc0188e4504de35ac27b832f0e661cfc8da8e4100ea255472b495d806213dc19787331f2a30c42bb81cb125e117a4adc19d158125560e181c703e2373471a854923cd23367148f8b0cae052467b48c9a03638f2137c26f039e256a31dc05102fa00dc064811f023a200446488cd022d09be13789551caa01d431d8cf708be257463e914503ce07ac149889892bb00c427581ad16122ad447ac8f50ded256e72b81c31b9918ee137895501f200f472a817d1666050407f86ff077200a403e85c10ce2046c72886210c7638a4302845c84df24bc02090b1228a24bc262810b04dd256603a81ea92ab395c820805500b22ccc34b8953838e38d2183c67f0d760c1a4a8c6ff25a9161e3cd85868d4319fc350494f8cba19642e784a90a6d230632e86590a7a230240bd1fb102d244631a91f291e31c2c0f5482584922092308c2b503b60532283c06d022d0aee6bb81ab122104c608c8130812f0aec04b425b800e04ac308850704b60bc2449c897041e008c132447988ca11e2425c07503e11f8649c86a51275116e22d83648fb706f40a6479785d209423aac2b50ea9142641085088f2b079c497880e8ed73be4773839f1de9198e1d387da8c671e5c68145f5829a098433d40e1a0a6416407081248be713744258b5c8a8f01d44874265809a02e2074c16901d10656132819488e31274335439191e217ca0dec547037909de696822f1ebd048640f813322a902a61d7866a814f11c47bd409584ba025a044c25f0112045a047c08f0761024620280910299023e31983910cc501d60f48075014e023c13b800e811f029c03a808f012a1e54090876b01520cfa053c075011e02542fa800f0fc21ecc053833e82c31c6c092414382860582389c97112ea15444af40a7814e02a438d90b68c7308c487645f58e2624ba135c1070c71071613585f5218505e60e281788a2b191c3d0438f80f23702045c08b071e1452380c8930dd1072638081c8857b145415e8350928b3b840e18dec926b47f41284933838637c2426cdd903863a6a238c1c31c2911b60e18e0c871f11c41c742b783ae2132044c089056e305444b4457856e20f21fdc19d1b250396072808b08da115a137d07d07f609ba488c9111aed24be18781e692570bc41508837102247222d4c5a90f4109fe13f8f5c922306746dd40e982de03a43cd42d185a20b7448848ada16a22b2491c771254d247e5a38261068d246e0e18dde8b4f3fec0f341c5937a169c0e292648223443c088491785b6432a464c12b108d1e1e4648786922700f43fc490f853207c2486c12f02a110fe21f849e92130f444b2490580e21eca423c781108d02f60bd904d0179240e47583d113c9))) (q (q (ReplayFast.packedGroup 6 0x1ae80d8d0a805f01ac68885c9238e1cd4362806111fa45c41098d130386336c0178075034e33240e7837703d615d418f85250c8617ec2da86fb0659172668981c319b601ac68884ef073a1554684870908f61724664406b9a260d7c035866286bf0184020406b80d6018403a8d1303d607c40e881cf03a60c4c664835f0be6084c24545f383d20c9c00780970be6194c22f85768be707a427c8617213e14f413d85f280d700bc0308d130b12162c685804120361cf436a81c319b601ac33fc1e91686073c00d81950fb50f7e0f483de88b311641a8406b80d63322331c1c319b5191e213832c8b8707a42e1463380ea3e9202cc1e900b1076e0f481db0fb5188e37a87a50dad11be117846e891713c424540158752005230ac1c7038233922cec59d24b1115610185a10f761f748d4865d0cb20534392886c8807118c5ab43d188aa100a185c30b05e909f61e8827d0856104c7b346118c6e1fec2f884291ee517ae4038425083e3b6a1c7cf251e8a386c1c78f5e8b8720047f64347a08a11ec1a3883e8b4f0ed429d87848b3b071c48d45238a4634ba100c4d1040206622cdc6df0cd111ae12e87dc802b1e2c7d18013002a11aa2b6c23b235111be01887d711ea454a20cc419073211bc0e3814f1d8511be20c8399073e3d5a20ccf2f00ea11ba0aac22f09da165420c81550eca1f142e1446f8bd600fc1cc83a51e7a0e4c0e181c7029e466c6f143c18dee00c4117859a82d705ac237434b89ae0d2a116c22d10450096012867e86930e8c331401f803e0d22130c1e90e1d013e0f4804e84071a3c130405580aa0f0209bc137040514ce03a919a836f15b40db433f83d20cfa18fc4e5063d06ce00781b289bf13f4434434b89be0d2a1a4c01106910d361d3834c80db05bc036417189f205c21bfc4dd06fe152a271d011109511b62368f6089a700b40188c50890313ac27b8ef687a704b443f8481116227c41e98a2287a309f4467432d9a9e134c69185a707a20cb462b84e3038e14cc0208d1519aa464c05d885689c7134c691859d1a9d069e02384ef034e4622269cd4f09c60f441968c5706a6134c69244e387a20cb402044d38386134c67343d189c60f4462b44e39a9a138c2998d4e8b4f34c41e886111a46353c1d185330b4d1846003861119ce00fc8cd8d4f0c2a0eac69483d118ae34c4874853309c635341a98d25119a0ed4493461587a2315c30a81a91a0518561e88c570c2a067c66a46159a9e185413a81e7038e18ca30ac1cf0c29134e55681c71a2a01644978cd50396067c61884d30df9185667386118386353a2f4c0752325169e2778c570f061cf436a806b19a914ce55681c3038e339c02c8d14891307e402043d18a66348c1aa8d251a8634c403a832d1a9a122468186210356181436088d10b4e079c88e8929076a0f44694892112760ea486645a7a02224ea244c5331a4634c41aa8075065a353455684890d8206842d38cd4891309d424481e10c6617a430a8cd48bd317a43d3873f0a66348c1aa8d251a6246d4694847b0382339a244c5e90f4e3e542998d2306aa34941968d4d03ce072c308848919a9184608e80710a66348c0f3803b00ea04ac55686108bd30cb46a685331a460d54698803b00ea04ac55685e9035606846818cd500a204742d3861503ce18460ea87f68b4f07ac0f885a7223a184230ac1e105264512308d011053220ea2f4c32d1a9a14cc69183551a4a34c403a84eb232a179e2ba86c08a67353c19381c71a2a070c6738081029e00dc03a809d0a660ec22d3c21303d607c40ea81d7061e0c4c04b845e8b3b0e8c69843958e92079a196c3591a4613dc01a8d3106ae34942ce8d29072a0ed419687330e7e1d2c8da917b19aa305c673459d9a9e14ce01b81c3038e339c41b8d148a0700dc1b844e39a6233540d385031a9e2bfc3d684d38da601aa257c50311ed11de0a5866a87ff0fc418a88990d0223c21f8c1f103ce15a40ee431d88aa488a180c11108010b5e2d38124857f19540ba41ed85ae07b41f8420d80ea04ac0a8903900fe04bc1ff41ed85aa0b6c4a6417580ea04ac092812900e61a7c08681750d0a40f431086750e8e009c0f881eb0d6e1c04311853d063a17a453b84fd0cfd05d603a812b03da185c092812900e61a7c950835706b214b43a391ed020e04240b3861302ea14cc255815f118e0f3c0f881eb101e2254957867f029e038c2cf859d08ee2ddc393852f09a61c4c7ac41ed80ea07b4082812883db05d429685330e8e40340f6807502561f3403880730eb23f6c39685e70cfe07aa0f6c075025601cc0388781023a2b5408b417580ea21c414f81ed02d205d485b836b00ea04ac03980270e8e21c414e829f041a00a40b78357128218642968533017207640fc84e31049083605781ee804f12bc1068027024a0a7c07bc5351095009e10684af00ea04ac0138129047e12bc01386550251009e308820d095e05bc15f8747026601d408e900d0fa2208407b82c703ba009c3f840f7857e04743e8830105c220841068075025607c445180f6860301d409583012241184615f84af05ca0a7412842bf841a12bc30b81290c2620e429a8fda841b12bc3a3820d0c4240f4092816f057e169e094851580ea04ac180c0370956466a15fc13312622322106c1330a2a04741f7820d057e204416382c305fb) (ReplayFast.packedGroup 6 0x1d409580dd007a000c03e802900ae12ca061c0c302ce0cfa061c0770b3e0bfc82c4005806a001426a400b894a468c3db4005894a102422684a3094a1dd43bd87650e720cc41f54003800a002c30483d90a5213bc00184d9075a153c20d80c2800b14a4002800b0c12000c35f84d8800b002c00280770c120f6426a85b709de000c2cf82a309b21cfc399878323760e9c01c8a390a9d000e25384a509de0e740d280030e960cf439991ee801700fc03b84fd02aa0d642c1800b22dd055601f807709fa16dc151800b9f2e3e043a185290726055426c400587b20014203840d068200e2002c0050c12002c3b4874f00ee452c2a784fd094e3e042948c2109b1002e25384a3094a0fb41f5800b097e0d0c3a2877b0a79001625384a3094a0f64204833b07da0fac002818e8677129c25287670f521d0439c833b067a12e450443418296153a198c4bb065d063e00584bb0dce0cf2069cf990b32034c1a041558e9e4bea0a9c08301020f72061c4a7094a11343ba877b0e7e1ce41ca4077898601dc06183fd084a0f62061c0770a52130c0a98609018613541d784a302aa12b2061c07702a618241d7803f094e128c25280151f46133406189e5140e280c1fb85868187054c3048077075e00fc7d184fb0b06130c25384a5031e2784061877d07b1063e7e48139031d054e03b84c30a5213b42518035089613540a983310e661d2c0d284d9075a123a0a9c44b09aa0e4c1ce84d90806070c0a9444b806a128c557815582aa0ff60a5803880ef130c294854f0c5a01dc30483a715b61e3439c832880ef153c316852909860f64324807709f60ff42c14077807e3e8c7c0839300ee13621fec3fd0966112c1aa85b6889717f425281ad08961dec3bb87ab0f8e16ea316c4c3083a0f6229ec4a5089912b625384a51382273409c89c8891f118c4e543fd894a17f43e7916e87bb2bb41ee8b84872b282419e42a3894e129497c41a5873a4bea0c7c48f07f902c60b0827500ea04ac0c7828100460d5c05882a303d614d42c4858b0f2a06940f382e105d2101429e907d04c2053c3168289021a08b429384ad12dd0a8e03a82750729063e13a8959031e09e644c81e6831f069413a827908aa063c1d38287829e0aea13cc95903ce1aec03a8f8305d20584151862d0216258413c828713210a8e4ac827505450a0603980710e361d820d2c0750c7a0d64369807506aa09d405883cf00124ad43f581a503360a1c140889905d2258448488d2816302c47ec81ea8edb1b5c2ec4759805e235c47d45eb8bd600ba3aac69107e11d1e20c8f5c8e5b4a9c67f472580ea2902389c13305c2054200dd02f02450046008801b12091c3e03a812300e617b2382c29d02e9157e25b884a82c301d425b855e816301d4095816f009a02c40b046ff80ea3f9237ec4930a3d1bde31c85890daf18e436ac6ad07bd104615685f484fb104413e8d350659087610e832d043600aa10ec21d0fa9104613e88cf065a104469943fb8da635ca0c7c18f11860fea369c19d0356369222ac19d035636fa0f4c1e908a91b060f487fe8d2f07a4457469183d21eba1b9c1e906e51a160f488008d0707a43e1450783d2141a144c1e9051118b60f4862c88f307a423c468183d2230233dc1e9129d0d3e0f4834e84b707a412d466383d2224a31dc1e90c75191e0f48754872307a41c845f583d217d2044c1e90111025e0f4809688af07a422b42b783d20ada312c1e9107918660f48874849307a412445f383d2204a2f6c1e90ff1092e0f4824a80db07a403644df83d2137a2efc1e910b5175e0f4889682e307a40b8454583d2151206fc1e901bd17260f488328b8b07a442045c183d21a5a2a0c1e90a8115960f485648b4b07a443b453d83d2175a28fc1e9109d12a60f48826856307a4158449383d21bfa000c1e9000112260f48682890707a433d43c383d20f0a202c1e90c490ef60f485a486d707a429e42ff83d23e7215cc1e909510a560f4848284e707a4202426783d20ef212fc1e906d505de0f4817681af07a406b414d83d2053208bc1e9022d08fe0eb9286845b07a442141f98852191a0edc2250659041603a81050e0901ee03d843d03b501ee0fc823f00f61adc085908b052e1a24116874680f707a435b8447052e147c13381d721620ae403d423f804e07e403a812b05fe0bc2116c1e910a2124a0fcc69103b506460c881e683b717b414b92b5109505b60f485c0828707a424440db83d20bf40a1409183d2036c11a820303b61864116867f02da07e4249809104be09ca116c1db03a608fa048c1e90c3208d40fc84930c6a07a411a80db040608b4249891f0121076e11a80db0406076c11a85c906260a820edc1e904be02242e2909703a2076c2c5827a847f07a411a817f03ce1db414a8075107a08fc0f545c98bbe08b42c482308b6b07a40a289508a4b1a7c1cdc1e90fed0066085801886931084211832c868f0d24798839b1eb101ae88e847b119900be0178d0500d60d1a1b8c3ab06e10d1e689802f1a0a01d40e18cdb007e466a035c3af041900be689802f189a01ac02881c3018a336a0d3c3a30a4901ae66481a71a0e1414025806b0e661cfc17b842f1a1646d46848d0f07ae34342008d1303860d1c66d406b806a01ac68941a79a16332468983a3034e3444292c57b00c9069e01783571899)) (q (ReplayFast.packedGroup 6 0x1d4095437f8f7a0dfa24cc2730e51123e345861888ab11542d944798d1211e21edc4f90d0104c60958130838b042c0e24217865a00ac10b821c82fb05f426883db0331103e2478d451a3e103c69b448f9e0210a43c743db89ae168443942018bb208042ea43cf8d2e093a1e5c16112750e4635885430c6219921b1d057000e02e41ed43438c8e0e42141c4b7008224741418343091e0d64004910d04e23d440d583f6850712dc1a18007068e066e1b1891d06aa123c1e78009221a09c4247803b06aa002409583f70ab608fc2c686bb03362624141912b07950f3e1e78355116d125645b83ce891f0d1c247803b1059123e31090a90251121601180810e150dce29f81c721e9063e0f886b105da43648318815031e0772049c3f708460d02027c0930ec2050407c8372801f00dc0a4804f001d11de295849488eb22d41fb446f905217dc69084251e3100162c4800482031a0c080445189fa16840bb444d80ea20ea159d041056505c60a6903d02e2187a225c90313990ff62b4856724010f1e0a2825e85a312640a8426185a211444a2423580ea1d220f2c25d0899035e03a81eb03ce0c4c7c1405b80ea098402d400f801e02040a087f30052207c0e880d683673e940f2405b80b60d640d984fd1f8e0832074c56b078e167c2d080e883670944225405b80b610f4425843d06b2110a02dc16100e208d402d83590076047c12784fd07fa06cc137823f054a04fa0d9c29903ce047c1278569054a45a42ea8a830fd24a9c0d98489037d0ff62a3805a846b016c147821306b200ec0078235046e00bc03883fd0eb211bc7648ed11daa033c2739153089a3612237c35906aa00ec02d828f00e20ff456f8695001e08dc11a8759089a1c649408a0f140617f42188eca889b01c40c981d50d8204ec34843fd801e1abc07384890051016e0b0811f023a0d5422684fd0d4e426c02d84770add016e22684fd06aa047435385d900ea0d6406c8ebf00b60ff441d444d823e0d5403a8359007611bc46f8485089a0024886820d01b211d2242c45f0f3a044423bc1830d2911d62a683af233511be22e845f06021d64507444d8d3625bc1998fc70bd5112e2ff86210fc90dee1bd856a885708bc20dc649085625d2206c6230fad102601782231c3d101e11d85a1025e177211ec42504790e2e02e8c2686d313d41128601229e18aa0a1c38b035209d41c4840700d2073c1b4921506ee050c13d440783520e2c13a8069039e09e2071c24b10e2038a09dc07100e604ea0f9c1f31b15100e18981f087fb44744ac43f786be321474a8075025600dc0e18dd70102071c72e81490ec10b6e03a8370859b0b6c166400b8426002c3ae43ed80ea0f3a1f5c93d090a24b2115c22904560cb21eec23923b10eee03a83ba87b3338c0e18d4687770d6409584fb22be03fc03b4371807e0dc21cecec50c923b021cac32d06921ad21a8c19d1aca363466683bb1b510d1e1ac804086830d0466c808102fe34040e38cf906be312c01b814504be21c4292434386aa01021a0c1c31a010cfe8c08c30867b0ab45ae808109ae06942eb433b86921d6a198cf590c963d6a18ac19d1b410a8e2a9891684e3273447089da82e705cc6be8e9e84d309a482d8c9f084632d2134cc4f18aa1024629424b82162bba11ec4e7035a11ba107c5c505e9082e03e805683ff13c43eb86490a21076e11181da83f30d1c3b541d98daa17620dcc4f324e9068e0d18129103a1d5c0dc850b0d5a092c82484f9001e01cc0388029004b00940f341b98eae06e20d1c1d90d4221e41ed8711034507662b18757001e13e42e581b921b21a04285823d20fa17e400780410d0e0d5c0388adf02021de433b850683731ab400787710299022611b808901c5026604c876e825f01d405c410f8b4208ec2ed40b98b4204bc176865b05de197c1738ad3041e082c011801d021e170405c85f510e102e60ec80b911d106960e881b8825f168402685d3034a083c0978ad3117a054205cc567017106960999047009a174c26390970ce2038a0c8c01d078501362d081f90d5a0134488819122b208dc0d24191809a07e4356891115a641a42d0818121b2166c15181050bb608dc0c88270809b16840c081f90e061ab408286592136176c0a6831504d207fc2f9816d0082013401b8028862b1274020803723360842151c1050d62426c18a41f9820a426c452416780ea2172082c5c70b9a04140fc816682ef001c095870282cf0414176865b02ee1aac2e781670012212a0fcc7950396095c38a411b83a6487a082c105001e046c0a0880f0082097c09881e682370afc29a83cc820b183c30b83cd0209046608d81190081069607f82ef21b241a440a86a920d605b434b80370e3e0144138418f92220d42001c0030c1505de32f865b0299059e0bb83de82ab403443741538926066206ec10b0735034e0a48476818717c431b861103f234f203fc67d0d5a472a03bc4ab0245015e08d833e80730c3c21e400b812e117a002c4f906d61372001c3d900060014211800a800b18240018077094a452c27e803f0a9e107c22687751f463e043a583930a524bec26c40038072001400180750256015c0a080010e35015e03b807d010601fc33882ff1f22438402b914b02a62e3c0698b1c80af128c25284750962284a001c0030965001600280390186) (ReplayFast.packedGroup 6 0x4512072c11704ce04f2043c1351d42047c7bc80e506b23d8478c8087072a370c250802a81cb04d4750807100ea04ac0728f191ec2021c6e181e5018a38740e0863b00b6075449740e582123dfc09a8ea1023e0cb47bc807502560e542fb802b01ca07946e14135800209d409a8f7f0356046209ac07103b60cb41ab83591ef211bc0508f190d8e23cc35a8c87033a032c0158f6f1b8616ac0559052810f01d4095811d023e01c40398f79065a021c0508f1908de0e543db802b0e661cfc0728f7f06ae3c9c0b683d70052039c7b740e58f6e1cd4362811f034215dc12a82290e6215d456440879ef201d41aa83591e4e3dfc08481a1010e1e9c2f38254810f1cfc7ca8a0b0d9246d41eb8c31076610bc7a38f6f0396039404381168233081431083ca821313c46bc40fd866a0d2c83940c1843a089410b409988fa026406082ed013d030604c903f125a026481f847d08fe24dc03a83932406242c09a800102a2020c3ca8fed08c207c4392913b0d5a177a04cc09907d601d423e90cd03e102661c183ea80c7058448a80c1000201d4095809900c6048c85b913b00363eb408484ab00261a7c8cd808300f2116c24382ce80c702640b08063051e060c4ab406380ea026408e80370bda1a140b080c1000204ac15080710022018c1cd8029029e0ebc4df89b5070204dc2a6859d133a108c16a802e813303040b08001024a042c44580410a2a02640008011029e012207cc07502561a7c03882650735030603a884b0d662212053c10519fe1dfc396409f8002083204cc161018102361ce8ec680f3058414780750022053c1d78fc92296093c5208211087d019e008801300c6053c135879902c201d409582d704a2091c0278441093d018e00880130f3201d4824849d03ce07c43878289233615a4356811d208e1864927405784d621c403a82e905ae0ffa008c09900ea04ac00880130f021d44354879900c616b404680630132018403a812b002600443c085610ea21aa40b08213024a0e6c2f6816d04ea0a741c980290196019c1d8835906aa015c0f3808503aa027c70b8f591e7e36f403c8f1e813f027c0f8885f254e1a7480e88b1017a200c4da405786aa0d64092827500c2058403a805703ce07c4042885f016e4a9c34e901d014e192425688b080af04940b0807501f2079c0f8808503aa002422280fd0232015c21283d8823306840e18d5a81fb1a54429889c81f3027c13a8061141e48ec07c40678022004c03a812b02da00a40658125013217b41c9839b013e1e04612829d04ea018c2d680610ac21d44354816106e2411406180670a36217c34e80f9936a02f447540678b5a030c04f8161042601d40f880f900ce070c6a5858b141e26d425a923b0179019e2d68cd719c633740338597006a1f7a07cc16100ea0bcc07890330f9603e40e18933060a371a07ccf151e2238ec2c583b7136a12d432280bc80c7026403a812b002600443c087510d52084c07c8063065a03f41cd85ed02da0e4c01480cb010a04641b880c306563c6408dc1c31bed04661c9832d0232030c1ac835503ce07541c74119872603c4371874b07620d641aa8f251e8a3d7c1da886281fb03e4031809900ea04ac00880130f021d443548799011b05bc08e85150eaa0932031c20d013201d4095801300221e042b087510f3205841098063048205bc083810d0a2a12ac0af8119011a222c1a083f701e21b943bb80fd00ea0b24445812b02be090408d845281fb03f474c411b84e248ec03081bb02360e841cb8e6506b239f208dc0bf0db21b6c3e9872b0c0e4aac2f1408d82ea4ad42e8808c82332d4c7cb840f01fb16d41f840f981fa03e207fc605079503f603a812b002608340318011013214540b782410a361e042b087510f3207c41f8826d027e066207cc51b013201d4095801300221e043a886a904260cb407c869f00521d841cd80cb184a00ac07e808509d6079c0ea8ab5038606846b040fd9efa3de420f81e703aa0be46e140f98d521e640b0816d00fa1a14041810d049a193c348827d02e624b204cc7990252026403a812b002600443d980810f0242dc3a883f0802700443cc807500e644ec85b81290532004c354803f0fda0fc408d90451f56116a04cc15521fd004e0398129053244ec4a39039216e004c008879900ea053c01f87ed01f204ac0f381f107e202641c381b508ee0d9204cc1bf01322a0c12740f983ce07c41f88569034a1ab40df84590b4a202a008c07502560042069c00100ea0bbc0c786ad0eae158486c8815057a0fc204cc81b0d2d015e20e8649142100060a4811901f203f40a0811705d608d402b84b301fe01d4187831301320a7c08f80f901fa04ac0b482eb0f36052c069874d20c6000436b84df06c10266259831305260a7c187811f01fe03e407e816100ae0bac0b482b10416026416983b904060d0a04cd155013201a4130819f11fd09868aa8069013217640cf826089730c1c83644b381f203f40f382eb00ad08d611a81e6870b0e1424f4205a25a08141fb44ad937e27f405180bc88b31ab422c44a78cce13043ef44a581fe1c12242c0eb0c210a2603a828888f319f423c408b8a82022a0b5c16902d50d2e2f7834a86c7004c24241a585ce0d8a042c0850349115e27e920c803f05a422b401d803a007a1fec00707f901b62d1806c8947)))) (q (q (q (ReplayFast.packedGroup 6 0x36c779813f1cce050405d884b061e064a05dc155017505060128efb110237bc117886b0122345a05dc0bb1de605841ab8141221e03620aac0251df6036c779813f1cce0a3c0a0c155017616244408def0b16009477d80db1de604fc733867f1b1a15d42448ef909ea0d5c0a08ee30a72159418c804b0a0a10bc17b87430e821ed437085af0ab20e4c2e14155817616244408def0b16009477d80db1de604fc733867f1b1a122427a845d051e0d5c7718319009614140a085390aca10bc17b87410dc2165c2ca8e371de2170c88f9222828305fc84b815f037d04fe4408def044a18040ce845d03fa363206dc3cb004a3bec06d8e670c023bca06dc0bb1df2064c4408def09123bcc0128efb09ea036c18782fd056a345c07d884b0d821f5c11783c122a60a5477880cd0b460abc71b40bb9df2009477d88811bde02ec267850d0a1e3b8c6c68861028204fc0e58e671862071c7ca8ea50dde036c3eb8d168177327477c80251df622046f780bb02aa363402081c71d4a036c68b822f091505562c58589110237bc0e780590cfe09e205dc8811bde14dc26388b910c2327429b84c71df205544408def117236340238025038e3a945ae80db23260ab405d829124b5055629b84c70282072c64e88811bde22e46c6804709923be40128efb09ea399c112862b1de61bbc37a86011f2a1e9438b828b163606341298e37097e0da42de80fb0c960f747524141910244dc6f7413f9b1a327431586ef1f2a22046f7833f1dc50406111821519e903ee38e81731df6109468b40d785220d2438640ad810602b2069c03f013900960128005068d009601280d3027e412437b402581a6009403a80050282035c0aa80fb0202068c0f8410180ea04ac2e5800509f2143c83d86df115a073c020854b00e204020aac0d30dee050206bc025048a050432f865b0572034c06b88b28283034c09fc075025604fa069c0050a5a14d4309860d00ea07ac03d81d302e1009600280250a6a0502012c005025201cc0388075025613e409f80d302aa162c2c4852b06d6076482480250501055603a812b027e217431c40d380ea04ac00288710a1e12441cd40058c2e001403a8231121e43b2002c00500ea04ac0da4005800a0a3c121806d00ea04ac3af815503ce034c24e83db00261c3c0db869e800b185c2958075025643e400241b58c2e04fe27c813f1506001429b41a98c2a00ba0ccc55d03310696041854483331a942c24193838e3a920c7c28d079d060614f814082f30584506417386921c720b6cef71b1a46cc64e415f82761b02085c06d03cd00162c5800481e310143658023056a0fc2077c9cd01de40444d640ef80ea0c0c4e684b703e103ae1e481e681af16241ef4077913e1632036c4b703c20c3c35d829905260a7c03a806d00ee1f8c52080012276064c06b80eb0b120f7c3c385df0142117c16c896e81d701d414f830f096e01b403b80012276078414987e303260d9406bd161007e466c0bc4077800201b403a812b00ed01b60f0830f00ea04ac08f811d00e201cc1cd816d0e1e08340148265075a0ff406b8357078900ae01986eb0df203c459b80ef021610b42118417019601b401580eb1c8e392c5a9867908ca057c028823f02e60fdc7ea916b201a39320b9c4a90a2e0534727865d038e241c717415f8dd603c42168033166e01b401584230216392c37c8d6709ee1d4c4ad81a107ee39349668e2f038e393a075c6eb01e200cc59b806d082e108c72386f900661bac59b810b01e2108c07780cb00da10b40158e4b0b3e19e4239846501d504c6251847681d731ec3a98b090352067c72683f71ace13e428786171fc2176c0fe854a80db01b409880330dd603bc06580f1082e108c37c80eb064e057c13487530352067c1fb846b1b55057e036813100661bac07780cb01e2042c37c842302be1d4c02082370dda0e3427c81e882bf32ec3a981a9033e0fdc6d982370dd901b6098818100661bac07780cb01e2108c08586f901d605cc33c806d031e3b3c2b683c702be19ba0c7c1c71ee101b65a98181006e01b40288029021a05b2036cb530b421d4c0c78357022208dc886887100da17ca0c7c55b206e170a0b9c13100661bac07780cb01e2105c21180eb02e60c9c0e64173838e070c76483091c1d04c637580f1064e03ac2168423090a11bc0e3814f1da9042e21480f080af138c01b818f02e60d6403a884b2336170c3f185030bda07ac0568131246248f4085810d00f6088c806805701b105d60658ab482e701d40ba89cd033213e41ab8075025605cc0d2827b066e09c20d2c4a5033204d431c4173833205cc31c8617034905ce1ac8ef3033213e41ab81731a5610a420b8f4f1e9219ec8b4859f0c2e058c070417384260d64779819904860fdc0b99170834b0fdc0b9891c833300040cc854700ea07c4438819904a2093418880df0496094416f824d126a0f0c2648508833306641ab8359023e2584585811103c627320ccc00109b625820b9c173031f01d40bac357092905ce0b9807300ea04ac18a850f201a015406e417380a20c520b4c0010e2504de09b84828297058449c4141800205d209ec001002104de10483fd0c49048e000812280f70104039807b0a6a04d203dc04100f6226c0388137025619d43858023050104de806834e826b000415f4109838a) (ReplayFast.packedGroup 6 0x190c05382a50ebe15640bb84570f62163c0ac8e0281ff036c04c800701fe0dc40e1837302bf0c9c03d80990aea00040a7819681ff036c04c8575017600d407f83730386053c0c840ff81fe036c04c851b03ce1aec2c6823f038605b207fc0db0132146c2ba80ff0002134c0ce80bb0326070c0af419d800202640038575064e0dc403d81c3032f337c7068e071bfa14ec1cf81fe8327070c0c8ce0d1c0e0e9c324831e81ff036c0a7837281b7146c04080da81a319047c140999ea60644068807b0a36002407f8e8701320f2c36780c9125e0dca04ccf530bfa3d8405d914b1eb2433403d800702560264255812283233d4c068807b0176146c0048355221a03fc7438191079617f47b0914b219a0c320c8c009254e1b3c35992a1053a186c0aa80c9125e0f3402d82c1087a0b2a07fc51b04ea18147de83ca81a3146c00480d104ea06ac7de80ff1ea50346743803509d6146c2ba8f530326369c06882550f5a1cec19784230321064e193851b000e04ac0c9882f03ca075431d41938a360c9c1b24191800234ba02ec05d1ebe3b0c22884fd0f12043a0bfc80d1a5d05ae0ea80dc82c714d4367414d885a1f5c15486f50aae2112093c24b1269026604c891c8237246449f40e588120884114834081870a7c221405d912234b200bc04b002e42941ae811b035a039417a80c300ba146428b8055024e11e414a4127824e146402a819700ba145c17a80c308f2053208dc191194a313c2128ca08097005c17a90a5047e014428b804b0a32015408d812702d61b02093c0750805046e28c805504de3fe40fb80510a2e08fc17a88ab0d8205ac356807f02fe194a025c01700960d6a072c819069216e206bc2f504260c0406b404b818601d4025834906ae36e4287900d216a1284137811b052e035c028851701ca015a025c7210942035c1ab87210096046e06180510a1e145c80690b5024e0c2c2c582b6809701d417a80c300ae012c66580510a1e145c80690b504de0a5c072c231223a03ec40b848d1075012e02b8d971e1a01442878517201a09bc093829701b208c424687ee802f061c0cf819308ea06dc00b927d08de0bd40618357033a1de436082fd0235005e0c3819f036e005c23782f5014206840258d1b1a3e058c2c4858b077a071c31f811d00e201cc07282fd038633720b1c46f1a36071c425830f0c7d012e23782f5084a08bc40c807502c610041ab8e391dca165c282804b03460d5c77282f5018616242c5824901f6118c2d38ee882c7058c1ab8ee482c710bc23782f506720c6428281b50b12162c1de816308ee1b2429c87410dc216c42cb81c708ba38e411986528347068c23741b79942484c3fa41938692068423a8819032606d623780750347464c0ce4193833e16242c582f508de06441de81c3067612240c9819d838e194a0c9c2f501860bf432386c1041e10dc3bc419186920fe20c6c327200a13bc27480251eb905fe09981ec827f18041e541118c9a0cc203dc00100f50326040811080f7032405d813f031a01ec1ac817f01a221f40e3814f00b505fe03a835902fd063603d803b06b2072c12b818d10ce075402887810d81063603d83590396095c0c68191045e2c2c0f2887a832301ec03a835902fe01ec0c6847d00ea0d64068887b038e016c8c98569054a004420d418d80f601d41ac818d00b605fc0e380d0831b01d41ac8241031a06448c986cf0971064627e8406831b047401d81cb04ae0754028839a80f70d641fd818d00a208fc0e7894900ea01ec0c882a503e2092c82a86b10cb61bf20c8c4fd0401063626d83590c42239c22e8251029e00420bfc1d5039e0dcc187814f23261b3c2e0826300220a8209fc0c9027e32bc0e7815f038619cc7ae413f8176032409f81cb04ae05fa078c27304660ab4078841082ff330c0e182ab02e700fc04087b282e309740c88b00827f073c0ea8497027d056e0ea85c0827f17041b940c9817603240ad8359027e24bc1fd416d9c1206846ac413f827e45120adc15b0191057e70481ad18e1056e4978128828331440cf8ccc819303240a08040822322840f381bd06260532064c0bb06b20324088814182162562088c10907f503261ac811101920504948411186b203240a088670222056c0aac78908a22f8a088c1e700b60d548088299022208a406c40c986b20fec13c80c8828309748a2413f8496079a06dc1e700ef1aec03b40c9a28a01d412581ee817722046f780bb0192266c0fb835a819322046f780c90426036c752833d1c6e086c0b640db845205b2064c8811bde02ec77b80c9193a2c243778f9501b604fc0aa815f0cc205020afc0c902be05b60008d1682bf3bec64e80bb1dee08f47794155910237bc06480bb1dee327458486ef1f2a036c2a4813f0762052468b81f91dea03bc20f8ef282832a0c2e4804081b702ec4408def226e0ddc06d40c9819204fe75281c71df103264408def0192003c68b8081127e00dc05d848102fe0f1c0a780291dea0ec4065847b22a6074420982671de1036e0e5816c81773be40e38ea5029204fc71b80bb01b6399c2fd80251df6345c07d8226827f22046f780250176036c09f81411df2071c75284471cce36340ce8efb044a17ec27a82ad067a458c11c8ef1081a345a0a0c059087a0c8209fc5350175036e05d85350caa02ee0128efb1df2)) (q (ReplayFast.packedGroup 6 0xe2463f88c524a203542fd82130df6326a03fc21b005d010e02182a680ef009464d406580ca127403b85c3004501de020806d0d5a01940a781e720da009440e406f80da0a82032c6ad000e04ac4918cff00ca009483640658d5a001c09589230f2a19a202ac8bb07610136932814a805b415c17380b90cd5009e76e804d005a016c7558ec300ea0e8c089800f005e009c2118ed0809b0134016805b1d5613dc03a85c31dba07ac0008393022601940e8802f011e3b7c7688089084636c4718404d805a00dc02d80751dba044c040919b00ee008c03781e6805b3b7402a9265009a00b47618075007e044c0f581f106e2466c1e486bd0f21015601680751f4a044a026c04d1d8500b67618edd005a013675583a300aa01fa016cedd009a325c01680650242073c2458d86809b044c76e402d9dba13c42ba8c97005a01d404c805502260194450808106e206143c4858d01a63aec37986b9075e14ec3da8ed70ab223fc3248333009a3b7a04cc3710831023e0178fcb0e7a1bac2bf407fa2e2044c032c001005e119c1118e5f045e3b7c1098089212e172487c405f8926031202ac38924ca3b740898043839e065406440279cbe008c0d9831a8047010c013839300be001c0958073004604cc12f800106b221c4140812501ba008c953813300aa020416380cb0f7e0192011c043004e0e4c25b800700461aec0f0889900e200a4159808f06b202940638455074a0a1a011c02302ae01c4003812b00e61e04021800100aa21c409286710c4a125c2c6836f00fe0122011c32300e2001c09580730f02010c013800100aa12dc05380990d5a21c414080230c3a00a4056835908aa0e9415d814f01020ffa04cc043004e001c0958281015a0d6421d40438646015404c8133014e229c02140a7800221c4338409980aa001c04c80a7021242c485a84d101a2198a053c09900a20154003812b03c2010c039816a8133015400380a70132203c3ca804320fa1fac05c86a0814f000402a81e121fa010a04cc0270726000402a84b7016243f430e402780aa001c095809900e6029c013832300861aec0f0889905da0084084804f0162040a013c0cb00861acc013813681971aec0108136814f01cc0388001000e04ac43880dc81330264003812b00e6013a04cc28300020d040038037013a02041fb82fb084603ba047c39300bd01360038b7504760132032c00701020fc202fc007015a24fa02ec0070ace046a02ac00100cd00a602f805500523d740e38ec3000209fc450858d0f12023c13b8f5f00ba02ec6968059010201dc1c0808d0466390c0a6814f00c9023602c808c811f0164120808d867a0c1a02ec05500be3d740e38ec3000234b413f88a10f120a9427880070aea0c9c0a7837100f63d5c3a38f2f0a7607fc7af805d09fa45a447c8f4a80ab001c012805506e6000404086a3011e0c9c06983bb00f60ebc054808d1201023e01480550002023c01283730b16162433f8099017600940e38ec709c22034017409981763d84661817e811f01541b9802906b2170c085806f806e0204003812b03a21b04402814721d501562c58025005224bc02a83590b861a141ab814f013244740474055805224bc02a8fb302b50156014892f00aa16240ee8001216d0156014800109a60c3c2c58589004a001c17e805901e2015405d80a100de03ec197406f80022c2c26985750e7a1be403781850282222425380a7029e32b2053c19f07c23592037cf61198603b202ac12b02e500a6037805500be001c0538f5d04fe3a140a484f11a5a088c0208081025600dc1e381750051029e003812b01b601543d1802508da22fc29a813e80ab01bc05380cb0a1e015424885c0819701bc0a480ff0f4601bc053802508da01ec19388bf0c0214d42c58589031a001c26d852306a221c4479845d04e60fc4065812681ff001c09580db808200dc00780810ec1029e02f827f00b20fea037c3730102001c0958899070201bc02080370ec10266298852b0a6a001c01b8145078e0d5c095892f0b860c3c0a486850d8244741d88011005207443f3885507c90236088808c80cb0204003812b00f632bc19380370b860ec4402904480bf000428d80a70ad20a94367809909d6001c0e181c700be02ec03d837100ca061c0e780db0a46057c0a784fd02aa45a425e88f91c050196053805f017602640e381cb09d615d40328d8300b61d8c647406580be02ec00380a70ad20d8c069803f02560ccc032869f0b81019628d80a700be02ec01f8007028a0dc404c81c3000215a415286cf02de0744175815f050a175202fc099038e146c0538569054a017c2ba80ff039e05646c1928900ca155c49e41598a36029c07f808103a2073c04c8569054a017c0a785c102b20e9c2ab887d1279056628d80a700be001c095869f013600dc657891c81ff02640e180010a36029c36781e10aea0dcc291814f097a0e9c8e680650e7a356437c81d50cae17043d18263054200ae109802a81b70dcc0e78d82814f029c06d809906e602ec0a4814f0a4612f41d3842906521cf437c8657125e1e8a053c0ff01b60264275800702560c9c1b8914b09fa01ec0e184bd000237f466f80a702aa23e4701859f064a45a20aac51b06e6000404c81c319be13f410d8dc902aa043a053c099073e14ec27e914b0a3613ac003812b0aea) (ReplayFast.packedGroup 6 0x20c4940403380261a1401b8065061e2e7c04680f0802301b4008402d8b4a063a009c02d00820044009403182160772016c06d0081005616680628027010400a806d002500a627f83ee802b00545f1804100da046a00ac0650bb2030c020400f88be084c007830101ce014c391400f88be00547e0822b0abe003a00ac75d0f3a084c5a282a10bf608ac017805b0eb202844658033065e4684229400f801e04d4057800f8f3a1d643518a030e6200bc22f88e50eba08bc76684311d6a003c1a983570716232c0f98002801f00c42788a0f0086009c2bd860302f2007403c89e5212226d405192811b16096405e400d801e003402082fb0176009400080370a660d041ab8023005a01ac42586bd0f2e1132007c00d0082003c01b853305f5003e05d8e6d1cde15ec17d81c7001e39641a091eb180601640188e211ade086c443400d808200540228015008200ec00680830109003603a8359001a008c0a580290c66070c6e940758732071c02d835500760d640a784b1009e01d2022c07b000201f41a0803106b23a142728045030a071c3d182130e4e0cf402d407d86820d6474284e507ee17ec47384fd22963a0c0e3841f00b6043c7118727185d011637886c506b23a1457383551ce500a66b881a11cf900560208e8706b23a741aa8e770a020fdc0148e7f09d601c4058807d0c42081408c8455015602cc1d480151d1e102c218844f13a601143bd83d525bd02ce1fb8e9b0962310a058c03b07563e5a014c0411d0e0d641fb836706aa39dc1da80b108aa014405580b500020d0405980291d1e10c40fd402980a200a41aa80ab01c102ce1fb804106b201f43108205084a279a058ce8706aa39dc1da83591d3a0d9c05980d5016235ea06ac35902320d5473b83f700a202ac05a90e1124a10c474740b386b2046427e8e8706aa39dc1da8e9d07ee0d9c01d887101d202c46bd8051015600a449284310b8a3a3a058c3b50a0213ac8da83e70e7e072c3d386ff0a4102be29a8be28153212c25b895680e701cc07c408780020b5a042c0010151006e263801a80fb021c662407980da2262025c2ed0d623f7a014c4c902f9006e26b80fa8027000400980a700220d9404080788023212c2c585890002004489d801b051e03dc00280290b4a04c40b290b7020d00a600d83bb00360b942c58589003a0004008913b000a0584025822d05ea00a406a91eb208a037424b85c08097001400d82e50466079c014858b0b1214c400e852b0002004489d816102de02cc04280af00fa035404d91eb009603fa03ec14f02020ec4293804b816209241de837e8023006c1478005000201c4039811d06b20044076884b003a01f406d81d1029e0284109866d0b3a0fa40d4401b800a0584000801b06ae0d643fe827501ae012c47f401b800203dc00d411b8002006a089c0cb0be5041e000828f0c32093a046c2a1254e10ec0f3808d040e0baa068d061206a054a04cc1ed05e200ba02ec6a3005217a202bc0570052256442580370d0a0c3c01c837304f62d740e880f080af00a402b8037009d00760328567003a0264039805d01a2041c011806d03be03b202ec05d013306c425b8001216e121c094806d0036048c009801101320df41c2411180ca059a085c2b70a3d042610c8cec82070fb41b941018bd224bc2b4830f02021b3c14e825a8203170c187814f0002004400d40ff8946211a07ec4a301f9013e251804e81d3128c074407580ea066a07dc4a306f503d6251813a81e701d43a640f189462012077c4a3050103b6251839a8033128c00c40dd80ea0fc206dc07504c9035603a844a81a7128c47640d189462162067c0750d35033603a888e8197128c25540c980ea1f8a063c07510fd031603a8848817301d409640b189461f9a056c0750f2102a62518760814f128c3d940a589461e0204ec4a30d850266251869e812301d404e408f80ea2362044c07511c501de03a88da809b01d446e404580ea23ba021c075037500d603a88d4805b08bc738400d9cfa15ec73f4007820220aa001cc8f147a001c28d802d191600d427b8c990746013463f80051936003464a84270372192439c81c30f4a31a41db8c79012200bc11787d9082a16fc260858f0b22164c648834d01ce15f42bc800307a20112006c007005a322c6478c990746013463f8005193613dc01a831701120eb464682a7010201dc021879318ba1ccc39e874b0dd61be4000802f045e1f5c0478c7901e600340678375063a3242047c707019a087c2cb818b186d0226003802d1916323c64c83a3009a31fc0028c9b01de01de2108c92809b001c03b8143005a2194645402d800e00fc64c82a7004a326c1dd807523360ebc0548c95000210ac0174007991e01a4044802d001201040038027193215ec275803f23362284032837100020e4c1d78789191a00bc64a853b009a49940e780c8809b07fc64d84fd22d2324447c821304362b1463c402d8082001c0138c8f00d2022464c857b007e02048cd83710002010c1c983af191a00bc40a926518ba325429d803103fe03d464d802d16ba135c2e484af0426436a016c133005a19bc16883d2800f323c0038027193215ec04780430099023e00383890295022664c8c8b006a01a40138c8f0af6069c1d1901b18ba1cf439a8737039e1be436287b5226e14e40fa86430086))) (q (q (ReplayFast.packedGroup 5 0x9e01389bc806b074400e401785320b84890867d003a1a241f9800102d209d40088097016e00d4012901100ba010c03183af002e011201ac02305c2448433e868907e6025c0098fb5003a02dc0ea80110002176402e804300d6019416e928080470a7c35b802080371d74128801080270b8c31a86b10cca04bc82b401182c2005402680230022004c00d898311fe012c01a80be8097004c13a835e806b1b743e081ab0b01006e0098275101d004e011801111fe004c0068015061e0dcc01d8081198632bc2a980050722260a009c00d002a23fc03080230022013414f8293003a117428e801312ca06643e086dd017d004e05b86c101ea1c02006c00d00810046008845d00ea004c02d80eb0026006c02d806d06f225ec054817b0096260c29786290545006e026801380224a8422e40118036004402a8077002640fc04480350aa2023c2fd92070892486a02ac0130022006c01a813900b1006e4b48013809a00460b0801100da016c856801c8023058400885fb12de016c74b894300da0d148b6801b021a25f456f928d01fa23fc446868f0026252c1ad81890eda4292008c16112f6016c2fd897700220c0c06c896f07c6079c88e83c9067210cc3b9872f0096132c4c140118152058403685fb12de01549038011130501560b0896f0bf6036405489770bc225ec03686a50022260c08a8553259500461768439093a11c4317804b21b60ec2006c00d010203ba006c061001a00440008327009205141e3807910e2005400e824b20221b3417f8055008a015a03cc00100c20034193801504961a62008c0610002004202ac35b0d321b42025c01505da1ac4025805508e21a840d24055802a012c1768079086a418c03e82db0136000402a890d01a501f6176804b0d621e7a02ec05d09b501ee14c801480f30eb432e86611fbe044408290f91fb90026004810280eb00240c040738012052a038c0090fc101be00487b880db0024067406b80120332032c009018d018e00483ec80b70024226405980120312029c0090461011600480b880870024056403b801218ca019c0090bd100a60048fda804f00248054023801225fa00ec00912b10056004884a8027446497490668023024c0064009802600dc00e801102c614d40048071256a03cc08e80ec8023004c01180270022053c09e4011804e084c00892a700261a1400e803700ca01c4036811f023a12dc09e8073005203b40ea83811fda0e4c1d79277002a00bc753803308461672019c92d07d249fa013c0650bb200440198013023e01b4007801d096e23fc03880370d0a01bc04e92a700ca01cc01480ed013207b40ea80271b0a) (ReplayFast.packedGroup 4 0x741a781d706d6051412580d10dfa13144414005800a00740ea800b002a0c4c0eb836b001218ec00d8025101200141498014801308dc04a4005802a001455b800b002a000400c8017004a006c93b859d035200241c980690f061cf4015800522b20a6c4544019848e03940084017802a0014000800b00a210f400e905503aa049412586910922091c3494009802a40a400b80c9003a006428980088037006c005914b013d006e019800b13de00fc027400b802a007401d8001000a075c0ea800b00660c4400d80df078605141b6401b849a0304008400b80360c4c0054017802e00840288037003a032c05281d5022d008600e81d503ae0054002801707560004384802100460124189802705262022005c00b005a0042013c0250a1e002c0b8824f0021008e3848017004e007400a83ad0f920eac000803306820bec42684290045009e1b980330f45008e022868d0dd1008613a8040802f0054010830f002d008600e81d503ae005438480830d7e032400080410a2e0c4c018808b08d2054200bc083012200f435f81288027088c10a81c319ad0016099800505c2008433e808705890016011801305c205a4000847d002e06bc14c801102c20a4c189805f114200d4005848f02261b042d680050586189c013807100de24f432882dd0391)) (q (ReplayFast.packedGroup 3 0xe0078007000608a410c8c48801f001c0208001002a001c0078835007e004c1499039216e029c06f80810b51003e003800f0026005402080390526014c3d0401380f60032007c01d000e0054020831305320a4c24c85710ae600041df400d8082001e0068007001e00542e1809f093a126a007c00d000e047c00d80110456117c398800f005e092c00e822f038600646f6400d8066001e000801b002200340ed802901c6049400385150025006e000807b00cd00660e8801f0d81002e005802e802f005c11485e4802f0424017400b8436358a004c0150532060c0084005802a006c0058025212600140008311061e) (ReplayFast.packedGroup 2 0x340048001000e00140398015061e000c00c85550025001e00280072072003c00a830f07ea117a002c07b0021000e187800f0532004400b800309ee462400280470015006610c807e8027003c719822919e9002e007800b04520572005c00f0015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28021 : (runProg 6 (evenMask 217) (s28021,get4 s28021 0) p28021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h78 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1265,(R Z5838 u106 106),Z1265,Z1265⟩,⟨(R Z2133 u106 106),(R Z6652 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z7466 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4592,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1403,Z6128,Z1403,Z1403⟩,⟨Z2354,Z6819,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z5234 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6334,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7116 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3534,Z7756,Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5582 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z6535,Z1906,Z1906⟩,⟨(R Z2882 u24 24),Z7344,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4354 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1299 18),Z5860,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2150,(R Z6680 u108 108),Z2150,Z2150⟩,⟨(R Z3121 u108 108),Z7568,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4660 u48 48) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1442 u84 84),Z6156,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2401,(R Z6843 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7687 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5283 u84 84),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),(R Z7135 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3596,Z7793,Z3596,Z3596⟩⟩,⟨⟨(R u18 Z974 18),(R Z5683 u48 48),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1935,(R Z6563 u118 118),Z1935,Z1935⟩,⟨(R u113 Z2947 113),(R (R Z7378 u104 104) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z5990,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6707,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,Z7611,Z3175,Z3175⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4716 u48 48),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1495,Z6256,Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R Z6879 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7714 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5312 u84 84),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1789 u36 36),Z6460,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,Z7814,Z3644,Z3644⟩⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R Z5789 u106 106),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2019,(R Z6595 u118 118),Z2019,Z2019⟩,⟨Z2989,Z7396,Z2989,Z2989⟩,Z3831⟩⟩,⟨⟨⟨Z141,(R Z4488 u106 106),Z141,Z141⟩,⟨Z1371,(R Z6023 u118 118),Z1371,Z1371⟩,⟨Z2319,(R Z6774 u108 108),Z2319,Z2319⟩,⟨Z3222,(R Z7641 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z447 65),Z4824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u78 Z1529 78),Z6300,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2540 113),(R Z7077 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3408,(R Z7732 u118 118),Z3408,Z3408⟩⟩,⟨⟨(R u15 Z737 15),(R Z5555 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6504,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2826 63),Z7306,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3694,(R (R Z7832 u104 104) u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u88 Z1217 88),(R Z5817 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,(R Z6624 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7435,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4206 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1282,(R Z5844 u106 106),Z1282,Z1282⟩,⟨Z2138,Z6659,Z2138,Z2138⟩,⟨Z3094,(R Z7471 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z237 65),(R Z4606 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1412,Z6135,Z1412,Z1412⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6827 u118 118),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u127 Z3254 127),(R Z7672 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5243 u48 48) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1629,Z6340,Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z7120,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,(R Z7760 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z922,Z5599,Z922,Z922⟩,⟨Z1918,(R Z6543 u104 104),Z1918,Z1918⟩,⟨(R u88 Z2892 88),(R Z7351 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4368,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1305 18),(R Z5869 u48 48),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2154,(R Z6687 u108 108),Z2154,Z2154⟩,⟨(R u63 Z3127 63),Z7577,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4676,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1470,(R Z6163 u118 118),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6856 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7693,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z5290 u84 84),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R Z1733 u36 36),Z6439,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2678,Z7151,Z2678,Z2678⟩,⟨Z3616,(R Z7797 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u18 Z984 18),(R Z5698 u48 48),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1955,Z6568,Z1955,Z1955⟩,⟨(R u113 Z2956 113),(R Z7382 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4454 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1336 u82 82),Z5999,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2245,Z6735,Z2245,Z2245⟩,⟨Z3194,Z7622,Z3194,Z3194⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4726,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1500,Z6272,Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z7057,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7718 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5510,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u100 Z1798 100),Z6479,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z7169,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R (R Z7818 u104 104) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z5796 u106 106),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨(R Z2027 u104 104),(R Z6603 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,(R Z7416 u104 104),Z2995,Z2995⟩,Z3847⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4506,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1383,Z6107,Z1383,Z1383⟩,⟨Z2329,Z6782,Z2329,Z2329⟩,⟨(R Z3227 u118 118),Z7646,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z455,(R Z4879 u48 48),Z455,Z455⟩,⟨(R u78 Z1538 78),Z6307,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u49 Z2544 49),Z7095,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7743 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),Z5564,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R Z6514 u108 108),Z1873,Z1873⟩,⟨(R u127 Z2841 127),(R Z7330 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3701,Z7837,Z3701,Z3701⟩⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5822 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2096,(R Z6631 u104 104),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z7441,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4238 u48 48) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1287,(R (R Z5849 u48 48) u106 106),Z1287,Z1287⟩,⟨Z2142,(R Z6667 u118 118),Z2142,Z2142⟩,⟨Z3106,(R (R Z7481 u108 108) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u70 Z277 70),(R Z4624 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1424,(R Z6143 u104 104),Z1424,Z1424⟩,⟨Z2382,Z6833,Z2382,Z2382⟩,⟨(R u127 Z3258 127),(R Z7678 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5257 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1647 88),Z6348,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),Z7125,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,(R Z7764 u118 118),Z3574,Z3574⟩⟩,⟨⟨Z961,Z5623,Z961,Z961⟩,⟨Z1923,Z6548,Z1923,Z1923⟩,⟨(R u49 Z2914 49),(R Z7357 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3749⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4392,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1311,Z5958,Z1311,Z1311⟩,⟨Z2191,(R Z6694 u118 118),Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z7585,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4692,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1480,Z6168,Z1480,Z1480⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R Z6867 u104 104) u118 118),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨(R u127 Z3294 127),Z7702,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z5297 u84 84) u106 106),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1737,(R Z6444 u118 118),Z1737,Z1737⟩,⟨(R u100 Z2685 100),(R Z7157 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3620,(R (R Z7801 u104 104) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u22 Z1025 22),Z5723,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6576 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2968,Z7387,Z2968,Z2968⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1340 u82 82),Z6007,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z6741 u104 104),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3198,(R Z7626 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z423 1),(R Z4782 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1505 22),Z6283,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2531 113),(R Z7063 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z7724 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5531,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1817,(R Z6488 u118 118),Z1817,Z1817⟩,⟨Z2767,Z7295,Z2767,Z2767⟩,⟨Z3666,(R (R Z7824 u104 104) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u88 Z1158 88),Z5804,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2034,(R Z6611 u108 108),Z2034,Z2034⟩,⟨Z3006,Z7424,Z3006,Z3006⟩,Z3858⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4524,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1392,Z6112,Z1392,Z1392⟩,⟨Z2341,(R Z6786 u104 104),Z2341,Z2341⟩,⟨(R u63 Z3235 63),Z7651,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4894 u48 48),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R Z1548 u86 86),Z6316,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7102 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3489,(R Z7748 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z752 79),(R Z5569 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,Z6520,Z1893,Z1893⟩,⟨(R u127 Z2850 127),Z7335,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,(R (R Z7844 u108 108) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5828 u48 48),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2108,(R Z6639 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7449,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4250 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1293 18),Z5856,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2146,Z6672,Z2146,Z2146⟩,⟨Z3115,(R Z7486 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4648,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u76 Z1432 76),Z6148,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u78 Z2389 78),(R Z6837 u118 118),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u127 Z3262 127),Z7682,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5277 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6408,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z7768 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z967 u84 84),(R Z5643 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,Z6556,Z1927,Z1927⟩,⟨(R u49 Z2932 49),(R Z7363 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4408 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1320,Z5970,Z1320,Z1320⟩,⟨Z2230,Z6699,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z7592 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,Z4708,Z349,Z349⟩,⟨Z1491,Z6248,Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6873,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z7708,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5307 u48 48) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z6452,Z1765,Z1765⟩,⟨Z2700,(R Z7161 u118 118),Z2700,Z2700⟩,⟨Z3637,Z7807,Z3637,Z3637⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5739 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1989,Z6587,Z1989,Z1989⟩,⟨Z2984,(R Z7391 u108 108),Z2984,Z2984⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4478,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,Z6015,Z1364,Z1364⟩,⟨Z2303,Z6764,Z2303,Z2303⟩,⟨Z3209,Z7633,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z437 65),(R Z4819 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1513,(R Z6288 u118 118),Z1513,Z1513⟩,⟨(R u113 Z2535 113),Z7070,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,(R Z7728 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z730 15),Z5540,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1860 100),Z6495,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2774,(R Z7300 u104 104),Z2774,Z2774⟩,⟨Z3689,(R (R Z7828 u104 104) u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u88 Z1165 88),(R Z5811 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6619,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R Z3014 u106 106),Z7430,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4540 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1396,Z6123,Z1396,Z1396⟩,⟨Z2345,Z6807,Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R Z7660 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5222 u84 84),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z7107,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3496,(R (R Z7752 u104 104) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5575,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1899,(R Z6527 u118 118),Z1899,Z1899⟩,⟨Z2862,Z7340,Z2862,Z2862⟩,⟨Z3727,(R (R Z7848 u108 108) u118 118),Z3727,Z3727⟩⟩,⟨⟨(R Z1259 u17 17),(R Z5832 u48 48),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2125,(R (R Z6646 u104 104) u118 118),Z2125,Z2125⟩,⟨Z3068,Z7458,Z3068,Z3068⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4194 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1267,(R (R Z5839 u48 48) u106 106),Z1267,Z1267⟩,⟨(R Z2134 u106 106),(R Z6654 u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3088,(R Z7468 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4596 u106 106),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1405,Z6130,Z1405,Z1405⟩,⟨Z2356,(R Z6822 u104 104),Z2356,Z2356⟩,⟨(R u127 Z3251 127),(R Z7669 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,(R Z5236 u84 84),Z512,Z512⟩,⟨Z1606,Z6335,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z7117,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7757 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z5583 u48 48),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1911,Z6536,Z1911,Z1911⟩,⟨(R Z2883 u24 24),(R Z7346 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4356 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1302 18),(R Z5863 u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2151,(R (R Z6683 u108 108) u118 118),Z2151,Z2151⟩,⟨(R Z3122 u108 108),(R Z7571 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4664 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,Z6159,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6846 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z7689,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z5284 u84 84),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z7136,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3613,(R Z7794 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z978,(R (R Z5689 u48 48) u106 106),Z978,Z978⟩,⟨Z1936,(R Z6564 u118 118),Z1936,Z1936⟩,⟨(R u113 Z2952 113),(R Z7379 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3791⟩⟩,⟨⟨⟨Z88,Z4436,Z88,Z88⟩,⟨Z1330,Z5991,Z1330,Z1330⟩,⟨(R Z2238 u108 108),Z6708,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z7615 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z378 u24 24),(R Z4718 u48 48),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1496,Z6260,Z1496,Z1496⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6881 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3319,(R Z7715 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z703 78),(R Z5427 u48 48),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1791,Z6470,Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z7166 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7815 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),Z5791,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2022,(R Z6596 u118 118),Z2022,Z2022⟩,⟨Z2990,(R Z7397 u118 118),Z2990,Z2990⟩,Z3832⟩⟩,⟨⟨⟨Z147,(R Z4498 u48 48),Z147,Z147⟩,⟨Z1375,Z6026,Z1375,Z1375⟩,⟨Z2326,Z6776,Z2326,Z2326⟩,⟨(R Z3224 u118 118),Z7642,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4825,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,Z6302,Z1530,Z1530⟩,⟨Z2541,Z7078,Z2541,Z2541⟩,⟨Z3412,(R Z7734 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),Z5557,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6508 u104 104),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),Z7321,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3696,(R Z7833 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u88 Z1218 88),(R Z5818 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2084,Z6626,Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z7436,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4210 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1283,(R Z5846 u106 106),Z1283,Z1283⟩,⟨Z2139,Z6660,Z2139,Z2139⟩,⟨Z3096,(R (R Z7472 u104 104) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z238 65),(R Z4608 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1418 u12 12),Z6136,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6829,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u127 Z3255 127),(R Z7673 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5245 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1630 u24 24),(R Z6342 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),(R Z7121 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3560,(R (R Z7761 u108 108) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z926,Z5602,Z926,Z926⟩,⟨Z1919,(R Z6544 u104 104),Z1919,Z1919⟩,⟨(R u88 Z2903 88),Z7352,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4370,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1306 18),(R Z5870 u48 48),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2155,(R Z6688 u108 108),Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z7578,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4678 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1471,(R Z6164 u118 118),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6861 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7694,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5293 u84 84) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1734 u36 36),Z6440,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z7153 u104 104) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3617,(R (R Z7798 u104 104) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u18 Z985 18),(R Z5704 u48 48),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u70 Z1957 70),Z6571,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2958 113),(R Z7383 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4456 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1337,(R Z6002 u104 104),Z1337,Z1337⟩,⟨(R (R Z2263 u36 36) u48 48),Z6736,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3195,(R Z7623 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z406,Z4728,Z406,Z406⟩,⟨Z1501,(R Z6275 u108 108),Z1501,Z1501⟩,⟨(R u113 Z2528 113),Z7058,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z7720,Z3327,Z3327⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5517 u48 48),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u100 Z1799 100),Z6480,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2750 u118 118),(R Z7170 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3661,(R Z7820 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z1129,(R Z5797 u106 106),Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z6604 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2998,(R Z7421 u118 118),Z2998,Z2998⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4510,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1388,Z6108,Z1388,Z1388⟩,⟨Z2338,Z6783,Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z7647 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z459,(R (R Z4885 u48 48) u106 106),Z459,Z459⟩,⟨Z1539,Z6310,Z1539,Z1539⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7096,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3420,Z7744,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),(R Z5566 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R Z6515 u108 108),Z1886,Z1886⟩,⟨(R u127 Z2846 127),Z7331,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,(R Z7838 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5823,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2104,(R Z6632 u104 104),Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z7442 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4240 u48 48) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1288,(R Z5853 u48 48),Z1288,Z1288⟩,⟨Z2143,(R Z6668 u118 118),Z2143,Z2143⟩,⟨Z3108,(R Z7482 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4628,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u76 Z1426 76),(R Z6144 u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u78 Z2383 78),(R Z6834 u108 108),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u127 Z3259 127),(R Z7679 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5259 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1650 88),Z6402,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2633 113),(R Z7126 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z7765,Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),(R Z5636 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z6551 u108 108),Z1924,Z1924⟩,⟨(R u49 Z2917 49),Z7359,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4396 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1315,Z5959,Z1315,Z1315⟩,⟨Z2210,(R Z6695 u118 118),Z2210,Z2210⟩,⟨(R u127 Z3153 127),(R Z7586 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4694 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1481,Z6234,Z1481,Z1481⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6868 u104 104),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u127 Z3295 127),(R Z7703 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5298 u84 84),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u100 Z1750 100),Z6446,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2687 100),(R Z7158 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3632,(R Z7802 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1063,(R Z5728 u48 48),Z1063,Z1063⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,⟨Z2977,(R Z7388 u108 108),Z2977,Z2977⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4468,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z6008,Z1341,Z1341⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6742,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3199,Z7629,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),Z4813,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1507,Z6284,Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R Z7066 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R (R Z7725 u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),Z5533,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1847 100),Z6490,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u22 Z2768 22),Z7296,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3670,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u88 Z1159 88),Z5805,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2040,(R Z6612 u108 108),Z2040,Z2040⟩,⟨Z3009,Z7426,Z3009,Z3009⟩,Z3860⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4528 u106 106),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1393,Z6119,Z1393,Z1393⟩,⟨Z2342,Z6789,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z7653 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4898 u48 48),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6319,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z7104,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R (R Z7749 u104 104) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z753 79),(R Z5570 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z6523,Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z7336 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,(R Z7845 u108 108),Z3724,Z3724⟩⟩,⟨⟨Z1235,Z5829,Z1235,Z1235⟩,⟨Z2109,(R Z6640 u104 104),Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z7450,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4314,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1296 18),(R Z5857 u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2147,(R Z6675 u108 108),Z2147,Z2147⟩,⟨(R Z3118 u108 108),Z7487,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4652 u106 106),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1433,(R Z6151 u108 108),Z1433,Z1433⟩,⟨(R u78 Z2390 78),Z6838,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3263 127),(R Z7683 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5279 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6410,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z7132 u108 108),Z2647,Z2647⟩,⟨Z3591,(R Z7769 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z969,(R Z5648 u48 48),Z969,Z969⟩,⟨Z1929,Z6559,Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R Z7368 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4410,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,Z5982,Z1321,Z1321⟩,⟨Z2231,Z6700,Z2231,Z2231⟩,⟨(R u127 Z3164 127),(R Z7595 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R Z4710 u48 48),Z353,Z353⟩,⟨Z1492,Z6251,Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z6874 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),Z7709,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5308 u48 48) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),Z6454,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z7162,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7811 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5743 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2001,Z6588,Z2001,Z2001⟩,⟨Z2986,Z7392,Z2986,Z2986⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4480,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1366,Z6016,Z1366,Z1366⟩,⟨Z2304,Z6767,Z2304,Z2304⟩,⟨Z3210,(R Z7636 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z440 65),Z4820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1515 22),Z6291,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2536 113),Z7071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z7729,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z5541,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6496,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2806,(R Z7302 u108 108),Z2806,Z2806⟩,⟨Z3690,(R Z7829 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z1171,(R Z5812 u48 48),Z1171,Z1171⟩,⟨(R Z2053 u36 36),Z6620,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3015 u106 106),Z7431,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3868⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4544,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1398,Z6124,Z1398,Z1398⟩,⟨Z2347,(R Z6813 u108 108),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7662 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z5224 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6327,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z7108,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,(R Z7753 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z766 15),(R Z5577 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,(R Z6528 u118 118),Z1900,Z1900⟩,⟨Z2871,(R Z7341 u118 118),Z2871,Z2871⟩,⟨Z3729,(R Z7849 u118 118),Z3729,Z3729⟩⟩,⟨⟨(R Z1260 u17 17),(R Z5833 u48 48),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2128,(R (R Z6647 u104 104) u118 118),Z2128,Z2128⟩,⟨Z3071,(R Z7459 u118 118),Z3071,Z3071⟩,(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4198 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1268,(R Z5840 u106 106),Z1268,Z1268⟩,⟨Z2135,(R Z6655 u108 108),Z2135,Z2135⟩,⟨Z3091,(R (R Z7469 u104 104) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z232 65),Z4600,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,Z6131,Z1407,Z1407⟩,⟨Z2365,(R Z6824 u108 108),Z2365,Z2365⟩,⟨(R u127 Z3252 127),(R Z7670 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5238 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),Z6336,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z7118,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,Z7758,Z3538,Z3538⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5584,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1912,Z6539,Z1912,Z1912⟩,⟨(R Z2884 u24 24),(R Z7348 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1303 18),(R Z5864 u48 48),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2152,(R (R Z6684 u108 108) u118 118),Z2152,Z2152⟩,⟨(R Z3123 u108 108),(R Z7573 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4668 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,Z6160,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6847,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7690 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5286 u84 84),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6424 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z7144,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3614,Z7795,Z3614,Z3614⟩⟩,⟨⟨Z979,Z5693,Z979,Z979⟩,⟨Z1938,Z6566,Z1938,Z1938⟩,⟨(R u113 Z2953 113),(R Z7380 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4438,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1333,Z5992,Z1333,Z1333⟩,⟨(R Z2240 u108 108),(R Z6711 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3189,(R Z7617 u104 104),Z3189,Z3189⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4720 u48 48),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1497,Z6264,Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z6883 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7716 u104 104) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5495 u48 48),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u100 Z1796 100),(R Z6474 u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),Z7167,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,Z7816,Z3647,Z3647⟩⟩,⟨⟨(R u22 Z1085 22),(R Z5792 u48 48),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2024 u104 104),Z6599,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2991,Z7412,Z2991,Z2991⟩,Z3842⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4500 u48 48),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1376,Z6027,Z1376,Z1376⟩,⟨Z2327,(R Z6777 u118 118),Z2327,Z2327⟩,⟨(R Z3225 u118 118),Z7644,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4855 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u78 Z1532 78),Z6304,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u49 Z2542 49),(R Z7080 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,(R Z7736 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z741 15),(R Z5562 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6511,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),(R Z7325 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R (R Z7835 u108 108) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z5819 u48 48) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2086,Z6627,Z2086,Z2086⟩,⟨(R u63 Z3037 63),(R Z7437 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4218 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1285,(R (R Z5847 u48 48) u106 106),Z1285,Z1285⟩,⟨Z2140,Z6663,Z2140,Z2140⟩,⟨Z3099,(R Z7473 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z239 65),Z4616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1421,Z6139,Z1421,Z1421⟩,⟨Z2376,Z6831,Z2376,Z2376⟩,⟨(R u127 Z3256 127),Z7674,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5249 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1631 u24 24),(R Z6343 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z7122,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3563,(R Z7762 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z940 u17 17),(R Z5604 u48 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1920,Z6546,Z1920,Z1920⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7355 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4374,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1307,Z5915,Z1307,Z1307⟩,⟨Z2156,Z6691,Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z7581 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4680 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,Z6166,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6865 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7695 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1735 u36 36),(R Z6442 u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2681 100),(R Z7155 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3618,(R Z7799 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u18 Z986 18),(R Z5718 u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u70 Z1959 70),Z6572,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2965,Z7384,Z2965,Z2965⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1338 u82 82),(R Z6003 u104 104),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6737,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3196,(R Z7624 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),Z4732,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1502 22),(R Z6276 u108 108),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2529 113),(R Z7061 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7722,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z716 78),Z5521,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u100 Z1800 100),(R Z6486 u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u22 Z2757 22),Z7171,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3663,(R Z7822 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5798 u48 48) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,Z6607,Z2029,Z2029⟩,⟨Z3002,Z7422,Z3002,Z3002⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4512,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1389,Z6110,Z1389,Z1389⟩,⟨Z2339,Z6784,Z2339,Z2339⟩,⟨(R Z3229 u118 118),Z7649,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z469,(R Z4890 u48 48),Z469,Z469⟩,⟨(R u78 Z1542 78),Z6311,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2546 49),Z7097,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z7745,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z5567 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,(R Z6516 u108 108),Z1887,Z1887⟩,⟨(R u127 Z2847 127),Z7332,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,Z7839,Z3718,Z3718⟩⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z5824 u48 48),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2105,(R (R Z6635 u104 104) u108 108),Z2105,Z2105⟩,⟨(R u127 Z3051 127),Z7443,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4242 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1290 18),Z5854,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2144,Z6670,Z2144,Z2144⟩,⟨Z3110,Z7483,Z3110,Z3110⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4634 u48 48),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1427,Z6146,Z1427,Z1427⟩,⟨(R u78 Z2384 78),Z6835,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3260 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5264 u48 48) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1655 u80 80),Z6404,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2634 113),Z7127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7766 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z965 u84 84),Z5638,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1925,(R Z6552 u108 108),Z1925,Z1925⟩,⟨(R u49 Z2920 49),(R Z7360 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4404,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1317,Z5960,Z1317,Z1317⟩,⟨Z2212,(R Z6696 u118 118),Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z7587,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4696 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,Z6236,Z1482,Z1482⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6869 u108 108),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u127 Z3296 127),Z7704,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z5299 u48 48) u84 84),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u100 Z1751 100),Z6448,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2690 100),Z7159,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3633,(R Z7803 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z1064,(R (R Z5734 u48 48) u106 106),Z1064,Z1064⟩,⟨Z1978,(R Z6583 u108 108),Z1978,Z1978⟩,⟨Z2978,(R Z7389 u108 108),Z2978,Z2978⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R Z6011 u108 108),Z1343,Z1343⟩,⟨Z2295,(R Z6743 u108 108),Z2295,Z2295⟩,⟨Z3200,Z7631,Z3200,Z3200⟩⟩,⟨⟨Z429,Z4817,Z429,Z429⟩,⟨(R u22 Z1509 22),(R Z6286 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2533 113),Z7067,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z7726 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),(R Z5535 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1848 100),Z6492,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u22 Z2769 22),Z7297,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3682,(R (R Z7826 u104 104) u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5807 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2046,Z6615,Z2046,Z2046⟩,⟨(R Z3012 u106 106),(R Z7427 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3861⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4536,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨Z2343,Z6790,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7655 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4899 u48 48),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6320,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7105 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3493,(R Z7750 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),(R Z5571 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z6524,Z1896,Z1896⟩,⟨Z2859,(R Z7338 u108 108),Z2859,Z2859⟩,⟨Z3725,(R (R Z7846 u108 108) u118 118),Z3725,Z3725⟩⟩,⟨⟨Z1236,Z5830,Z1236,Z1236⟩,⟨Z2121,(R Z6643 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7451 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1297 18),(R Z5858 u48 48),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2148,(R Z6676 u108 108),Z2148,Z2148⟩,⟨Z3119,(R Z7488 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4656 u106 106),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u76 Z1436 76),(R Z6152 u108 108),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u78 Z2394 78),(R Z6841 u104 104),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3264,(R Z7685 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5281 u48 48) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6411,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z7133,Z2665,Z2665⟩,⟨Z3593,Z7786,Z3593,Z3593⟩⟩,⟨⟨(R u18 Z972 18),(R Z5659 u48 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1930,Z6560,Z1930,Z1930⟩,⟨(R u113 Z2943 113),(R Z7370 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4412,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1324,Z5985,Z1324,Z1324⟩,⟨Z2235,(R Z6703 u118 118),Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z7596,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4712 u48 48),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1493,Z6252,Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z6875 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),(R Z7710 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5309 u48 48) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),Z6455,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R Z7163 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7812,Z3641,Z3641⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5748 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,Z6591,Z2015,Z2015⟩,⟨Z2987,(R Z7393 u118 118),Z2987,Z2987⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4482,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z6020,Z1369,Z1369⟩,⟨Z2316,Z6768,Z2316,Z2316⟩,⟨Z3215,(R Z7638 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),(R Z4822 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1518 22),Z6292,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2537 113),Z7072,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7730 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),Z5551,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6500,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),Z7304,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3691,(R (R Z7830 u104 104) u118 118),Z3691,Z3691⟩⟩,⟨⟨Z1181,(R Z5813 u48 48),Z1181,Z1181⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6622 u118 118),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z3016 u106 106),(R Z7432 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4550,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1399,Z6126,Z1399,Z1399⟩,⟨Z2348,Z6817,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7664,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z5226 u84 84),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6328,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z7111 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,(R Z7754 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5579,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,Z6531,Z1901,Z1901⟩,⟨Z2873,Z7342,Z2873,Z2873⟩,⟨Z3732,(R Z7851 u118 118),Z3732,Z3732⟩⟩,⟨⟨Z1262,(R Z5834 u48 48),Z1262,Z1262⟩,⟨(R Z2130 u106 106),(R (R Z6648 u104 104) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R Z7461 u104 104),Z3085,Z3085⟩,(R Z4034 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4202 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1273,(R (R Z5843 u48 48) u106 106),Z1273,Z1273⟩,⟨Z2137,(R Z6656 u108 108),Z2137,Z2137⟩,⟨Z3093,(R Z7470 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z233 65),Z4604,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1409,Z6132,Z1409,Z1409⟩,⟨(R Z2369 u48 48),Z6826,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3253 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5240 u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1628 u24 24),Z6338,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2619,Z7119,Z2619,Z2619⟩,⟨Z3553,(R Z7759 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z917,Z5586,Z917,Z917⟩,⟨Z1917,Z6540,Z1917,Z1917⟩,⟨(R Z2885 u24 24),Z7350,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1304,(R Z5865 u48 48),Z1304,Z1304⟩,⟨Z2153,(R Z6686 u108 108),Z2153,Z2153⟩,⟨Z3124,(R Z7576 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),(R Z4672 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1469,(R Z6162 u118 118),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6854 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7692 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z5288 u48 48) u84 84),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,⟨(R Z2673 u36 36),(R Z7145 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3615,(R Z7796 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z980,(R Z5694 u48 48),Z980,Z980⟩,⟨Z1941,Z6567,Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R (R Z7381 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4444 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1335 u82 82),Z5996,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2241,(R Z6712 u118 118),Z2241,Z2241⟩,⟨Z3191,(R Z7618 u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4724,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1499,(R Z6268 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z7055,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z7717 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),(R Z5499 u48 48),(R u78 (R u70 Z706 70) 78),(R u78 (R u70 Z706 70) 78)⟩,⟨(R u100 Z1797 100),(R Z6476 u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),(R Z7168 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7817 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u22 (R u18 Z1094 18) 22),Z5793,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2025 u104 104),Z6600,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,Z7413,Z2992,Z2992⟩,Z3843⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4502,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1381,Z6028,Z1381,Z1381⟩,⟨Z2328,Z6781,Z2328,Z2328⟩,⟨Z3226,(R Z7645 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z452 65),(R Z4872 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u78 Z1536 78),Z6306,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2543 49),Z7081,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7741 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),Z5563,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z7327 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3699,(R Z7836 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5821 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2095,Z6628,Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R Z7439 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4228 u84 84) u106 106),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1286,(R (R Z5848 u48 48) u106 106),Z1286,Z1286⟩,⟨Z2141,Z6664,Z2141,Z2141⟩,⟨Z3101,(R Z7474 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4620,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u76 Z1423 76),Z6140,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u78 Z2378 78),(R Z6832 u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3257 127),(R Z7676 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5254 u48 48) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1643 88),Z6346,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2624 113),(R Z7123 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7763,Z3572,Z3572⟩⟩,⟨⟨(R Z941 u17 17),Z5606,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1922,Z6547,Z1922,Z1922⟩,⟨Z2912,Z7356,Z2912,Z2912⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1308 18),(R Z5947 u118 118),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2189,Z6692,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7583 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4684,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,Z6167,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6866 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7696,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z5296 u84 84) u106 106),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1736 u36 36),(R Z6443 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2684,(R (R Z7156 u104 104) u118 118),Z2684,Z2684⟩,⟨Z3619,(R Z7800 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1023,(R Z5721 u48 48),Z1023,Z1023⟩,⟨(R u70 Z1968 70),(R Z6575 u104 104),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2966,(R Z7386 u118 118),Z2966,Z2966⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1339 u82 82),Z6006,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6738,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3197,(R (R Z7625 u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4780 u48 48) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,Z6280,Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z7062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7723 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z5528 u48 48),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1808,(R Z6487 u118 118),Z1808,Z1808⟩,⟨(R u22 Z2762 22),(R Z7172 u118 118),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3665,(R (R Z7823 u104 104) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u88 Z1156 88),(R Z5803 u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2033,Z6608,Z2033,Z2033⟩,⟨Z3004,Z7423,Z3004,Z3004⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4520,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1390,Z6111,Z1390,Z1390⟩,⟨Z2340,Z6785,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z7650 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4892,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u78 Z1545 78),Z6312,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u49 Z2547 49),(R Z7100 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7746 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5568 u48 48) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,Z6519,Z1892,Z1892⟩,⟨(R u127 Z2849 127),Z7333,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7842 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5825,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2107,(R (R Z6636 u104 104) u108 108),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z7446 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1291,Z5855,Z1291,Z1291⟩,⟨Z2145,Z6671,Z2145,Z2145⟩,⟨Z3112,(R Z7484 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u70 Z286 70),(R Z4636 u48 48),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u76 Z1430 76),Z6147,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2388,Z6836,Z2388,Z2388⟩,⟨(R u127 Z3261 127),(R Z7681 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5266 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6407,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7130 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,Z7767,Z3585,Z3585⟩⟩,⟨⟨(R Z966 u84 84),(R Z5639 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1926,Z6555,Z1926,Z1926⟩,⟨(R u49 Z2921 49),Z7361,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4406 u48 48),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1318,Z5968,Z1318,Z1318⟩,⟨Z2229,Z6698,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z7590 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4704,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,Z6244,Z1490,Z1490⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z6870,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨(R u127 Z3297 127),(R Z7705 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5303 u48 48) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u106 106),Z6450,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2695 u84 84),Z7160,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3635,Z7804,Z3635,Z3635⟩⟩,⟨⟨Z1065,Z5738,Z1065,Z1065⟩,⟨Z1980,(R Z6584 u108 108),Z1980,Z1980⟩,⟨Z2981,(R (R Z7390 u108 108) u118 118),Z2981,Z2981⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1363,(R Z6012 u108 108),Z1363,Z1363⟩,⟨Z2300,Z6747,Z2300,Z2300⟩,⟨Z3201,(R Z7632 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4818,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1511 22),(R Z6287 u118 118),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2534 113),Z7069,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3365,Z7727,Z3365,Z3365⟩⟩,⟨⟨(R u15 Z728 15),(R Z5538 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1854 100),Z6494,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u22 Z2773 22),Z7298,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3686,(R Z7827 u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u88 Z1162 88),Z5810,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6616,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3013,(R Z7429 u108 108),Z3013,Z3013⟩,Z3864⟩⟩,⟨⟨⟨Z194,(R Z4538 u48 48),Z194,Z194⟩,⟨Z1395,Z6122,Z1395,Z1395⟩,⟨Z2344,(R Z6791 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z7658 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4900 u48 48),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6322 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7106,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3495,(R Z7751 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z755 79),(R Z5573 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z6526 u118 118),Z1897,Z1897⟩,⟨Z2860,Z7339,Z2860,Z2860⟩,⟨Z3726,(R Z7847 u108 108),Z3726,Z3726⟩⟩,⟨⟨(R Z1257 u17 17),Z5831,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2122,(R Z6644 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7452,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3959 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4344 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1298,(R Z5859 u48 48),Z1298,Z1298⟩,⟨Z2149,(R Z6679 u108 108),Z2149,Z2149⟩,⟨(R Z3120 u108 108),Z7567,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z300,(R (R Z4658 u48 48) u106 106),Z300,Z300⟩,⟨(R u76 Z1439 76),Z6155,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2395 u106 106),Z6842,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3265 63),Z7686,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5282 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),Z7134,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,(R Z7792 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u18 Z973 18),Z5662,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1932,(R Z6562 u118 118),Z1932,Z1932⟩,⟨(R u113 Z2946 113),(R Z7375 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4420,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1326,Z5988,Z1326,Z1326⟩,⟨(R Z2236 u108 108),(R Z6704 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z7604,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4714 u48 48),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1494,Z6255,Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z6877 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z7713 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R Z5311 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),Z6456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7164 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7813 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R Z1074 u86 86),(R Z5749 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,Z6592,Z2016,Z2016⟩,⟨Z2988,(R Z7395 u118 118),Z2988,Z2988⟩,Z3830⟩⟩,⟨⟨⟨Z139,(R Z4486 u106 106),Z139,Z139⟩,⟨Z1370,(R Z6022 u118 118),Z1370,Z1370⟩,⟨Z2318,(R Z6772 u104 104),Z2318,Z2318⟩,⟨Z3216,Z7640,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),Z4823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1527,Z6298,Z1527,Z1527⟩,⟨(R u113 Z2538 113),(R Z7075 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,Z7731,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),(R Z5552 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6503,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2815 63),(R Z7305 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3692,(R Z7831 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u88 Z1216 88),Z5814,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6623 u118 118),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z3017 u106 106),Z7434,(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4552,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1401,Z6127,Z1401,Z1401⟩,⟨Z2353,Z6818,Z2353,Z2353⟩,⟨(R u127 Z3249 127),(R Z7665 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R Z5231 u48 48) u84 84),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6330 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z7113 u108 108),Z2594,Z2594⟩,⟨Z3531,Z7755,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5581 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z6532,Z1905,Z1905⟩,⟨(R Z2881 u24 24),Z7343,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3733,(R Z7852 u118 118),Z3733,Z3733⟩⟩,⟨⟨Z1264,Z5835,Z1264,Z1264⟩,⟨(R Z2131 u106 106),(R Z6651 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,Z7465,Z3086,Z3086⟩,(R Z4036 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28021 ok28021)
