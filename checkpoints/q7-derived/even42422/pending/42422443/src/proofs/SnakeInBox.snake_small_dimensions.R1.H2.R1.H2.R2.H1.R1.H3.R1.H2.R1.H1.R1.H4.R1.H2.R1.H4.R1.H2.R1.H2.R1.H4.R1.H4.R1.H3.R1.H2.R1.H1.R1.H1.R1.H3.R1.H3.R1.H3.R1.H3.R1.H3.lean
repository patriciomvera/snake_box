import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s18338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923976489680950) (lf 57349) (lf 57349)) (node (lf 11363716799950966136882) (lf 97863783038984) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1621361843598311524) (lf 8560280143281303289912) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375437)) (node (node (lf 13892706439) (lf 1117015867252473942) (lf 13892706439) (lf 13892706439)) (node (lf 516143) (lf 8560090967907697573900) (lf 516143) (lf 516143)) (node (lf 2007157) (lf 990906274479308880) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 1286173) (lf 990896932522786854) (lf 1286173) (lf 1286173)) (node (lf 114912858300615) (lf 9002857866071852417044) (lf 114912858300615) (lf 114912858300615)) (lf 1153060609606975708) (lf 1116998268757737488)) (node (node (lf 15503581351) (lf 1044957723190165586) (lf 15503581351) (lf 15503581351)) (node (lf 9224371956933029609626) (lf 8560235099588448108586) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 9150404811357684154414))) (node (node (node (lf 1006706695) (lf 1135030263882940474) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023607) (lf 1098981670956531720) (lf 66524816023607) (lf 66524816023607)) (node (lf 15772246187) (lf 9002947960054632546364) (lf 15772246187) (lf 15772246187)) (lf 3227987)) (node (node (lf 12013756563) (lf 6376062984) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 8560181039900245147660) (lf 680003) (lf 680003)) (node (lf 16712130791) (lf 9003056064037875679324) (lf 16712130791) (lf 16712130791)) (lf 123156979802158)) (node (node (lf 121508719730829) (lf 990889780932476978) (lf 121508719730829) (lf 121508719730829)) (node (lf 1513271052884082704) (lf 990873289130475540) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 2105535) (lf 131956428636176)) (node (node (lf 15772016811) (lf 127558314983528) (lf 15772016811) (lf 15772016811)) (node (lf 16980386013) (lf 891810588660383794) (lf 16980386013) (lf 16980386013)) (lf 3211559) (lf 1135002771931103278))) (node (node (node (lf 145136608681990) (lf 1080987068757049408) (lf 145136608681990) (lf 145136608681990)) (node (lf 94905178124558541550665754) (lf 115454627168264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040943823) (lf 8560199086184591867974) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 5838921751) (lf 1004411577950584844) (lf 5838921751) (lf 5838921751)) (node (lf 1712327) (lf 76973062422540) (lf 1712327) (lf 1712327)) (lf 1153058410315284712) (lf 95662612267024)) (node (node (lf 1319063) (lf 1004413780866187334) (lf 1319063) (lf 1319063)) (node (lf 16309182611) (lf 8560136018197622521894) (lf 16309182611) (lf 16309182611)) (lf 8657969217) (lf 1134992876326256668)) (node (node (lf 1071961176664260774) (lf 1098955282677071880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1013431976714698912) (lf 8117513246216660074546) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522869) (lf 123157785034804))) (node (node (node (lf 1155085) (lf 1117024657037197388) (lf 1155085) (lf 1155085)) (node (lf 35738221977629) (lf 7748299120674179547148) (lf 35738221977629) (lf 35738221977629)) (node (lf 132507124957392) (lf 1044946171204403274) (lf 132507124957392) (lf 132507124957392)) (lf 3260781)) (node (node (lf 12349341846) (lf 1004418175557320724) (lf 12349341846) (lf 12349341846)) (node (lf 128657491845258) (lf 7305712375291212873748) (lf 128657491845258) (lf 128657491845258)) (lf 16846315739) (lf 138546787024912)) (node (node (lf 4362346513) (lf 1044957722653294666) (lf 4362346513) (lf 4362346513)) (node (lf 999917328870719638) (lf 91266713583654) (lf 999917328870719638) (lf 999917328870719638)) (lf 3285391) (lf 1008926173768138780)) (node (node (lf 133603213631667) (lf 846770192460890120) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852597349) (lf 891813887195267128) (lf 7852597349) (lf 7852597349)) (lf 3350935) (lf 1117005965339246644)))) (node (node (node (node (lf 90119) (lf 1008911882130030650) (lf 90119) (lf 90119)) (node (lf 31339772796967) (lf 101160975794184) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175145191) (lf 1098979471933669432) (lf 16175145191) (lf 16175145191)) (lf 3408207)) (node (node (lf 44531361882121) (lf 9298239996915272777818) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564847) (lf 7674674273965792755724) (lf 1564847) (lf 1564847)) (node (lf 112434676557187077582389300) (lf 1098992666073202768) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3416479)) (node (node (lf 51129237020685) (lf 105014501408806) (lf 51129237020685) (lf 51129237020685)) (node (lf 8781650092566125297806) (lf 8560199058696801173524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1153060609204125884) (lf 15033008144)) (node (node (lf 1515687) (lf 120952655151192) (lf 1515687) (lf 1515687)) (node (lf 51133398229021) (lf 9003001993354556440618) (lf 51133398229021) (lf 51133398229021)) (lf 3277077) (lf 8855274920576303972398))) (node (node (node (lf 2617368583) (lf 981890277923455040) (lf 2617368583) (lf 2617368583)) (node (lf 12953526455) (lf 1044943972181000200) (lf 12953526455) (lf 12953526455)) (node (lf 68726792429645) (lf 9002956967253887303740) (lf 68726792429645) (lf 68726792429645)) (lf 3178841)) (node (node (lf 29139004465171) (lf 7248273416) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736550504854511682) (lf 909804097791148044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577781975) (lf 783712100156669968)) (node (node (lf 8117414157133615939724) (lf 1098976173398679602) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16175079633) (lf 1098959680724369428) (lf 16175079633) (lf 16175079633)) (lf 2056383) (lf 1135039055815114768)) (node (node (lf 129204361715851) (lf 134155384815724) (lf 129204361715851) (lf 129204361715851)) (node (lf 1135030266232520860) (lf 7674755359649806499890) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162411) (lf 1008926174976098350))) (node (node (node (lf 5033271307) (lf 9298239982621621616704) (lf 5033271307) (lf 5033271307)) (node (lf 7010609527555859234970) (lf 127550328864776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040714415) (lf 8560235114981610897478) (lf 16040714415) (lf 16040714415)) (lf 3260771)) (node (node (lf 1761431) (lf 1044957718492545036) (lf 1761431) (lf 1761431)) (node (lf 1663051) (lf 9003001976861882023948) (lf 1663051) (lf 1663051)) (lf 1153058410315186360) (lf 1080959575597105168)) (node (node (lf 1269911) (lf 990900776048754758) (lf 1269911) (lf 1269911)) (node (lf 1810643) (lf 8117459196424061763622) (lf 1810643) (lf 1810643)) (lf 17249018097) (lf 9297996768450533867548)) (node (node (lf 4362461201) (lf 1044916484389896200) (lf 4362461201) (lf 4362461201)) (node (lf 843877) (lf 1044932977064869938) (lf 843877) (lf 843877)) (lf 3506487) (lf 105558217064500))) (node (node (node (lf 42333143965709) (lf 1008923978100293710) (lf 42333143965709) (lf 42333143965709)) (node (lf 11658630518499585720348) (lf 666609717912698892) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990771) (lf 1044946171472969802) (lf 1990771) (lf 1990771)) (lf 3482023)) (node (node (lf 1946378251) (lf 1044916484390510612) (lf 1946378251) (lf 1946378251)) (node (lf 51132458688525) (lf 8117369114535909539860) (lf 51132458688525) (lf 51132458688525)) (lf 16846119099) (lf 1080963973643681808)) (node (node (lf 1843361) (lf 945870277333106768) (lf 1843361) (lf 1843361)) (node (lf 189124053770326) (lf 7674647268860702900266) (lf 189124053770326) (lf 189124053770326)) (lf 3350935) (lf 9298275991627431346204)) (node (node (lf 133053390700723) (lf 93464394285064) (lf 133053390700723) (lf 133053390700723)) (node (lf 7047274535) (lf 8117477220718175928376) (lf 7047274535) (lf 7047274535)) (lf 3473729) (lf 1117012562409111604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157785182266) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669491) (lf 891816085010481160) (lf 135802102669491) (lf 135802102669491)) (node (lf 2040041) (lf 9002902924058358759484) (lf 2040041) (lf 2040041)) (lf 3539279)) (node (node (lf 1204243) (lf 9298276037806919712880) (lf 1204243) (lf 1204243)) (node (lf 141300197728441) (lf 828739304498331660) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712114419) (lf 1098993765584830546) (lf 16712114419) (lf 16712114419)) (lf 3359103)) (node (node (lf 85837127663781805736280076) (lf 1099000915765919782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 62127843434573) (lf 936830093601931284) (lf 62127843434573) (lf 62127843434573)) (lf 1007735) (lf 963883575726948368)) (node (node (lf 15570763942) (lf 14966161496) (lf 15570763942) (lf 15570763942)) (node (lf 1567320846287716380) (lf 7674674294856513683506) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3391773) (lf 8043645202929371578414))) (node (node (node (lf 13355835527) (lf 1135012667535753280) (lf 13355835527) (lf 13355835527)) (node (lf 16711622839) (lf 990902974870536200) (lf 16711622839) (lf 16711622839)) (node (lf 1957999) (lf 1098981670956761148) (lf 1957999) (lf 1957999)) (lf 3342681)) (node (node (lf 10182836931262867980292) (lf 1004384090159480844) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 98531217821735768159698950) (lf 8560226075896518934540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2039929) (lf 981870486713761808)) (node (node (lf 778273) (lf 936852082962071612) (lf 778273) (lf 778273)) (node (lf 12470404365078690807826) (lf 7674647266661679644710) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1958111) (lf 8855220867485170778140)) (node (node (lf 12684976269) (lf 846753699786227720) (lf 12684976269) (lf 12684976269)) (node (lf 778319) (lf 8560199075189475590194) (lf 778319) (lf 778319)) (lf 3244337) (lf 1117015864568119342))) (node (node (node (lf 11476770955) (lf 1080977167783411788) (lf 11476770955) (lf 11476770955)) (node (lf 9224227823600260169882) (lf 120953527566344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129722695761) (lf 8560280150977884684358) (lf 62129722695761) (lf 62129722695761)) (lf 3211625)) (node (node (lf 14429642887) (lf 1004393986301149204) (lf 14429642887) (lf 14429642887)) (node (lf 99740291179273090748661770) (lf 6936723450620822208532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389615707) (lf 105557411659792)) (node (node (lf 1564823) (lf 122608834936902) (lf 1564823) (lf 1564823)) (node (lf 2007261) (lf 7748569350945473429542) (lf 2007261) (lf 2007261)) (lf 17248952513) (lf 8855301932278463594524)) (node (node (lf 167133284139054) (lf 891803990382395400) (lf 167133284139054) (lf 167133284139054)) (node (lf 942187) (lf 9003056040948131495986) (lf 942187) (lf 942187)) (lf 3309881) (lf 1080969471201902644))) (node (node (node (lf 10537246859) (lf 1080987069696573518) (lf 10537246859) (lf 10537246859)) (node (lf 16980091067) (lf 747674509863337996) (lf 16980091067) (lf 16980091067)) (node (lf 16577896691) (lf 8560235120479169036368) (lf 16577896691) (lf 16577896691)) (lf 3309941)) (node (node (lf 10537361547) (lf 1099000914557960212) (lf 10537361547) (lf 10537361547)) (node (lf 59928820162573) (lf 9002839851673342902292) (lf 59928820162573) (lf 59928820162573)) (lf 68727329235005) (lf 123157785034768)) (node (node (lf 417827) (lf 1044949469739343952) (lf 417827) (lf 417827)) (node (lf 51133398278219) (lf 7674692304856976687146) (lf 51133398278219) (lf 51133398278219)) (lf 3260681) (lf 123156979679278)) (node (node (lf 33538661834773) (lf 846774590507466760) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040911015) (lf 8117504242315940200504) (lf 16040911015) (lf 16040911015)) (lf 3211591) (lf 1135039055815114804)))) (node (node (node (node (lf 9799024774) (lf 8043744288718243676218) (lf 9799024774) (lf 9799024774)) (node (lf 9076653869361651826838) (lf 103359999082504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181262891) (lf 936852082492309564) (lf 7181262891) (lf 7181262891)) (lf 3293521)) (node (node (lf 10134659219) (lf 105014500835336) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231151776) (lf 846753703007846412) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121147479) (lf 127550597431384) (lf 8121147479) (lf 8121147479)) (lf 3539327)) (node (node (lf 103914386186389) (lf 1004423674591936554) (lf 103914386186389) (lf 103914386186389)) (node (lf 1513271052884099148) (lf 1044916484390453268) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 2105595) (lf 123159664312336)) (node (node (lf 10994736874783047434250) (lf 122610311331932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709890977949) (lf 9002857882564526833714) (lf 123709890977949) (lf 123709890977949)) (lf 3359007) (lf 9298023799943902789678))) (node (node (node (lf 891803995751956615) (lf 1008923977160769600) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 2039993) (lf 990906273405468680) (lf 2039993) (lf 2039993)) (node (lf 16175194347) (lf 1044938474891575356) (lf 16175194347) (lf 16175194347)) (lf 3195229)) (node (node (lf 1237015) (lf 1004400582834143244) (lf 1237015) (lf 1237015)) (node (lf 15503909063) (lf 8560235083095773691916) (lf 15503909063) (lf 15503909063)) (lf 66528305946681) (lf 95661001654288)) (node (node (lf 188431) (lf 1044938474623066172) (lf 188431) (lf 188431)) (node (lf 16309215443) (lf 7305757421183091310630) (lf 16309215443) (lf 16309215443)) (lf 8658067569) (lf 85767007666204)) (node (node (lf 3154468903) (lf 76971719622664) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 8117504239017405317170) (lf 1827023) (lf 1827023)) (lf 3375413) (lf 123157516566580))) (node (node (node (lf 11476885643) (lf 1080983764853276748) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311931) (lf 134148204101640) (lf 68723839311931) (lf 68723839311931)) (node (lf 111225898279995991999184976) (lf 9003056051943247773766) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342697)) (node (node (lf 101165808402580) (lf 1004411578487455764) (lf 101165808402580) (lf 101165808402580)) (node (lf 129207314768011) (lf 6936741465019331723284) (lf 129207314768011) (lf 129207314768011)) (lf 16980599027) (lf 119852807651344)) (node (node (lf 8191210140627507527822) (lf 1004418179181199434) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 134155184259220) (lf 936839989206581286) (lf 134155184259220) (lf 134155184259220)) (lf 3195139) (lf 1080949679992700956)) (node (node (lf 32439284441139) (lf 1044926379994693640) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990887) (lf 8560136028093227171896) (lf 1990887) (lf 1990887)) (lf 3440955) (lf 131948912148532))) (node (node (node (lf 5301985295) (lf 8855419057754612645974) (lf 5301985295) (lf 5301985295)) (node (lf 1135012671898730652) (lf 7674611223571009454092) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577880243) (lf 1044949469739286608) (lf 16577880243) (lf 16577880243)) (lf 3424633)) (node (node (lf 14698111123) (lf 860290894061338662) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 846758099712180244) (lf 1695823) (lf 1695823)) (lf 114852675792889672121417788) (lf 963875879145439248)) (node (node (lf 10847144907794593103878) (lf 122609640079442) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 138003542139083) (lf 8560181056392919564330) (lf 138003542139083) (lf 138003542139083)) (lf 3195149) (lf 7084369475098456277038)) (node (node (lf 64325524332597) (lf 945853783786012680) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076870068535266164902) (lf 990893079266000952) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443) (lf 123157516746806))))) (node (node (node (node (node (lf 90117) (lf 1080987068085960758) (lf 90117) (lf 90117)) (node (lf 11363716799950764785684) (lf 1098976173398310920) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1621361844068098150) (lf 990893080339775544) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3391821)) (node (node (lf 13892968591) (lf 1135030265761988694) (lf 13892968591) (lf 13892968591)) (node (lf 1581247) (lf 9002812825677532119052) (lf 1581247) (lf 1581247)) (node (lf 68727597867061) (lf 9003002014245277368400) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 15944730714125) (lf 1004423674323501094) (lf 15944730714125) (lf 15944730714125)) (node (lf 131405666967755) (lf 8560181044298291658772) (lf 131405666967755) (lf 131405666967755)) (lf 1153060609606975676) (lf 1135012667535654928)) (node (node (lf 12282290311) (lf 122609640243282) (lf 12282290311) (lf 12282290311)) (node (lf 9224371956382669815962) (lf 93465736839210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375377) (lf 7084387489496965791790))) (node (node (node (lf 1543577607) (lf 9298239979323086733370) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023605) (lf 909835981346619400) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126030764498567338) (lf 8117513251714218213436) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277139)) (node (node (lf 14161436819) (lf 120952655151112) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 891789699281633292) (lf 1630279) (lf 1630279)) (node (lf 16712130743) (lf 1098999263142969436) (lf 16712130743) (lf 16712130743)) (lf 123158187737123)) (node (node (lf 6936696433977169445004) (lf 1004423675128807474) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15101206735) (lf 9003001981259928535060) (lf 15101206735) (lf 15101206735)) (lf 2056439) (lf 136354475212816)) (node (node (lf 12550758539) (lf 1099005860212703327) (lf 12550758539) (lf 12550758539)) (node (lf 15101304989) (lf 8117459203021131530290) (lf 15101304989) (lf 15101304989)) (lf 3227943) (lf 1008919577906233390))) (node (node (node (lf 145136608681988) (lf 1117015865776078912) (lf 145136608681988) (lf 145136608681988)) (node (lf 103916399648939) (lf 1044950569250865160) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040943791) (lf 936857580050448454) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 1237139) (lf 936825694683004940) (lf 1237139) (lf 1237139)) (node (lf 1908935) (lf 1098955282677694476) (lf 1908935) (lf 1908935)) (lf 9445854497302812360888) (lf 963865983540641808)) (node (node (lf 1319055) (lf 936857580520210502) (lf 1319055) (lf 1319055)) (node (lf 133605361377491) (lf 846767996659007526) (lf 133605361377491) (lf 133605361377491)) (lf 17249050865) (lf 7084387479601361141788)) (node (node (lf 1071961176664260750) (lf 846758097832804360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1153045214564941984) (lf 8560235103986494619698) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031) (lf 1080966172666970164))) (node (node (node (lf 15944059559947) (lf 1135039055815114828) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723839311925) (lf 666609716570521612) (lf 68723839311925) (lf 68723839311925)) (node (lf 140753663541456) (lf 111057922883658) (lf 140753663541456) (lf 140753663541456)) (lf 3342701)) (node (node (lf 12349341844) (lf 81370236518420) (lf 12349341844) (lf 12349341844)) (node (lf 1053962173398212746) (lf 7674647256766074994708) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846315707) (lf 864791188308672528)) (node (node (lf 1319069) (lf 122609103372362) (lf 1319069) (lf 1319069)) (node (lf 1108007568553951382) (lf 990883184735125542) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293443) (lf 1117015863360159772)) (node (node (lf 133602945163411) (lf 891806189405683720) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852630117) (lf 8117459206319666413624) (lf 7852630117) (lf 7852630117)) (lf 3375425) (lf 123159664312372)))) (node (node (node (node (lf 155655) (lf 8855301948771138011194) (lf 155655) (lf 155655)) (node (lf 93696104730989123407855654) (lf 990893079265738760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16712081641) (lf 7674737350748855124028) (lf 16712081641) (lf 16712081641)) (lf 3440975)) (node (node (lf 5435957261) (lf 9298276025712291807322) (lf 5435957261) (lf 5435957261)) (node (lf 1581121) (lf 828739303156154380) (lf 1581121) (lf 1581121)) (node (lf 13724918087124272316468) (lf 8560280157574954451026) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3441021)) (node (node (lf 51131384569877) (lf 91266713640998) (lf 51131384569877) (lf 51131384569877)) (node (lf 8781650092566125265038) (lf 9002920916466635718676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1056891) (lf 131948912148496)) (node (node (lf 1908903) (lf 122610311200856) (lf 1908903) (lf 1908903)) (node (lf 68725718605853) (lf 1044928579286925354) (lf 68725718605853) (lf 68725718605853)) (lf 3293461) (lf 864786791067549742))) (node (node (node (lf 2617434119) (lf 123158187835456) (lf 2617434119) (lf 2617434119)) (node (lf 12953526455) (lf 108858899480584) (lf 12953526455) (lf 12953526455)) (node (lf 13429788193594314408036) (lf 990895278289256508) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211609)) (node (node (lf 29139004465157) (lf 7248535560) (lf 29139004465157) (lf 29139004465157)) (node (lf 12027664488512300269574) (lf 7748569336651822268428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577781943) (lf 85765396856848)) (node (node (lf 8117414155484147122316) (lf 891813887665029176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131956429430990) (lf 7674611237864660615206) (lf 131956429430990) (lf 131956429430990)) (lf 2023663) (lf 783712100559470620)) (node (node (lf 1053944579064422538) (lf 666609712007053320) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1826911) (lf 7748542335944778924082) (lf 1826911) (lf 1826911)) (lf 3195179) (lf 8855419035764380090414))) (node (node (node (lf 5033517067) (lf 9298276011418640646208) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150620029098) (lf 7248478216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8855513644349823500462) (lf 990900775847395398) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923)) (node (node (lf 12282159251) (lf 122604942622732) (lf 12282159251) (lf 12282159251)) (node (lf 50033081294923) (lf 1044912086612508684) (lf 50033081294923) (lf 50033081294923)) (lf 1153058410180968632) (lf 1116988373152940048)) (node (node (lf 1269903) (lf 1004423676470984774) (lf 1269903) (lf 1269903)) (node (lf 14832787605) (lf 8560181054193896308774) (lf 14832787605) (lf 14832787605)) (lf 17249018081) (lf 864776895462899740)) (node (node (lf 7583834159) (lf 81371108376584) (lf 7583834159) (lf 7583834159)) (node (lf 942181) (lf 1098976173398622258) (lf 942181) (lf 942181)) (lf 3522871) (lf 927847081589604404))) (node (node (node (lf 9887580933094851559428) (lf 8855401038958056620110) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953559227) (lf 9002677717688710758412) (lf 12953559227) (lf 12953559227)) (node (lf 7852679251) (lf 9003056054142271029322) (lf 7852679251) (lf 7852679251)) (lf 3178869)) (node (node (lf 3959660571) (lf 1044957719029415956) (lf 3959660571) (lf 3959660571)) (node (lf 59928551710733) (lf 8560090972305744085012) (lf 59928551710733) (lf 59928551710733)) (lf 2072701) (lf 1116992771199516688)) (node (node (lf 15101075617) (lf 114355585351760) (lf 15101075617) (lf 15101075617)) (node (lf 23086178390) (lf 801734198066298922) (lf 23086178390) (lf 23086178390)) (lf 3178761) (lf 819750793317351470)) (node (node (lf 133053122240658) (lf 990885382684229640) (lf 133053122240658) (lf 133053122240658)) (node (lf 6912794663) (lf 909828287046959160) (lf 6912794663) (lf 6912794663)) (lf 3506497) (lf 131956428636212)))) (node (node (node (node (lf 1138823) (lf 1080966172667117626) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 909830483788398600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925227) (lf 8560199080687033729084) (lf 1925227) (lf 1925227)) (lf 3211601)) (node (node (lf 3422724115) (lf 105015977697340) (lf 3422724115) (lf 3422724115)) (node (lf 869299194305118368) (lf 9002839847275296391180) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980549875) (lf 1044956066809086040) (lf 16980549875) (lf 16980549875)) (lf 3383707)) (node (node (lf 85837127663780156267462668) (lf 1004406082405629994) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535523155985) (lf 9002947938064399990804) (lf 44535523155985) (lf 44535523155985)) (lf 1007727) (lf 123159127375888)) (node (node (lf 1400875) (lf 134148203995224) (lf 1400875) (lf 1400875)) (node (lf 1567320846287601692) (lf 9002839868166017318962) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3440925) (lf 1008911881324724270))) (node (node (node (lf 11208417415) (lf 1008919579114192960) (lf 11208417415) (lf 11208417415)) (node (lf 1581241) (lf 1044946171204288520) (lf 1581241) (lf 1581241)) (node (lf 7584211023) (lf 8560280145480326545468) (lf 7584211023) (lf 7584211023)) (lf 3359067)) (node (node (lf 10537312403) (lf 860278797688422412) (lf 10537312403) (lf 10537312403)) (node (lf 14430101703) (lf 936825695555420172) (lf 14430101703) (lf 14430101703)) (lf 66528440295481) (lf 123155771523088)) (node (node (lf 221207) (lf 103360469073980) (lf 221207) (lf 221207)) (node (lf 12470512451469747699730) (lf 9002812839971183280166) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1958079) (lf 9297942725255005323292)) (node (node (lf 1548429) (lf 891789696731021320) (lf 1548429) (lf 1548429)) (node (lf 1843423) (lf 9002920932959310135346) (lf 1843423) (lf 1843423)) (lf 3326257) (lf 1135030263077634094))) (node (node (node (lf 13624254603) (lf 123159664312396) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 1098999263142838280) (lf 1548349) (lf 1548349)) (node (lf 7584194665) (lf 990900776921169990) (lf 7584194665) (lf 7584194665)) (lf 3228009)) (node (node (lf 14429905047) (lf 1004396185324437524) (lf 14429905047) (lf 14429905047)) (node (lf 99740291233316286277107722) (lf 8560036929110215540756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8389615675) (lf 5100699664)) (node (node (lf 1826967) (lf 1098987168514957382) (lf 1826967) (lf 1826967)) (node (lf 1810581) (lf 936839987864404006) (lf 1810581) (lf 1810581)) (lf 17248821441) (lf 9150449837458353291292)) (node (node (lf 167133283991568) (lf 936839987327189000) (lf 167133283991568) (lf 167133283991568)) (node (lf 942115) (lf 1098976173398786098) (lf 942115) (lf 942115)) (lf 3326265) (lf 1116998268757737524))) (node (node (node (lf 10470137994) (lf 1117015866715603022) (lf 10470137994) (lf 10470137994)) (node (lf 12953559197) (lf 8117315066942334484492) (lf 12953559197) (lf 12953559197)) (node (lf 16846332147) (lf 945870278205522000) (lf 16846332147) (lf 16846332147)) (lf 3342709)) (node (node (lf 12550643867) (lf 860280998456541222) (lf 12550643867) (lf 12550643867)) (node (lf 59929625468941) (lf 7305757411287486660628) (lf 59929625468941) (lf 59929625468941)) (lf 68726792364093) (lf 1080966172666970128)) (node (node (lf 1368103) (lf 114356457824336) (lf 1368103) (lf 1368103)) (node (lf 104576584825608357357961242) (lf 8117414162626811232298) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293449) (lf 1080959575597154350)) (node (node (lf 64325524299827) (lf 891810587452260360) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577781959) (lf 8560226100085774745656) (lf 16577781959) (lf 16577781959)) (lf 3260743) (lf 864791189114060854)))) (node (node (node (node (lf 872488965) (lf 1008923976758116410) (lf 872488965) (lf 872488965)) (node (lf 1515577) (lf 990895278289027080) (lf 1515577) (lf 1515577)) (node (lf 16040943819) (lf 8117504244514963456060) (lf 16040943819) (lf 16040943819)) (lf 3342673)) (node (node (lf 12013707411) (lf 103360468844552) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231119008) (lf 9002857861673805905932) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121147447) (lf 1099005860212703320) (lf 8121147447) (lf 8121147447)) (lf 85766403489808)) (node (node (lf 88521223348365) (lf 1044957720505810986) (lf 88521223348365) (lf 88521223348365)) (node (lf 1513254010252525584) (lf 81371108933652) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2105591) (lf 1080981565829988368)) (node (node (lf 10994736881380117200906) (lf 1098999263142862940) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16980353243) (lf 7453376416366379712562) (lf 16980353243) (lf 16980353243)) (lf 3490079) (lf 123156979875886))) (node (node (node (lf 1188959098322862084) (lf 8855401031261475225664) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1531963) (lf 1044949469739221000) (lf 1531963) (lf 1531963)) (node (lf 16175194343) (lf 9003056046445689634876) (lf 16175194343) (lf 16175194343)) (lf 3244381)) (node (node (lf 5838659603) (lf 1004403881369075724) (lf 5838659603) (lf 5838659603)) (node (lf 14430036103) (lf 945832894810177548) (lf 14430036103) (lf 14430036103)) (lf 66527500640313) (lf 819750793317302288)) (node (node (lf 778263) (lf 1044957721713770556) (lf 778263) (lf 778263)) (node (lf 14430134419) (lf 7674692302657953431590) (lf 14430134419) (lf 14430134419)) (lf 8658067521) (lf 123155771719708)) (node (node (lf 131403384971431) (lf 990868890009567240) (lf 131403384971431) (lf 131403384971431)) (node (lf 141302345474257) (lf 8560226096787239862322) (lf 141302345474257) (lf 141302345474257)) (lf 3391797) (lf 1080963973643681844))) (node (node (node (lf 13624369291) (lf 131956428636236) (lf 13624369291) (lf 13624369291)) (node (lf 33539064504349) (lf 6936642381429482881036) (lf 33539064504349) (lf 33539064504349)) (node (lf 132507192074449) (lf 1098987168515063878) (lf 132507192074449) (lf 132507192074449)) (lf 3178861)) (node (node (lf 10738647188) (lf 1004413777510744084) (lf 10738647188) (lf 10738647188)) (node (lf 128657491869899) (lf 8560054943508725055508) (lf 128657491869899) (lf 128657491869899)) (lf 16980599019) (lf 15032811536)) (node (node (lf 1318945) (lf 111057050468426) (lf 1318945) (lf 1318945)) (node (lf 48934106587207) (lf 9002947947960004640806) (lf 48934106587207) (lf 48934106587207)) (lf 3219847) (lf 1134992876326453276)) (node (node (lf 63225610018867) (lf 91266713174024) (lf 63225610018867) (lf 63225610018867)) (node (lf 1990891) (lf 846777892263657528) (lf 1990891) (lf 1990891)) (lf 3506491) (lf 136347495530548))) (node (node (node (lf 11745222795) (lf 9150566962934502342742) (lf 11745222795) (lf 11745222795)) (node (lf 532543) (lf 765688908372852748) (lf 532543) (lf 532543)) (node (lf 16846315699) (lf 114356457766992) (lf 16846315699) (lf 16846315699)) (lf 3449251)) (node (node (lf 12550627467) (lf 1004406082137194534) (lf 12550627467) (lf 12550627467)) (node (lf 44535523139655) (lf 8117414150532183326740) (lf 44535523139655) (lf 44535523139655)) (lf 114852565098911132447113276) (lf 981890277923356688)) (node (node (lf 10847144912192639614982) (lf 990907373118521426) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9224371956933029675210) (lf 936842186887659562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301) (lf 819750794793762862)) (node (node (lf 64325255864341) (lf 97862440861704) (lf 64325255864341) (lf 64325255864341)) (node (lf 1908841) (lf 1044936275599753272) (lf 1908841) (lf 1908841)) (lf 3195211) (lf 1080963973643862070))))) (node (node (node (node (node (lf 155653) (lf 9150666024534118629430) (lf 155653) (lf 155653)) (node (lf 11363716799950966136852) (lf 846777889042399240) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1621361844068098148) (lf 9003002001051137835064) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3490125)) (node (node (lf 927837190347636870) (lf 1117015867520909402) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564859) (lf 6936804511016068513804) (lf 1564859) (lf 1564859)) (node (lf 66528306044981) (lf 1044949470007853136) (lf 66528306044981) (lf 66528306044981)) (lf 3375485)) (node (node (lf 18143888187405) (lf 1044940128051331110) (lf 18143888187405) (lf 18143888187405)) (node (lf 8781650092566125297862) (lf 9002902902068126203924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153060609606779068) (lf 113254932774928)) (node (node (lf 15503646887) (lf 1098993765584724050) (lf 15503646887) (lf 15503646887)) (node (lf 1810525) (lf 8560280135584721895466) (lf 1810525) (lf 1810525)) (lf 3178773) (lf 837765193303277614))) (node (node (node (lf 2617319431) (lf 927847081589702720) (lf 2617319431) (lf 2617319431)) (node (lf 1405189058262908980) (lf 936857579513495560) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68727060930667) (lf 8560235109484052758588) (lf 68727060930667) (lf 68727060930667)) (lf 3342675)) (node (node (lf 7748434236364146507923) (lf 122610311200776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687948871) (lf 8117477196528920117260) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880279) (lf 1099005860212736104) (lf 16577880279) (lf 16577880279)) (lf 123158187761728)) (node (node (lf 8117288054694580748428) (lf 1044957721042681906) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16174948559) (lf 1044916484659019796) (lf 16174948559) (lf 16174948559)) (lf 2056431) (lf 138553498501136)) (node (node (lf 15772115115) (lf 1099005867393450088) (lf 15772115115) (lf 15772115115)) (node (lf 139103322218653) (lf 8560181060790966075442) (lf 139103322218653) (lf 139103322218653)) (lf 3309863) (lf 1008923975952810030))) (node (node (node (lf 1138699) (lf 1135030264285593664) (lf 1138699) (lf 1138699)) (node (lf 103916399648923) (lf 115455969345544) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911055) (lf 8117504250012521594950) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 1237127) (lf 76972190007308) (lf 1237127) (lf 1237127)) (node (lf 1908945) (lf 8560280119092047478796) (lf 1908945) (lf 1908945)) (lf 1153058410315284664) (lf 981880382318559248)) (node (node (lf 1564833) (lf 945864779774967878) (lf 1564833) (lf 1564833)) (node (lf 133605092909203) (lf 7674737338654227218470) (lf 133605092909203) (lf 133605092909203)) (lf 17249050849) (lf 837755297698627612)) (node (node (lf 1071961176664227982) (lf 891794094777597960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9445746397716005126304) (lf 9002956961756329164850) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408183) (lf 1116994970222805044))) (node (node (node (lf 42333143932939) (lf 1135043453861691468) (lf 42333143932939) (lf 42333143932939)) (node (lf 68723839311901) (lf 8117234002149041668108) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153054011731804368) (lf 1098989367538155594) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3285391)) (node (node (lf 1269787) (lf 122605479329812) (lf 1269787) (lf 1269787)) (node (lf 59928820162635) (lf 7748434233061047418900) (lf 59928820162635) (lf 59928820162635)) (lf 16846250203) (lf 100060658843664)) (node (node (lf 15100813469) (lf 1098989367538212938) (lf 15100813469) (lf 15100813469)) (node (lf 1108007568553853078) (lf 1044926380263669798) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3318163) (lf 1135030261869674524)) (node (node (lf 133603213598867) (lf 936842186350477320) (lf 133603213598867) (lf 133603213598867)) (node (lf 1892455) (lf 8560181064089500958776) (lf 1892455) (lf 1892455)) (lf 3408193) (lf 123159932780596)))) (node (node (node (node (lf 155659) (lf 9150449853951027707962) (lf 155659) (lf 155659)) (node (lf 93696104730989123407855638) (lf 101162317971464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16712081641) (lf 8117459208518689669180) (lf 16712081641) (lf 16712081641)) (lf 3457359)) (node (node (lf 5435957257) (lf 1117024664016584816) (lf 5435957257) (lf 5435957257)) (node (lf 4362575929) (lf 8117396131735627300876) (lf 4362575929) (lf 4362575929)) (node (lf 13724936101522781798452) (lf 1044950569519480914) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506557)) (node (node (lf 51131384569869) (lf 122606687453222) (lf 51131384569869) (lf 51131384569869)) (node (lf 8781650092016033906830) (lf 8117504222524730900500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1056887) (lf 136347495530512)) (node (node (lf 15637880999) (lf 127550328922200) (lf 15637880999) (lf 15637880999)) (node (lf 68725718491165) (lf 1098971775352274986) (lf 68725718491165) (lf 68725718491165)) (lf 3326229) (lf 7600923345159537033262))) (node (node (node (lf 4765048839) (lf 1080969471202000960) (lf 4765048839) (lf 4765048839)) (node (lf 1515703) (lf 945866977925742600) (lf 1515703) (lf 1515703)) (node (lf 13429734148749317144652) (lf 1044938474623008828) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3227993)) (node (node (lf 1243008891726479364) (lf 134148203995144) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12027736546106338197510) (lf 936825694213242892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577650871) (lf 864776894657298448)) (node (node (lf 8117414157133615890572) (lf 122607895248952) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728595) (lf 765703203366191142) (lf 1728595) (lf 1728595)) (lf 2023647) (lf 7084333436405832597532)) (node (node (lf 1548459) (lf 747674506507681800) (lf 1548459) (lf 1548459)) (node (lf 778331) (lf 909824987169898546) (lf 778331) (lf 778331)) (lf 3244331) (lf 9298140893534214635566))) (node (node (node (lf 9597722763) (lf 963883575726948428) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150620029082) (lf 134148203937800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1974385) (lf 1044943972181147718) (lf 1974385) (lf 1974385)) (lf 3342691)) (node (node (lf 14429642899) (lf 1098955282677751820) (lf 14429642899) (lf 14429642899)) (node (lf 50032947060747) (lf 9003056020057410568204) (lf 50032947060747) (lf 50032947060747)) (lf 2056315) (lf 1135002771930857488)) (node (node (lf 1826971) (lf 1044943972181205062) (lf 1826971) (lf 1826971)) (node (lf 2007251) (lf 891803992932794406) (lf 2007251) (lf 2007251)) (lf 17249018049) (lf 8043645193033766928412)) (node (node (lf 7583686673) (lf 1098959680723648520) (lf 7583686673) (lf 7583686673)) (node (lf 942183) (lf 8560280139982768406578) (lf 942183) (lf 942183)) (lf 3178809) (lf 981890277923356724))) (node (node (node (lf 9887797105876965343236) (lf 9150548944137946316878) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 139101174472891) (lf 7305658327697637818380) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852679219) (lf 945870276863344720) (lf 7852679219) (lf 7852679219)) (lf 3195253)) (node (node (lf 6107144219) (lf 122605479493652) (lf 6107144219) (lf 6107144219)) (node (lf 59929625501773) (lf 9002812830075578630164) (lf 59929625501773) (lf 59929625501773)) (lf 68727329366109) (lf 864793387331960848)) (node (node (lf 319523) (lf 990906273606893648) (lf 319523) (lf 319523)) (node (lf 189124053770326) (lf 9002812842170206535722) (lf 189124053770326) (lf 189124053770326)) (lf 3211529) (lf 864786790262145070)) (node (node (lf 133053390676114) (lf 1044928579017981960) (lf 133053390676114) (lf 133053390676114)) (node (lf 15638257831) (lf 7748569360841078079544) (lf 15638257831) (lf 15638257831)) (lf 3547567) (lf 136354475212852)))) (node (node (node (node (lf 1204359) (lf 1116994970222952506) (lf 1204359) (lf 1204359)) (node (lf 7010591510958326464662) (lf 936852081955274760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315742795) (lf 909830486070214716) (lf 7315742795) (lf 7315742795)) (lf 3244369)) (node (node (lf 5570207763) (lf 76972189384712) (lf 5570207763) (lf 5570207763)) (node (lf 1153027620231151800) (lf 7674692288364302270476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138555110105330) (lf 120953527566424) (lf 138555110105330) (lf 138555110105330)) (lf 3408255)) (node (node (lf 85837127663781805736230924) (lf 936842187357421610) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 62127843434513) (lf 8560235087493820203028) (lf 62127843434513) (lf 62127843434513)) (lf 1007711) (lf 1135020364117164048)) (node (node (lf 10994520702000933650442) (lf 134155384815704) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101305051) (lf 7305757427780161077298) (lf 15101305051) (lf 15101305051)) (lf 3490077) (lf 8855301942174068244526))) (node (node (node (lf 13355901063) (lf 8855365002464456196160) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 945870276460675080) (lf 16711688377) (lf 16711688377)) (node (lf 7449927759) (lf 990895279363031100) (lf 7449927759) (lf 7449927759)) (lf 3391835)) (node (node (lf 1220755) (lf 1004393985764278284) (lf 1220755) (lf 1220755)) (node (lf 15503843527) (lf 9002947933666353479692) (lf 15503843527) (lf 15503843527)) (lf 66528306077785) (lf 1080949679992307728)) (node (node (lf 221199) (lf 990895278490615868) (lf 221199) (lf 221199)) (node (lf 12470512453668770955282) (lf 7674674288259443916838) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 9445859000902036996286) (lf 837755296490618908)) (node (node (lf 12617859212) (lf 936825693675814920) (lf 12617859212) (lf 12617859212)) (node (lf 1827035) (lf 7748569357542543196210) (lf 1827035) (lf 1827035)) (lf 3162419) (lf 9150666020136072118318))) (node (node (node (lf 11476787339) (lf 1117010363385823308) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026805) (lf 127550597431304) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584194641) (lf 9003002008747719229510) (lf 7584194641) (lf 7584194641)) (lf 3260777)) (node (node (lf 12416376981) (lf 1004406080929234964) (lf 12416376981) (lf 12416376981)) (node (lf 129207314800843) (lf 747678909252026388) (lf 129207314800843) (lf 129207314800843)) (lf 8255266875) (lf 113254932578320)) (node (node (lf 1564815) (lf 936859779543466058) (lf 1564815) (lf 1564815)) (node (lf 16443482261) (lf 8117504232420335550502) (lf 16443482261) (lf 16443482261)) (lf 3162371) (lf 9298023790048298139676)) (node (node (lf 167133284139024) (lf 945847186716147720) (lf 167133284139024) (lf 167133284139024)) (node (lf 106994141370981130044981282) (lf 846777890921480248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035) (lf 1135012667535654964))) (node (node (node (lf 3154255887) (lf 9298276019115222040654) (lf 3154255887) (lf 3154255887)) (node (lf 16980123837) (lf 8560036924712169029644) (lf 16980123837) (lf 16980123837)) (node (lf 16443662547) (lf 9002956978249003581520) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 14698127515) (lf 860285396503117862) (lf 14698127515) (lf 14698127515)) (node (lf 100344827939109294114947084) (lf 7674692292762348781588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 114852675792889672658419772) (lf 105558217064464)) (node (node (lf 30239724199943) (lf 1098992666073096272) (lf 30239724199943) (lf 30239724199943)) (node (lf 104576584825608357357895706) (lf 8560136020396645777450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326217) (lf 1116988373152989230)) (node (node (lf 64324987412501) (lf 909824986230177800) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577781927) (lf 936849884811231288) (lf 16577781927) (lf 16577781927)) (lf 3293511) (lf 1008911881861595190)))) (node (node (node (node (lf 1409359877) (lf 8855419042361449857082) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558581) (lf 1044938474622779400) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040943787) (lf 8560226102284798001212) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 14161191059) (lf 114355585286152) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 7674737324360576057356) (lf 581699) (lf 581699)) (node (lf 7986667575) (lf 134148204101720) (lf 7986667575) (lf 7986667575)) (lf 95662008287248)) (node (node (lf 121506572181645) (lf 122606955888682) (lf 121506572181645) (lf 121506572181645)) (node (lf 12396716465226540220432) (lf 1098959680724205588) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105583) (lf 123159932780560)) (node (node (lf 12550791339) (lf 1099000919389798492) (lf 12550791339) (lf 12550791339)) (node (lf 14832853149) (lf 7674737345251296985138) (lf 14832853149) (lf 14832853149)) (lf 3522847) (lf 1080959575597350958))) (node (node (node (lf 1188959098322862084) (lf 1008926176184057920) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33539064487979) (lf 114356457701384) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194319) (lf 1098981670956924988) (lf 16175194319) (lf 16175194319)) (lf 3277149)) (node (node (lf 3691175943) (lf 1004406080392364044) (lf 3691175943) (lf 3691175943)) (node (lf 15503777927) (lf 990868890010189836) (lf 15503777927) (lf 15503777927)) (lf 113643749955258445950943288) (lf 837765192095219728)) (node (node (lf 86441664369572614215221262) (lf 122608163848252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16309248211) (lf 846767995316830246) (lf 16309248211) (lf 16309248211)) (lf 8658034801) (lf 1080949679992504348)) (node (node (lf 131403384938639) (lf 1044912086343319560) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709890896033) (lf 9002947954557074407474) (lf 123709890896033) (lf 123709890896033)) (lf 3424565) (lf 864793387331960884))) (node (node (node (lf 13624500363) (lf 136354475212876) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860085) (lf 7305577262904345001996) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153054011731804368) (lf 8560226109981379395658) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3195245)) (node (node (lf 101165808402580) (lf 936830092729516052) (lf 101165808402580) (lf 101165808402580)) (node (lf 119860593516682) (lf 765693307761541140) (lf 119860593516682) (lf 119860593516682)) (lf 16980599003) (lf 131948911951888)) (node (node (lf 2214830097) (lf 122609103208522) (lf 2214830097) (lf 2214830097)) (node (lf 103367511432038389123694614) (lf 945847188461338662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227907) (lf 8043744272225569259548)) (node (node (lf 92487031301390908245950482) (lf 1098969576328445960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16242262246) (lf 9002857885863061717048) (lf 16242262246) (lf 16242262246)) (lf 3522875) (lf 138546787221556))) (node (node (node (lf 13892706443) (lf 9298140915524447191126) (lf 13892706443) (lf 13892706443)) (node (lf 516155) (lf 8560054939110678544396) (lf 516155) (lf 516155)) (node (lf 16309182643) (lf 1098992666073038928) (lf 16309182643) (lf 16309182643)) (lf 3473785)) (node (node (lf 14698111115) (lf 891803992060379174) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929465358) (lf 8560136008302017871892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 114852675792886373586534460) (lf 123158187737104)) (node (node (lf 12282355879) (lf 1004423677276291154) (lf 12282355879) (lf 12282355879)) (node (lf 8191345281055680184474) (lf 8560226092389193351210) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260685) (lf 1008906383766503470)) (node (node (lf 64325524299797) (lf 990889780730806280) (lf 64325524299797) (lf 64325524299797)) (node (lf 13282196226605860044900) (lf 101162318233656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244363) (lf 1135007169977614390))))) (node (node (node (node (node (lf 286725) (lf 864793388137316410) (lf 286725) (lf 286725)) (node (lf 1499191) (lf 936849882931986440) (lf 1499191) (lf 1499191)) (node (lf 136905372803303) (lf 1044936275868319800) (lf 136905372803303) (lf 136905372803303)) (lf 3359055)) (node (node (lf 1140957193) (lf 1135030266030424154) (lf 1140957193) (lf 1140957193)) (node (lf 1564855) (lf 7453313345080875483148) (lf 1564855) (lf 1564855)) (node (lf 13724936103172250681444) (lf 9003056057440805912656) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3391869)) (node (node (lf 33537050976269) (lf 91266713378854) (lf 33537050976269) (lf 33537050976269)) (node (lf 8191291231262545068174) (lf 909808494495481876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1139548161054572732) (lf 119852807847952)) (node (node (lf 1035927981531652230) (lf 1099000918718709842) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 68725718605901) (lf 990885383758381098) (lf 68725718605901) (lf 68725718605901)) (lf 3195157) (lf 1008908582789791790))) (node (node (node (lf 4764803079) (lf 963875879145537600) (lf 4764803079) (lf 4764803079)) (node (lf 1405189058732695604) (lf 990900775847247880) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 68727060930637) (lf 945859283089244220) (lf 68727060930637) (lf 68727060930637)) (lf 3424599)) (node (node (lf 1220629) (lf 127550328922120) (lf 1220629) (lf 1220629)) (node (lf 47834057990151) (lf 8560199054298754662412) (lf 47834057990151) (lf 47834057990151)) (lf 16577880247) (lf 1080983764853276739)) (node (node (lf 8117414157133615939732) (lf 122607492759602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 132506252353743) (lf 9003056024455457079316) (lf 132506252353743) (lf 132506252353743)) (lf 2056415) (lf 1117024657037197328)) (node (node (lf 102816082649227) (lf 134148204101727) (lf 102816082649227) (lf 102816082649227)) (node (lf 16980353181) (lf 9002902918560800620594) (lf 16980353181) (lf 16980353181)) (lf 3326247) (lf 8855401021365870575662))) (node (node (node (lf 2885787659) (lf 9150666030031676768320) (lf 2885787659) (lf 2885787659)) (node (lf 138001260109995) (lf 120952453791752) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911023) (lf 9002947965552190685254) (lf 16040911023) (lf 16040911023)) (lf 3195235)) (node (node (lf 1499287) (lf 1004423672578670604) (lf 1499287) (lf 1499287)) (node (lf 15570960582) (lf 990868891083964428) (lf 15570960582) (lf 15570960582)) (lf 1121531563521933496) (lf 123156979630096)) (node (node (lf 1826977) (lf 108858027212870) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113170) (lf 891803991590617126) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 17249050817) (lf 1008908581581832220)) (node (node (lf 8781505959233624260750) (lf 990873288056143880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1153045214564843680) (lf 990889780731117618) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567) (lf 1135009369000722484))) (node (node (node (lf 15944059559941) (lf 8043744299713359953998) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570810909) (lf 8559955859918876213260) (lf 68723570810909) (lf 68723570810909)) (node (lf 140753663492304) (lf 8560280153176907939914) (lf 140753663492304) (lf 140753663492304)) (lf 3457393)) (node (node (lf 1946378259) (lf 1004423673115541524) (lf 1946378259) (lf 1946378259)) (node (lf 59929625469003) (lf 801722103438393364) (lf 59929625469003) (lf 59929625469003)) (lf 16846250171) (lf 123157516566544)) (node (node (lf 1581217) (lf 1099000918181838922) (lf 1581217) (lf 1581217)) (node (lf 9076798001593970114710) (lf 7305712387385840779306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211) (lf 9298239962830412316700)) (node (node (lf 102266796662930) (lf 945849385739436040) (lf 102266796662930) (lf 102266796662930)) (node (lf 7047274567) (lf 7674755362948341383224) (lf 7047274567) (lf 7047274567)) (lf 3440961) (lf 1080983764853276724)))) (node (node (node (node (lf 286739) (lf 9298023806540972556346) (lf 286739) (lf 286739)) (node (lf 93696104730989123407757334) (lf 1098979471933243400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1974505) (lf 8560181066288524214332) (lf 1974505) (lf 1974505)) (lf 3490127)) (node (node (lf 82209907356971112272592904) (lf 1135039062526099568) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 96718788228421268288241696) (lf 8560117989505461846028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104933028083) (lf 9003056058540317540434) (lf 139104933028083) (lf 139104933028083)) (lf 3539325)) (node (node (lf 85837127663781805736280084) (lf 1098983323579875366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712209) (lf 8560226080294565445652) (lf 1712209) (lf 1712209)) (lf 1056863) (lf 138546787221520)) (node (node (lf 1908921) (lf 7248535640) (lf 1908921) (lf 1908921)) (node (lf 1567320846287716428) (lf 7305739413381651562546) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3375389) (lf 7896071250339426730030))) (node (node (node (lf 11208351879) (lf 1116998268757835840) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 111056580591624) (lf 16711622839) (lf 16711622839)) (node (lf 13429788191944845590604) (lf 103361341489212) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277145)) (node (node (lf 1243022085866012676) (lf 134155384815624) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12027736550504384708614) (lf 8117504218126684389388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9150697582724241866934) (lf 85767007469584)) (node (node (lf 270363) (lf 1099000916973879352) (lf 270363) (lf 270363)) (node (lf 12470512453668972421186) (lf 7305712385186817523750) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2023615) (lf 1008901984511967260)) (node (node (lf 1400973) (lf 828739301008310280) (lf 1400973) (lf 1400973)) (node (lf 778327) (lf 8117477217419641045042) (lf 778327) (lf 778327)) (lf 3309867) (lf 1080987067549089838))) (node (node (node (lf 10403029131) (lf 123159127375948) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 1044956066809085960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7584211025) (lf 108858899628102) (lf 7584211025) (lf 7584211025)) (lf 3178857)) (node (node (lf 12282159239) (lf 860278798225293332) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385855918146) (lf 1098955282677858316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8389615723) (lf 100059182432272)) (node (node (lf 1237135) (lf 108858899685446) (lf 1237135) (lf 1237135)) (node (lf 1728661) (lf 9002902911963730853926) (lf 1728661) (lf 1728661)) (lf 17248952545) (lf 1008911880116764700)) (node (node (lf 7583834129) (lf 846767993437601800) (lf 7583834129) (lf 7583834129)) (node (lf 843811) (lf 9003001997752602951730) (lf 843811) (lf 843811)) (lf 3211577) (lf 123158187737140))) (node (node (node (lf 9887797112474035109892) (lf 1008926177123582030) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685107357) (lf 7674593209172499939340) (lf 12685107357) (lf 12685107357)) (node (lf 7718199347) (lf 8117513262709334491216) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 6107389979) (lf 1098959680724262932) (lf 6107389979) (lf 6107389979)) (node (lf 51132727140365) (lf 6936804515414115024916) (lf 51132727140365) (lf 51132727140365)) (lf 68727329366077) (lf 102259682131984)) (node (node (lf 352291) (lf 1004423677142073424) (lf 352291) (lf 352291)) (node (lf 1794139) (lf 828755795830571050) (lf 1794139) (lf 1794139)) (lf 3227913) (lf 95662612316206)) (node (node (lf 64325255864371) (lf 93465736462344) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040911047) (lf 936849883469054008) (lf 16040911047) (lf 16040911047)) (lf 3162439) (lf 1117024657037197364)))) (node (node (node (node (lf 1204363) (lf 1135009369000869946) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925142) (lf 945859281344233480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315742763) (lf 7748569363040101335100) (lf 7315742763) (lf 7315742763)) (lf 3260753)) (node (node (lf 5570453523) (lf 81370235961352) (lf 5570453523) (lf 5570453523)) (node (lf 9445602264933595545760) (lf 8560136003903971360780) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2023543) (lf 1098999263142838360) (lf 2023543) (lf 2023543)) (lf 3473791)) (node (node (lf 86322065875085) (lf 122606955724842) (lf 86322065875085) (lf 86322065875085)) (node (lf 62127843418129) (lf 9002956945263654748180) (lf 62127843418129) (lf 62127843418129)) (lf 115457138689183988937637950) (lf 981902372551442448)) (node (node (lf 10994736881380318601250) (lf 1044957723861254236) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 139103322218715) (lf 8117414167024857743410) (lf 139103322218715) (lf 139103322218715)) (lf 3522845) (lf 9150449847353957941294))) (node (node (node (lf 13356032135) (lf 8043744292016778559552) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 114355115524104) (lf 16711688377) (lf 16711688377)) (node (lf 7449731119) (lf 9003002003250161090620) (lf 7449731119) (lf 7449731119)) (lf 3490139)) (node (node (lf 1286293) (lf 1004396184787566604) (lf 1286293) (lf 1286293)) (node (lf 13893165191) (lf 8117513225325939146764) (lf 13893165191) (lf 13893165191)) (lf 66528306077753) (lf 1134992876326060048)) (node (node (lf 778267) (lf 1004423675799896124) (lf 778267) (lf 778267)) (node (lf 14698602707) (lf 828753596807315494) (lf 14698602707) (lf 14698602707)) (lf 8658067577) (lf 864776894657495068)) (node (node (lf 1433647) (lf 945832893064773640) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 936846584934170674) (lf 1827031) (lf 1827031)) (lf 3195187) (lf 9298239972726016966702))) (node (node (node (lf 13624270987) (lf 123159932780620) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026781) (lf 1099005860212703240) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584161873) (lf 1044943972449714246) (lf 7584161873) (lf 7584161873)) (lf 3309929)) (node (node (lf 12416458901) (lf 891794096455729172) (lf 12416458901) (lf 12416458901)) (node (lf 120410416439435) (lf 9002758786880050085908) (lf 120410416439435) (lf 120410416439435)) (lf 8255135803) (lf 117653515960336)) (node (node (lf 1826959) (lf 1004417079669555274) (lf 1826959) (lf 1826959)) (node (lf 2007189) (lf 8560226090190170095654) (lf 2007189) (lf 2007189)) (lf 3187075) (lf 123155771916316)) (node (node (lf 1466419) (lf 91265370996744) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 8117414170323392626744) (lf 1925351) (lf 1925351)) (lf 3391803) (lf 15033008180))) (node (node (node (lf 5301739535) (lf 1008926177660452950) (lf 5301739535) (lf 5301739535)) (node (lf 16980091037) (lf 747674511205515276) (lf 16980091037) (lf 16980091037)) (node (lf 16443662515) (lf 990906273405534288) (lf 16443662515) (lf 16443662515)) (lf 3375481)) (node (node (lf 12550627475) (lf 860288695038050342) (lf 12550627475) (lf 12550627475)) (node (lf 12249124504285802504204) (lf 7748479269057321205780) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 114852675792889672658288700) (lf 927847081589604368)) (node (node (lf 10847144912193109418018) (lf 115455096979538) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510733439179) (lf 846770195682263082) (lf 121510733439179) (lf 121510733439179)) (lf 3178765) (lf 1135002771930906670)) (node (node (lf 33538930286613) (lf 936846584397053960) (lf 33538930286613) (lf 33538930286613)) (node (lf 15503777959) (lf 9002947957855609290808) (lf 15503777959) (lf 15503777959)) (lf 3342663) (lf 8855301946572114755638)))) (node (node (node (node (lf 1409392645) (lf 1080987068354396218) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136309) (lf 103361341259784) (lf 66524279136309) (lf 66524279136309)) (node (lf 16846250187) (lf 936852083834486844) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 12013723795) (lf 115455096930312) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 8117459182130410602508) (lf 614467) (lf 614467)) (node (lf 16712130803) (lf 1044956067077619804) (lf 16712130803) (lf 16712130803)) (lf 123156979630115)) (node (node (lf 121508719730837) (lf 1099000916034355242) (lf 121508719730837) (lf 121508719730837)) (node (lf 1513271052884099088) (lf 8560280123490093989908) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2105567) (lf 1080983764853276688)) (node (node (lf 11745452171) (lf 127550597431391) (lf 11745452171) (lf 11745452171)) (node (lf 139103053766813) (lf 7748524321546269409330) (lf 139103053766813) (lf 139103053766813)) (lf 3162407) (lf 1116988373153185838))) (node (node (node (lf 145136138895364) (lf 9298140903429819285568) (lf 145136138895364) (lf 145136138895364)) (node (lf 94902964506261946789871642) (lf 1098992666072973320) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16175194287) (lf 909835982286176326) (lf 16175194287) (lf 16175194287)) (lf 3293533)) (node (node (lf 5838659591) (lf 891789698409218060) (lf 5838659591) (lf 5838659591)) (node (lf 1035945575865442438) (lf 1044912086343942156) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 141303956283577) (lf 864786790262095888)) (node (node (lf 1319067) (lf 1099000917242314812) (lf 1319067) (lf 1319067)) (node (lf 14698569875) (lf 8117414160427787976742) (lf 14698569875) (lf 14698569875)) (lf 8658034753) (lf 1116978477548339228)) (node (node (lf 855780147877691534) (lf 76973061799944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1153045214564942032) (lf 945853784188928050) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506485) (lf 102259682132020))) (node (node (node (lf 7453250302387237781643) (lf 138553498501196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860061) (lf 7674512144379207122956) (lf 68723570860061) (lf 68723570860061)) (node (lf 140753663541480) (lf 8560235117180634153034) (lf 140753663541480) (lf 140753663541480)) (lf 3244397)) (node (node (lf 12349259924) (lf 1004417076045676564) (lf 12349259924) (lf 12349259924)) (node (lf 128656686538890) (lf 9002776801278559600660) (lf 128656686538890) (lf 128656686538890)) (lf 16980598971) (lf 136347495333904)) (node (node (lf 4362346525) (lf 1004423676739420234) (lf 4362346525) (lf 4362346525)) (node (lf 1108007568553951430) (lf 1044926379995103270) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260675) (lf 1008923974744850460)) (node (node (lf 92487031319405306755432466) (lf 801734195516096520) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7315726437) (lf 7674737348549831868472) (lf 7315726437) (lf 7315726437)) (lf 3178813) (lf 1080977167783411764))) (node (node (node (lf 11745222791) (lf 1080987070233444438) (lf 11745222791) (lf 11745222791)) (node (lf 516151) (lf 765688909715030028) (lf 516151) (lf 516151)) (node (lf 9224480056519836713138) (lf 8560280156475442823248) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506553)) (node (node (lf 14698373275) (lf 122606687289382) (lf 14698373275) (lf 14698373275)) (node (lf 100949364644900102929432590) (lf 846758101054357524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139105067245757) (lf 1080969471201902608)) (node (node (lf 11745419399) (lf 1044950569250971730) (lf 11745419399) (lf 11745419399)) (node (lf 9224371956933029675162) (lf 9002947950159027896362) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453) (lf 8855256906177794457646)) (node (node (lf 11363464596172608782356) (lf 1044932977064558600) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1621357445551800420) (lf 1098979471933505592) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293515) (lf 8043744286519220420662))))))
set_option maxRecDepth 524288 in
private def p18338 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x336233dc3e319b919d61d98d4489b7136c6744669851234d2321c27b1a05190620c8cfe8c6f154423145ed8a9e336a0cbc16f032d066e0b7819a833305bc0cc42a9853a0aa2157c29d055d083e13f820e82f705b40bd417782da05da0bcc16d02f10b4614f82d0841709fc105419582de06520efc17103bd0a3e13d828e86670a8419942ab853a0aaa156c29d05590ac614e82b0865f0a84197433185420cc21bac3ad06e90bf61d882fc8b3317b42cc45dd8bda17722e5c5ed0b9517062f685c0827b190c09e45958c861652302c6430c09183e321860e8bc3190c31b40118bc200422d9c5e10b6516062f085808aeb17842ba45638c82158a31fc6410c7d186632086188aff19042bf46678cd2199a306c6690c1916f633d85bc8c4f19ec313466f8d121a1a31ac6890c69180e34486028baf1a242eb45bb8d1216ea324c6930c91159e34985668c671a4c31946078d26181a2eac6930ba9170e34985c28ccb1994337463d8cca18f2317c6650c5d18ee33a863a8c2b19d430a45fd8cea17f22d8c6750b6115ee33a857a8c571a0c31546138d06184a2e7c6830b9d191634086448aab1a042aa461d8d02187228bc6970a2d193634c85168c971a5428b46498d22145a1eac64907a9191e32383d48c8b19141ea459d8c9a0f522cdc64b07a904f62cd813c8b33167409e45678b3204f2008c5670021158e2b180108abf157c008455d8aba00422acc559002115562aa8010847f09f411f424184fa09021b9c3ad06e50d761d7835c85ff0ec417f42d3853e0b4a167c29f059d0cd615083349a870a146a145ff876a17fa1e3c3b3078d0a6e0b5829a87eb0ecc1fa4d15876e3452698c2851a61343620c8d0c99fb11f467e4ceb84fa33aa672c29d19c933be1da8cee8ca30a2432841c1851207020e3c289038d0c361dc830c86f70ed41bd430787720c1a182c3b906090c2e1dc830a84330a1c10c4251850a0942125c28504950926142824886cf0edc1b34365876e0d921b1c3b706c508561438214842f0a1c10b4cc580f633121afc3b706bd0d861db8360852b0a0c14a429785060a5a149c28305250f0e1d983c287070ed41c1437f876a0dfa1bec3b506f90e061da838087830ecc1e043bf87660efa1e2c3b3078932ae1db8caa8b1719042c580ae9aab032406d45c78cf6171a6a9c43f08bd35460b180da9a9f03cc0914d4d82ce0a626a5cd090ce135260b480e0806f00dc1fb82be9a8f01fc03d80189a8b0e841e14cb781f632da2cbc5ed0b2d350e26f824a9a8310ec21c83dc9a7f0a1c06382148cf319ec33c49ab9a7e3504085810d135535064e38107137534fe4e189b10212286a69ec51b0a461402078c0f100e2048a69dc5430a0534e62a18ce907e20f7269bc3b302d215141e1424d850a09321fac1690785049e0b18149024d0fc61fa83f10a6934d60ce824a83bb05c40ee4d33839a1e5a698c4df049933a62a18ce89a5f0f9c0138d2d880234ae01f8d298cae15ce32085729a4f031c10c424f850a093a692c28509be093a691c0f30251348629b848309ed071614481c49a3f05bc02381949a3b070468dc44708860f721b6c35b06d934660b7804703350f1e194854f078d0a6e2a9829a9a2f022c04689ae9a2b03241b14d13850a11cc23b82509a2304fc0a480da9a1f0a142398477049534360b7804b0335342e09f814901c13426320858a8b1b17842c64d078a8e1412682c55302d60a62681c53b051d02660388099005e0062680c3b9076e0afa071c55301c533fe02581988b6b1a042da40e3876605ac1e340df81be05040714cfd81460d1a106c27f041933ee0188083057d078e0b7817116d1032e00c80cb03c6085a67cc05305b91646344859099ef059c67ac0c901c1136626d84d907b933ce02982de99e30a0c14d4cef89c20cf41bf4ced818e059c11580e099d7135c077824099d310e429a4ce7876a0a14274853499b705ac14d412d88fa028c0f5412b825604fc096442f87aa336c2174ce587d600b4157456d8d0615b2671c43f08c5132e0098072898f132c28d84c699c3150c2804cdf823a01ca66ec4ed05e610ba66dc65b0d02191266cc4ed0919335e20b842c99ab058c06e465f8cea197a669c4ef09193346043806c816302540584cab895a034c1b145898cca1622328c43f038917fe26e837e8bf30ecc1e3446781ae03540ac446188c2147423345a78842017416f4007800e00142d3459f8ca2167a284c5ff1561070e14481c28133045c08d807102b202642fc45078a0e146428445f980e6006408b811b1955169e23681dc86130ee418445698ad2169a2fac6410be917be34085f88aaf155c2f74ccf8bde1946340864e8b531a042d44623819205622e9c5690ba515862b086228ab7156c32845ff858a0b0455045f18ab617c22b2c5650b5d168634185a0837f0a240df45658aca17fa666c5a10d0616aa665c6810b3d16b633a85ac99930fa420040d1819a034400c40cb819e032c00c40c3818a030c00c429985060a62663c09b03d53316290851d033e070a661c47703d533060a08149025132fe0b18cbd818e038265dc143029604a265cc3d903c2061a65bc5210a32068c1274cb58a421464079824c9967026c00c4cb18396073c35e4caf88aa115c61c4cad805e32ae01981589953072c365c1cf0d95329e11680c701bd) (ReplayFast.packedGroup 6 0x124175806c885b1054228842c9c0b0f9c01382ac9c0707f466981070ce234240584da987d236a2700c5a10ab137fe0218069015937f606483609bf7068c07d82489bf305e40e98df78b62168a6fac5670bc537ce04b846f0669177e332866083bf077c2da85de9be3005c0394cd388d6334a6f7c025007d37b620b867a85a70dc41694deb807a37a669483fe9bcf12ec2004dd387ce0ffa037c06f0312374a2cdc5f50b35378e00d8de29bcb12dc1934de3810e00f26edc027007d35f61428287051234be0f481e707b200540c3490f808e01b2484c42100ba06aa482c45307fd10b6172842c8c8b35ec2004419882e1912168c41905a124060e781cd0f1523e637a86c103961c2a47bcd4b0d0523d615783cd066523ce2b085f2919f0f8420086550cca121c1c3888491670f8425a8d2e827b0ec403c813c8eef0f9c15447738096106416941f3815e352c245406f80de1ddc3b98285050e06bc0d9890911e623e40f988cf1b3a23d41ab88f691330f7c229842c8ee705440a28773031e03823b9c5330a420a2448287731212117c2298dda8eef22cc00d88988ee714cc290828905061db436881cd08be1f42037c06f1ba114a63e881c90ee507ce142828703fa07c448788f508ee07a2037c90900de0d5c4878287050a367447a85290a420a0c3bb88f90a0607cc27787d50e821f1e12b87c68eef0d5c03782850a521484141827906a61402037c909050e0a146ce88f506ae1ddc4798101121e105c47b81b3023e22cc480804705e619ec6be806e91ef243c29482850a4223e428181f309de08f43e34777921e14a4299852105120a0c0d689090a0623e40f984ef0faa1ddc14681cb11ee1fc40c7845e9bc304746efc05300e5089e14682269bbb105c68c4ddb8ee6072436e47358e6e1cd412c87409bb30f9c01382ae9baf12e41934dd588de025c1994dd382a205140704dd182a2051406d4dcf84c6190a6e6c27d09a6192224ec259018212740ec821d041a190c2e185e29b971524206845e9a9b11ec6a64dc98936076410f820a9b1b00646a38d8c9b8f01a40ae81109b8b124c68d4181838607140d0818107b935d603c8d7487ab15841ea4dc38a3614ac22f429382ce0a4a074c0ff09d20dfa032c06501d204426e0c0eb09a609026dfc2711a4936f624e80c1041d36e611a8db88bb3171c2ec468f871a1a3a6ddc5d70c9536e62a68cf08d1f097c3474db78936083a6dacdb5180e12e46524db5896a12ec6044db3866e0d7a40ec4d309a220726d8c28501e605626c1c0f3049d32e665c8d8290e72234391831510e5020e2248083061536560608d949b5f135c07746eb843a1baa6c3c0f31b0d36b605a80189b570cdc1b14da39b4603e40f34da9804a05ea6d3c4491b2d368e0968da303d1369626884f89b4711ec1bf4215842a129c0f64da183b233aa6cfca9b010e28826cdc0c11b35367604d81e681a7034c1b24d9b875e09f424e81d9041a172c3264d999a8e07126cbc0830389365624e820c9b27146428e8d918702363e0a583089ad3146c28e8d688b2f165c088468f81d6134c3478110895f10cc2574d8d833e070a6c5c27d0baa159c12080b903ae085a6c4c14b070135ee2ad86469acf05f40e081bf0a56359a6b4c17d038a359e0a7821899c7067466ec08319b917f62b185ae81cf02a4073455d85a617f42ae47ef89ce069412747ed850a359a3e9c0c301c11dd608885950bd51b7e54a808714290c9e19387d30dbe35ec0e781c90fde1dd43f6854f19c51fa62928d68864f0c9c3f44d278a8a349a6c3c19d1a49361606483649b07084c0f54d8182c602dc68881229aff146c29185049afb16043314d7b8dbe0c9c3f68d050fa6073c19487ee9af3129429a4d77859635d621b82fc9acf138c1268d4d88f214d23f4cd050fd91f862a38d4c8f8b35a4292824e8c670e0c096824c8c470edc31143278c660c9c3f6854f02ca1f142fc47db8cde17923e2c3290c651cfe05980188c671b7c3f78327039e09cc3e945ff8aa6358a2f6c0b701bd12be16482fc86eb086c06f43278dbe1fb41d985ed1ace150c39f82750fa6057c13887c504a607243ba8289087e338c6a984090fb6136429a8327070a0e2428087e908e20f740d081c30382052c0be85ff066e12ba193c7db00d20c9c3f0854301d604442c7863302d20dd43f48d73872e0f0a1bac4d705960dd26b8c07905fd359e3f785ed04ea359a6b7c5750cc535b62a88d6382ce358a073c0e7021d03660a1814f01b117b62f687ec9acb031c10b4d038866340a2f6cd650a9e17b43e982790dbe07243ba819d087e07040c58d529ad7138c07b81e504a117b614182330bd935963f78d650aa6359a6b4c19d038535963f78d651acf1f4c0e786de9aaf109c29c838d01da134416584f91aae0dd26b2c16b1ac708cc6784d6181fe0e02347c4f90b2f165c34740ef81de0dd26afc143029e036a6aec2b507b9356e07a83809ab313441ba4d578bc21a326a2c163016e049269ac0ff09d20e02693c3a519fd347605380da81bb031c06e4d0380ee0bf267fc165078533a621f81c299bb11240e14cdb816e036a66cc66f0c950a6e141829a8d33158c2cd469785660d9234ac07b037d1a4e21f81c088fb028c23e81ec8d2319bc27e40cb850e032a344c2871a4d1a1e1448d1c8d070074057468187c6)) (q (ReplayFast.packedGroup 6 0x11241954889896e3272440c3a3065521d60be864090e7199c22c482389062182410c48304462f723d6c30319e5060668d8180885f0f8c217465d83fa334a322c3e31c0510b61ef8904850300cc65c418387be10b209ec281027901e603c8d76819f033c0c14641818e3852310c25f1b8117be1388d868b0f05a467a454d82de1902256c047082e06621bbc37705c1034e25680d28a5b126c1064527833a33c228fc0f506fd08660b18cda806300c40ac41838306086222ec45d011a022c4dc445d946e021c556444187d205e2212c63b0c41106612a82570e750f5622083dc877301dc18a843305fd0ed628e85250a0108de2a6823682a711dc24a414d87aa0cca058c1fd0161051e0a981471a3a0532058c10b09e202c21d9c56d0b0d0dc6053814c85a705bc0dc8640847b15d42fb414d829a0d4416983b9047a0ed44788cf911b6208428f852d11ca130425a81b311da23c4293851f076a0ee446a850309de21d444582cb10c90b4e0a682d304790d1e0d9850285a70d5428f811d0a4e0ecc1da81b30a060ea211ec14d05a60d4c45841778aae33920abc16f07be10620a6c2d31042149c28f83b7029a0ee41a3815709d6140428281ad036636fc45b88cb12c2105c1ef8453117210ac32d865d1996156c11e88bb02ee22d401b88c107ce24120bbc3e9037208240bb423d87be06cc0c488b507d224120abc34705a62084298852702ae147c1d9814d06e2388432281b3035e117c0e1824f084a11744b081890bde243449e891d124e06e411e87868bdf0534293824f02ae14c40e185ef124624dc48c890308a608f40dc87888bdf055c29881c3076613cc47d85ef12251916410853102ae147c1d988c7119613cc45e81ad0312070c45b845f116a17be0dc84530f5d11764d4899d09e624fa212c42509da13c446581b312791096463899909de06cc49b4371868e0b4c41085310a4e147c0a3814d08be10941b888c7133206cc0d78453053224dc1278849104609543f844258a62055c28f8147076a222422988cb036606bc14c81c30f5a20fa1b8c42508a6232c475834f06e110961d9888e86e3258c1b88982868f239c47682d311622084298851f07660ed41dc8cf911b60b9c22f845310b50b760e4878885a70d1c472834705ba0b4c41085270a3e14b421288f1098212d422e88e70a020bcc276886488bb38a4469841702de0f7c1a488e105421912212c351068e17bc16e834711ce0bcc41085310a3e0ecc212845d11be114442d442587660edc16088d906b6214a1a3c2dd068e0b4a1fec42507f910be2768486868f38a4410853102ae147c296835706a613041a3891f133a0bcc497892d0312070c22f891108a606e445780870d910d1e29683570a3e130429383530a0238a441083471232245c17984ed096a21921a3c35706a60d3c410842f096a0d1c4bc442f8a5a0d5c28f84c10a4e0d4c28088210a62117c1d983b906560ecc1dc887312de13b42298890868f11ac150841702de0f7c25a892d1316062417984ed11fe0fa421742dd85a623b41a38983076a0ee416e801305b60f5c68089511042220428f83b3076e14b41ab8353135226644c884c108d612d41ad88cf10a522960dc8df891030edc1dc83e907ce2292169c2d306a6387a436c3e9004a05e2322c8d106a223c4472846b096a1912169c2d310da239c44088da91a30edc1dc83e907ce234401b88d891030ba447888210a3e0ecc29688e5098212d442e486d85a621b4440891b05d2147c29684c1125f0ecc42e491b90da0b4c44082e9069e208448d84b512f20dc44c0491b87660ed448d8986925b24bc25b84b5125924be4ca84bb125d220641089671282220425a895c9283147c29684c0910325741a7895912960ecc1db82c112820d6c440494b8766255c177885c914b243401b895090db0b4c4af89a1104226741f0851f0a5a0d3c4be84c1131612d44cb83b7077221b41ad894b006e240c45280251a5921b61db83b5077221ec43682cb10a9268600d88a4932f0edc1dc83e907ce240c01b894a93030ecc1da885685a70d5c47388db11da0b4c2f7c34d11c10b4e20a82e910420b4c2f7865b082a22624b0c4771277026c0f649258476346248dc37110ad23ae1da83b919f123262ab861d06660cc41e682cb055102c62358d4b0161157e2b0855e904323ac4c088c9134a268441089610a4e147c1d983b51c3e0d4c4cb850106e213b444348eb82a6051c1a780da9193054c0a3835701b50d1e1db83b507720b7416d801707b60d1a410c3b50772208467c88c8904338a471288eb134238b44cb8e3110411eb60e587ac9043246c293851f0766051c0a680b71bba24ec12784f3021a20843a0823d04aa24943aa8d9d04560a5a6eec0b7082e147c1ab89a50cf6196c2d48ddd0476358c13c4e319c4a23ac71685270a3e38be1ab85009c5b38941a988ea9c5701840da4e29876a0ee4171c05d08420b8a713c47703d938960538e1e89eb1f6c27a4e23815e352e6a5848c9c43054c0a380e09c3f054c0a380da9c3b15ec2b74e1b84ee14126ddc4d71b76368270cc1b902f133c627480ff049d08de0b3823719e1385e2a484c89c2b08b410c4e13805a05e2169c04905d20b4a708c5d70481383e11d8ddc8afb16242be4e0d91e60cba705c4b506d13826243842707f9381e21082e080db) (ReplayFast.packedGroup 6 0x6bc399874f106621141d882670906260449b8808930306bc29287ad849e013c03947338a4a10c40b081c90e6626643d187b30bce178c1d884831b9a16f4100878703ae092a0d8c587025e14746b18cd90dfa1acc37386cf0db614fc24d89270bc606cc218851d1ac61bf413d843d0e260ec4324843908c21eb40d888bd0e4906c629284311b9a1344378871d19e203fc1c1805103612036131825d101924b63e781c90ee1239629f89a880eb01dc03a87a290e31fd40e4877c8f1f0ca41df478b90560e3442246e3925a20c2097c51d025e0c3c6b188af10811b0e4ab80728d830c4c438462388ae1154652412f8a3a358c42081690cea04ba302c21f039e14f40e6879111ca1e0a097c51d1ac6210409780710a3a030c0b48cdb07e904be28e8d63108205a43608529195201842998525025e26046de848300e6013c02686230df218141e185f905820d440d98c1106920d6c61446058a3a358c654884102d214a46de848313020f0c1a881b3186104be0e7853d039a1b8c6a58d870f16120c0ae8267071a356c09784fd0f221a3430282f505920e546b046c18a3a358c654884102d233ec67a84831a2614cc1e185f9070a0c8c22581af092a01cc027804d12ae188c06386f90d9e12641ca81b30df20ebc67d85250862093c36086b50d0a1bca360c6c10d86109c356826718791b063c786c09b7b352c0e487b69b770e343844bf797e612d45fb48ff97de23fc63e4d018a56359429281b3035e0d1c23b8ca71a16093c49d4cf599ea1c0a1a3c5250a3a0d1a4bcc25d10151bae37581cf1a01021629580cf1aca021446f8018917b06cc33ec9791a81161e28e8d63031e103c65485870a5219f410f82230dd634cc420467d881e161c2948ca9031e147442083f501be04741d08355036619f46c38d4b0906099c5ee467d839e072441087b68b0f14ac2c388bd0d9d161e2078cfb1952063c1fd851d086221041fa81690b0e037c1d085f90df20d541878499036636ec37f86f50cfa1c0a6ddc82119e936e60e586a89a67031c6a448bd831619023c0c7810f9e087c3fa478183921dae11182210ed51c0610e87808dd734cc3fb46cf8d9e22f438046cf8dd6088c11086ce8dd71bac1934d878ea235de0e6872c9ab70734371878b0d1e1e0a6a5c849039a1e62371c1cd0e351aee37186bb0dd134ce0e687789a5b09d46834d1d9a3a098c13286aa9a3b1adc13086e09a3304fc1e24d138a7e14f437f4d0183921dfa35dc1cb0d7533ee67d86b88a5314a40e781cd0ed933ee36e81cb0da11e763ce81c9105933d636681cb0e51336e08e80da90770c8c45746c3839632c435d86b90d862394362471b8f16109c3cc46f98e361be4361478f83961bd238dc71b039a072441d471b8f1e073c3d346f98df2072c38d4cd98e461ec40e488429083336466d884103921eba66dc1cf19e9336666d872099533364654884703921ed2654cca91a65336666c872699f31bfc36e89270d6933d60e687928e6733cc0e487330ee133ce36d82610d65336e36381cb0df933666548700922f14ac48b83d4836304b40d840cb8a56032c6a04cd3882e1a6265cc34f08fd2466292851d1231325e08686b6935314dc42249a5805a37e246fc5330a62027c46f43a58a4a14741d28e1a9343068c02f499d8a820a3a4bec05912f9266629f828e857f0fbc15f4983983e114c60e498193061d9c4c041b18a4a06c4126897c91cf0254473499787ce10b24a5c01b003a298a019c033129526560138025168d26465b081b91705262e1d483490705261e133884a93071cf43e882650fe1260642482670ea125f620e81aa92f3149428e84930a05032e06780ca8e93095413082630e9125be1f48b4692cf20e46de87f492c70e341c588569043098c410476984c2098c3b4495f82be09843ba89268ecf1d9c0e5873384c2098c399476784c2098c3b3494b8a661494298851d12952576128827892b3106c16f49578a6614c44a8c04f009a05624a5c3f1030d25062698d9b107124fe6898494927b12dc64b493783b23734497c5b9040124b61c588288df70e5437d8d570de9244e1ce8912924f057c130828e86870d0c68a492399b213da225c3d907b6112a48fc5bb04192476207846092370ce41b1467d8a7a120c213867d0979246624985008d0b3734269825f0d0a13da48bc2b312090f5622283d485ff0c3c17f416b82d636e2489c33d0a3d24460bf8038899308e428e852b08221322486c3391a29241619c835e878f05a41e349038472385a47fc4b718f123ee1cf8d5a91e31df40ec878691db09fc6dd45f58bea233a475c13f06fd239e2b6855891cb135c6cd48e1872e0e0246fc0a102b11a4634885e491b713cc2778c0491b3295451982eb137923560dc88cf199a1532469c095191923462418c3c919f0fac70948cb828217e2122c0a10489231e0af82650c8504be07685971b49044e089812f0229164e24185390b26165433c868d1a4213f428884530979230601b8cfb037d22f6371821f0da122ee07f82508b7716ec2e2487380f621ca45cc3e910da167e2cf83fe8b8317043264245848a07b245bcc8708a6322245ac8b508ae115459248b59622114c58748b1999a05e22fac5a50bea3392457c1690bf12246566808714ad21ce02881be83eb2b3453381f5150119f6439867c9117))) (q (q (ReplayFast.packedGroup 6 0x5846e787a30bce17ac33c860f097a0fec1b2846105460bfa032c02f12f214746b181230f2600bc21e8833010a24b40ed88710d8601d4019806502ba08643a74065905610c410f8839090603041d786a50d46126c13f852504321d3c133878b00d2023c6b8860b0c12184431385c70b2216641ae89671b2a039c032811501da37cc0ba80ab0abd023e415874f00d21e2c1d786a50d46239415382a501ca160c2c786010cee023c0738065022a0bdc25e801d085a156c2ac40e59056181c2b38d7500f20394164883d13163582091c51d1ac6021449681db10e2087c24d827f005e10f403a86c311ca149421881c902c2373c3d287a3081e179c2f585e3075e030423085c70c1e19242b3852d061e0bf407281d7059205c4319411f82e20932042c02f087a14746b184310a56047c091822d1aca075c23e8cab03b61c4c47287250dfa1b6c3788719076209ec11182630906134c24c8084824714746b186fd0a3a358c08f8cd9005e10f4218853f0e261c9437386db0de20ec41318122823f00bc295811f019308b40648d64823f047c017852b121a350208fc51d1ac61bf428e8d630d9e076c017843d0a4a14fc36d87130d8e1c6437380c1023e09bc359892702be179c2f585c7027a365407281d702e306b4128411f8e321b9c060851d1ac600bc21e803303b61b6c39284830d8e1c4c3678525023e057c10c86b2823f098c6e785e70bd616f409e81b1040103260f08d40806714746b180c7023e336449681710a3a358c019811f19b2031c064851d1ac610c4496834b11ca2024361894110e10d2e0e481610d8621c43d2849d0f0d047e01980c7005e10f428e8d630862336436d811f04a61bf429f87130e4a1b9c37883038762048e26985ca823f05040a48051023e02dc091411f8a3a358c063803319b200bc37e84310db610f413d87130d661c9437388bd0de100ce063851d1ac6047c66c8781006505c610f8870806700bc028811f018e00cc0b8819108b6255a08fc0510606094c063802f0a3a358c36781ad0b0e0b240ed86db12f210f4292811e83b714746b18cd882e3031c028851d1ac614941818253035a05c41a58cd910e2076c24186c2869714746b1892c82e301442928303035a031c2c382c904a600bc0c78461061e086c21e851d1ac605c2181c1b505bb068c061417199b21b6c08fc6e7029209440eb80b90a5a076c2e484830c1e1b346ba8714805f25f4017851d019f05a433a402f8a3a358c067852912fa05a402889a902e200bc16e841d036a05a467f811f01b50b7628e8d63195210c406480c70df204bc1cc83af0a6e181435d881d0b960b7440541718a3a358c65480cf0a5226a44be816900a204640b88279036a107406480c70df204bc13f8499075e120c29b81690a3a10c41e18385072a181440e892282e314746b180cf0a5204644d4897d0df605c4097420f9526021c50741db843e02e40a4825103ae14b42dd820082e314746b180cf0a5232a410f849b090614dc4be816900a214ac2fc83c3070a0e541d283030b0e03840c780db014e0d541a5820511220d8c2dc85bd0df2170c34580c11b2a083c27b84fd02e2076c1f484d1099e114c1ef83ff0d4e35ea2c3c149029e017c061430388360c0c16d43a58a3a25f40b483c3019e01440d181ad0186036c1aa8d9e823326a43b382671b0d033e4be81690a3a358c02885330a6210c42958cfb0d0a170438f83a519ea09742698587045a031c6b280cf083a06d466a8119127632cc0ac807d0895161e6548d1319f61b3c09781d90b9604ec09b85870a591c7e28e8d630d0a25f40b480510cea17046548d1319f610c467a827909a606d420e80c9018e1be43678d9b025d1a1628e897d02d21bec33a86848df705a41168cbc8d0b14746b18ca919f633d4028802f0d0a24dc689897d0d9e1c7c67c892702d214742fc83c30df60c8c37b471f995204bc24d86cf19f633d42418685126e344c0b4851d0bce179433c866f097a0f0c1c284f709fa134422983950e3d25f628e8d63108110762998531083a06ac4be805502b1172e13e849b043e076432685cb0bba30a62968c1182660902017c5250a6214ac0b180f304de360c091824d034602cc39f80c3005e36c24d4cdbd039e352a017c02f0102190422581ea8d0b1a1435a45c18b821bca4c0cac305d631921ccc39919fd25e6187891c92330e6c48c472b83921caa348c38d0d2122f61d888bc92af345c5448087140d24de68e87038e06099c36848bd89a614dc24d81d90c96175c31048218a560d8a0bdc02d02f51bae6e3882a8d8721140e487b28d77098c4bc46859b721ab22e0ccb10dd9161e70885c48363075c072824c825f1bac35d40858b820802028c05100e2030c10c40518362031c02881690d8501460d9812f036214ac1168d650a4a350423b8d3b0a3a358c66c8587025e20843e7884509061d3c13388e5087a20cc1d881b1045a14ac042813f1aca149421880730f160144127815310122f7461d84b30d0920860d8822d0a5614746b18cd91aca22f449681c91a02054c41087b2917b14746b18cd9025e14ac0d8822d1aca1b6c45e815310421c92042c0c7045a255c042463389a613443c386330f5106c60d883c7025d1cce12d825d0ea906c60d9812f117a14746b1812f036224b466c8871043e126c21e843111ca) (ReplayFast.packedGroup 6 0x25dc20a89468b170ebc187805b059e157c18d837d05860ec42c5861f0aba227c26789448b170ebc315836a86fb2634163897f0ab20adc15a88e909c20d4c1be837f05ae03e202dc3b1059e157c1d7886900b60cdc08a82b9058613844c6897f06f615641a988e880b70ec41d788690abe0b3c19b811505760ae416184e1131a25fc2ac88e906a60dfc02d80f981f200621b0c0c907b9045619b81151b660d8429184a9029203441ee82d90705157e1d883ad075e0c3c2af85bb10ee21bc2c5835f86c20d7c0a7852b061516ee2dd8599875e0eb42cc45bb8abe3454187851b115d166618785990a9e21e40718837039e1c5a2ccc3af075a0ec441d886686bb15141ae455f861e157c0b483490781157e1d683b110de0ebc43b830f0b160cec48b83050616015c2e04367829e0d9a272c719062e214a183c305060e14946c4437d86f60df42928d8e872f15141cb8d19023d138627084e507b91056013855d063f23cc15543198a86118a167c31b082a11441d883af063e0b3c2cc82ed084a25dc25a83190b760da2167c31f082a114418d83b1059e157c4bb895b06a6238c2ae861f0c3a184c335831902ea0bc449988c50242377a2afc31b096a105422883e10ace18bc32a8404863f0c6c20a84510bba0ec418f83190c2e18bc2b3431f882a0bb418d85dd096a11441f0831f0abd177620a85fb05da17722fdc5dd0636105422883b1071e18e430983188bbb0d244c445c1810200622ddc6150c5916664c4897b0ace163e259855c8abf22844518567069218a42af889e882b263c455831b075e12d41b484150c61162e1d883ad075e21dc159886e8b07003403542cf87620b9416783190943184c2fd431f8762023418f84a10809159e1d78e0a8abf18742aec3ad075e11ac1974425875a0ebc235838f084a0cba1c7c3ad09da0e3a267c36b004e18a42ab82aa8637133c477831b130a264c2acc3af06d61354259c61d0c510c6e18d834909650c6e18d88ac8a6318bc2f9431b87620c6c30d84158aea023400042cf87620eb420a82ce8637023418d452987620ebc3bb44d5875a0ebc04a8330899f0d4c4d38455069e135407484cf075a0c3c42b88590a9e0efa26ac34f134e14a430f84d48a53133c1d883af0be2184c18c845113460b0c45689530a2f009c15544d5930a0eb41d78331065e37cc048846903da24a2267c4d5099e259226ac2e5134d133e25984cf1bc22332267c2f1134d12ce4cd82ed134d128630a865283bb11bc0ee449f8976101224ec01b007911ce0c780de88b7152c1fa443989de0f8c215443780ba381a218c169078110766568186881735340f444098b4e0b7c03d81c287e711cc2388534874b128424f83dc873310fc6e5436584621a221aec3a1077d010e1598697029e0c2a020c40b1c2d0006021800100810d2e1f985348687087c09743039a22049217fc52919f50bde2a583c285a308b465f42a7883e0b6a152c5e70bc6171c2ea8c1104190a8e1d38506850309d43f0427f8a4a146422f427d8a4a1464101845e841f146429184c08407102426c41db82d2152c2fc41b1804e114c1ef83e71bd505d61f1865c82e3007c322413d813e0a02091c4a51235047e26e88e0822b129448240e7886e35c2072c4e11225032e26e88fa8193129448640bf812a162a05dc41b05b502ae0a4837e813b012c168408f804e00945364085804e00945a640798936082a03ac19d01e609bc1274067813a11fa032c3eb13490146045808d138100ce1318691124d00be01783c7005e10f4028851d1ac61494295803300f208b40638d6503ae0194047847d195602140ed80cb008a005c7138d3b0a02094c1c2892d00ea019c40488330e9e02ec2c78979015502ee07583850dd502ae29284310baa181c67582fd019220f2033c075086214ac13d81c902c214fc11187870d3e1a843d1872f0f4a249c1d880eb0bd6178c6c5856712be183c26a84d7017602fc045806900ce157417e408580a200cc03c80c700ca023c017822d0a5635940eb86410a3a358c29985250a62076c37e86db0de21acc6798d390a7e088c0af828f0bc6175467589190e3901e601789790a3a358c0428871125a0194017843d03b63504072843b087214ac03c80ab1071023e0b18277011d01e628e8d63010a21c44968065005e10f401981db1a82039440481d90f2620cc10f8d950b92183c4158079123220f2072c21f093610c429581c902c214fc3c387a311e209541d8828f11da179c3d485c71b2a0d0c3d2408f883a06d2042c065006600bc21e851d1ac610c40ed87130dfa1b9c36d86f1076214fc24d825511da1c7448c8d4080cb00cc01782710cf900ce028851d1ac610c42958033010a0194047822d0c8235940c581d708fa054c6558cd911ca1b0c49684831122083c11184b3101220e413e825d09a60ebc324864d0b7217741018621014e33543a740c9859203f41c1408f8a3a358c0198065010a00bc21e843119b22394361892d10e2126c10f80c9011e2024419825d06050326438821f0d862394218834b12822022055c90d07b90196017852b01920214019802f0a3a358c0ed88e50d8624b4438827f0936087c032808f0f2625e421e851d1ac620cc1d888e50a4a10c42958821025a0d941518d710c1a145c268883d01fe047a047c483087a01d4218852b0392)) (q (ReplayFast.packedGroup 6 0x7c5dc8ba906a2017402b8bbd176e2da44fb84b503e607ec5c8818908c22cc40df8334829b05341a483d5177105365cf82c11769018e098801f05e20bac0318349029a078c180825913f10c061f383e3053a011404a846b05522eb402e89fb16d6009c0b78cd2855311ac1f383e306b612d4199861f0c3a156c3358e0883c7078c1df801113fe0b144fb41e3976a0b145e1414d80c60d241a88bcb178a0044501406385e20bcc5dc814d179e0d344fe8bc700c62f020a6c2f313fa0bcc1788bb9003e0b141548bc68263007c17882f3029a04c41a4834d17722f3c5e382c1063e2e8a098c1e302620c041608b9e8603078c098814d003e0b1412c8bc2826305340988413003e0bc417582f305420254180836f004e0efc5e38bad07be0f9c1a8842117962dac235816f008e1a621b7c30105822e82180c14d05e60dbc0314011812a0a8400f801080c70254150801f05820ddc008c02706b60c041e983cd055e17dc2c68575002202b4031803a86ef2e8c1a88ba686df053400f83e302e211ac16082c506022e545d284b503e607ec5c78189165e114c45c81ad03722d9a180c095003e009c1ad833307e618920f1c14d02620f6c00f82f105d60bcc5dc8ba9176a0d442108095177a2edc5b481e307c611ac0238301173a0b0c5dd84b503e607ec5c881890d0e11845988335810e114c0dc86c886030a84013835b00221894199414d85e227dc179813113fa0d241a8841305d627e44fa8a0313f60a8404a842107c611ac16089df058a27cc0b789ff06b60f9c0a6413185e604c418089fd069227e2180c2f305d60bc409883c1003e0cd41a88349177e2eac5e282df06022e7c16288b317850cd617982eb05e204c41e08baf17820b7c1a6837706022f1c5d1801f063f0b14154c8b3179904c617882eb05e602540988baf17720b8416f836f05f20c044fe8ba3178e009c1ad831e8263025417882eb06a204c44fb82c50582280c4fd89f513fe27cc23582df07ce0d6c17c82a9066504c61a88095003e0bc41758131175210f45de413186a2025417882eb05e611c4013841508d60cd45d683bf05c20b7c1f3836f05f20ab44798130866b02541ad8335066623cc6ec447185820d4404a801f05d62e6c5d3843d85c20dbc09886250b1a15d46ff4415804e2ecc5e582e105be0d6c1b782f9063f0c7c19842a98552187a1bbcbb306ee2f3a1f9c58d0aea02b4034803a87ab0b045d143c197722ea41bb8bb4877f2edc1628bc8866b0b141608bcd17622e941bb82df05c2009c5e182f906de02541ad831f06690aa62f882a886cb128c1b243b784660a4a1d5c267090613f21bec0eb04be04421b3c7350e921ccc3a1435f837221b219fc1b909590cf613a829886370edc6bc41f388d602540f943078a22090214ac55105290b5626f8d0681cb097407241dd812e0772167c3d705b50aee6a0845e856f38040bc42b387d20ffa148c57d015d096604381b0842f0d6c6ec4137812a04c62358334822b22c40cc40e5843e0764269848301ca24ba07ec16901b503e62a8845e81cb170c2ea8c2880b7016c1a8830f086203941d883ad10de0ebc43481150572138415d805b066e0d441bf80fd01f1045607283b1075e21a41d6811510dd048e2cb84f681cb0394091830f0085048e1d7813101ca0c1c43f854301ca04c41d78123060e21fc2a4849500b504c609880e50a32016c1878395078204fc15b413181ca0eb41d7830f0262010c43b41318b320c3c02180e48247039409b85530a8a152c091805b08ee146c2408515075a04c428783af061e0b3c43e883710f610c41c28259042e086c1108d650ffd09661d683af04a6099412c875d196a206210bc4f70fb6266209bc123075a0c3c072851b0a3a016c23a83af10ee0acc09b412380b611d4072851905aa03a41bf851f027e052418783c100b6124c23b851b075e048c44188530ebe1f8c40d838d04ce248449a81d904f22004148821685ab0d4402d42cf81ca016c23a851b1a2904de1b3830a81cb0394159830f01ca016c1a6835e81cb0b3c02d83ad075e0c3c43b813701ca220c24984dd07aa364416a83dd06360ad4185431b875e0b3c02d80e511060eb443b813709ba052c15bc34d06fd039616783af01ca0ada183c3af09c9039609b82cf075e0eb443b805b061e0c1c3af843d01ca03d418484eb092a101c232430989c20f7416a8380860f0c3c21e84eb026e0b3c1d7810106120c1c18d863704f10c6e1d78935071a214a183c3af00b60b3c1d6887709d610f40808307026e34d467382d5074a125209bc2cf075e0eb443b839b073a220c3af81370613099c3f1413780b60b3c1d783ad10ee0e6c1ce875f10a6220c1c284810a2a04dc28784f70d1a16546e38718860f0ebc3af8883075a21dc1d5847107e61f8c673828304ce09e444942d781fe13a412642cf861e22ba02dc05b061e22bc187855f00b60b3c28d83951b5605041e040438a3a146c02142cf861e016c2af83b1075e0b3c1ca83bf0a9e21ac388831710990b3e167805b0abe0c3c1ca83bf0782364c09f814305aa33bc6ae830a859f016c2af830f0a3a0e541df42b789ca21fa02dc05b0abe0c3c1678307056e0cfc19e801907aa0b5c03e8308860f0cfc19e834907aa0c1c18582d70b810b3e02d855f059e0c6c1d883af061e0df4161858b1142) (ReplayFast.packedGroup 6 0x9943ee44ad895a20c4133874a895b0984256468b88920afa324c52b0d15107e04f8648883710ec1fc42db85b6106c20f431386260c5c18886d486271b7418987de8e670bc41728aa48e3f306c557810716190efe1df8718862b1c24427831510b50b8e17189088e3310dc16b890885c70b5c17145859a3607122b2c8c90b0915362a685650ee5165e1c38596834f01ec0d34717862a340a2c5c0c50b15003e1f0800e875714dc1d5430382c60c0a38ac01903cb03dc0f2462782c603c431347118d0a09e237ec38306920e02375c9870ea51b0e4c08c9c8d77088c10f87f28d4f06b44ae41e583ca093a324c0a102b114d64178483106113de01283e9114913d61758be8883313d420c87cf04b6202220cc41904c21f0227ac74f08321d1a261c53b09ea190a206c7b30efa1ec43b880e50f0d07960d281e50499097e12f87bc86c313dc1b0440781a20d8a02cc0590355080e101853486f310342a186491b86101c26184db06f101960dc806486370c6c29a46a591be079a351c5430a091a862928504848b0a1c1228d3e8d3f0f84319459f87be0fa434b44a187d2167c6d442fb85ca2a9a0f9c01d03e5027617d831d0942027234cc027004a2ce2058c3e101611a5e6f4800081b303640df44e784a2138c27346918a561474262468b8a461a2a260c3a509811a2e21184a68d0b13a445d44b7957e12dc561467d9b5a036a254c0c500710c6e18d84a907b911962a7832908c903860a7814301c1139e27383dc8cef233c51543779b6a0dda33aca91150e0b9c54644ab951612d454744a78956129c1ee441f883e14d232ec12d1bf919360528d468c8f191c3268c3b097230b2326c4b7097630c2324c5210a66117a323cbdd17b212d45ea44c38986372a322c18901bd18e61f48b3883cb07941ee430d861a0caa31bc08d136118ce01283e91bd5051e0a38186824703b426881228c63114c640462781863352312c221064d1386270837a8c43042c27987408c3713cc2788c888c2f03a448446018c0207aa309c47d1a6a33f2148c01f052201b207dc0fb0c2303dc00c460d945e096461f4287850e031c0ac41a7834e03ec3e2460b8a8a35ca0eec1ef03b9181e1f08cc886e301640ac403186e200c21a5c3710695102e1b8840a8c0b0dc44a8441d86e21072300c3711a9917ee1b887ec89b70dc426d409986e20262233c37108cd14d61b8853482b30dc40ac45f7896a0f841ad800f10a9078e04a829f02da012c0f1415788d6055a2efc46903d908f611e85ce86e338841b88e1e829b011c0b78025029914c62e7853106d9077610481dc8bbb0d6c2e788f31ba90dc60c783708bb300fc1d9c3b30159173e1ad8ce48b83058438445bb8ae60fba040c027010116de2958dca8b33346c6cc40338446120c213803281030d6c04a836b0c52155c30e88f480fb01f40408dac83e707ec0f943f18a86117a1bec15d071a0df201ac0c301b500c601a803087db304c1738c32828f0fc41f681468b2f14e42138da4898714ac28e84c282830e541e181411b55101613b812a8807115c04680010aea19641e4c4050792100a1f7c01d007d0d2e1f7834a80870c8c021883a8533179c2f185c70baa0a622c6cded0bbe10ba183c265060d0fce14583f28b1701fc488405b80b623722afc05b1139156e02d89708aa7016c4b6455180b624522a4c05b1185151e02d89728a3f016c4aa451580b625a2287c05b12e913f602d894289f7016c4b540338a7600ca27bc2550e651396206890289a733744604441847212521cec05b126103d607a839d1a8903be2698387059603ba1d1c38b021d0c1e1c5844085330c1c106413f849204fc14c824a824b05941d1812489bb13f428584fa896711244ac44ad84c61d6a12fc25f0fa9128e54a8c1b02122bd2247cccd1a19033e2a280ce88df0c0422f433d8a8e0cf204bc36d06b6025c23784b3066511fe20684c688e308e406f410f82be03b4087444189a214ec27b43fd8b6e173c11243f387fa0fca21ec5230a3213120bdc3eb02f50a6628c829888432b240438a5286fb01a41be44158a9e1e3a203c3d9080e0aea118c23101b90ff6132836687e70d9c3a487c687b709bc6a743d581f626821e9c51908fd0efe6d38959077d0f0635a81c90e610efe2d381c086f3123c1ee4377911232621b7c7eb111a200c44780e5103d0d86133880e868b32bc4c143358f3a1c2a0ccc1b9082e11040048198863f06e456d42af87b60aba15cc2b906c1033615c80cd06c60d141ee4301887e00ba15bc5431aa50abe0d0868684bb09740ec8da10bb23652154c08700010a9e7068dd884b3006c12c414d8ac616bc19f4131847a376a031c379054d015e02b82f105e6018c162813100ae0bcc0a68aeb15d22b9c1ef82a915ca003c1a88aec8553015c179834915d10536162813105e60d5c1a98bcf179a2f1c1f1800f069e2f02007c35b07ce0a7425a846b0552003c00582af0be6155c2f886650c9e191c1fe84868263015c179813105822b841a98ba282630bc4179805700c72ee41a98ae280af0bc4031805702622eec1618b9c82630b141608ba480af0bcc17582f10262018c0a680950542011400f83df00ae0b044f9837717362e8425a805d03e62d9c0fd816f171e062459783e9004a078e0dc82b680af0f7c1fd82f305d60bc40988063029a)))) (q (q (q (ReplayFast.packedGroup 6 0xd5623d8604830b013404d81af0366342c070818503ce0a1c0b48840830b093c0c284e3198d01361aa8219016e01340d781b31bbe0e941a183570a0e0f2c3d443a58c9235921aac04d08b6210219ac7510fba1ab210cc0b702a21d2a08ec8f912020cd2026c355036606bc4208de1023a05441d08cdf0f520464026804f02d20a1c23382190d22152c26283a5087a108a10cc2ff19520d0c2418bdc82a311fc0a2852102a217e40aac289050621020a8c47f0a660554290814506a60f0c0a88ddf061905460a8821888ff14cc290845f0a661484162846287971df45ee8bd709da2f6a0f0c3cd0796379a0c2c2490fde07841ee8185094d03c60b180f10069100e05b83bf9aa203140b183f307b50a3607d85fa84af03ec69242118a36084430041f78fd219a20f9c79d03e61d1412a873883e7095c13087be80db12ec2014067897207ca02bc067036606b45e98a8316da015c20b8a030036021c48785770b0216a4331833f11322ccc0c58bd080cf2e644028b9300da2a0c0d78bd316da0a341df8bd103162ccc0dc829300ce1db40fb8aed06a62f3c28384f30f31019e402806701b10efe4028b9300da2a0c5e9845305260fec5cc828d035e0efc13f8d3b08fe092c5e584bb064e203442543bf900a2e4c1498b99051a2f4c3e881f715da0d4c5e7850709e62122036ca031c562f4c043801b1732127c5e8818b1666203c2b7857b00da0efc5d9480f804a378a24fc80517260a3404383df08a607542d98659093e2f2a402ca0317a620140c78bd107be06245998453117206bc0dc8b6c900b2a0c5018bd30312063c5998bd1010e114c2cf48038f7a36bc3e642a384ee0a8c4018351024d200e1ab82a384ee0a8a400c07100690e9e1a9850682b30e9c0388163031e1f4a093c127043104f607f8685027a05623b1c76310b91ffe2638de48fdb04b40748da282af0a840ab47eb85961c5a232c40f08c9066e20b819a822b0fac08a44f98a7613e2350c51d0d411f960b487d282830e5419b81410786148c47547c58f8a25bc62646e38d4a1ac41c386b6888b111437143d38a360f4a3f1cd3105ae0ea23f0cc8d00222c9208ac1b9005a04523e2c3e707d62d7a32ec5030cb915f639f8d5e8a071474292850288f3144425e441f831206bc0df429799162ae41798c8c838f107c0e342458afa02b2115c22b1a7e1a2428d8479048a0a5a3c7ca5903fa272a3c5c78f1a1e1252312c21d04462012225c6250f75071e0e3844b0c011d7e3fd80e510251cee25d893c85bb0f8416e448785e60ba4631439382120e4a16ec4b5090d05260a4827905ba094236fc73b0fca0e243eb465d8a061d7c36f440795662c440838c1e8677005c19d840681a7034c32e46018f8a18023b8c82b0e1207243cd47659a16038402f476186fe1aea2c2c0c71aa107966af85848357005c0f281aa8eaf146c3c546bb8d761d5c3b283870ec118461248dfb0c211c7638e8709070e1c92399c16300691bb63768770816702cc037471f8822131a27bc2ed0e6506a603d81a886ef114c27b41238716048a0a6c01b029907a610d8376814307ac05081e88947128c38f46ed811a022c4dd40dd845a0372297cd471a36070a04cc1cd0dd901be0b9806f0131101628d852e874f0e9c20247638ec60e24442436391fe2fdc25c84bb190d034620380d106c50d0e17f834319511d566028bf9096a30023a6c35301bd1aee4b186ba8e9701cc027804d08cd0d861b083268dc71b8c3a546a58e1e1abc1c58706888b1d343528754860b0ad422283048fbf1c3c41881cf10c51f760e78d768e9b0e241c6883e8d4b0e1c3a644a38d4a128a3edc1cf0e9501f603e830a837705fc0dd47c782fe3632186c2c106191a566d386948f8b0a140f347c1833e1dba34ac69509650d8e28d83628f6332a417f84830f5326a467a47a58d0e35ac3b74715827e093c27181ea8d77217c1c48886829f0d040a746a58216043452f405d9212017438a440b8d7600620decd2f081606f435246e78e461b9c36d43418d0e0d043b7cd47037d06ee0dd8d8c8de31b4c3ec81cd0edd1b9e39286e701ca1bc23d1c7f910ba2044072885e8ee32abc0438a388ed31dc43f581cd0db519f60b4867c82cb271c0438a6482330bfc08c87028253152c260405982ca04a469180588d2b169c34a46eb8f9e073c3f546c18fb2193636981cf0f910fce03881630e7e00d218ac18900cd0c461888314829f06fc0a5814f0c99019e0e08687037e14ac2928d470136019a1b3cd4703850d863b486ea84bf097c1b383f306c1097e1f9825f06cd0c46360871306221c823cec7c90e96096c4034405816e10123c7cd431b7e03dc661478b8a3a0fe22c3c58701b50d8e297836288f73674663847b1b0514be291852b0a5e0c6a39ac7d70e6a1faa3aec02507d21d723c0c4b909762b3236fc4d90a0518de36f808b0c6d1aee0618038894f129c3444371905e1aec3e4405580aa0dc216dc28501d20b6a31cc3e70c711df646d8c0909e2300a3bbc9db037227ba1dfc05d077d1dce0dc88b88e07347438186ac8ecf006c34f475f8a460fe23aecd2b07fd1d4e24983dc8c0b1814039474f85e62a223a4c35701bd071e20f81ea835306a40e3474788a20f22255c4ab15251d0e1c5871c814302841274735862e1b6a360c3170d8112b625687c90e72) (ReplayFast.packedGroup 6 0x41c0d781b3022e08a40398df1009e1c520a6c01d004a0fa40f1410b803a009408583ef012a0eca08bc7a5026e377c11d8121022d04de13f87ac824304642658256822f287c5bb8b43182a123c1af4107809a0efa056c025096a12746948606807713c43a04009815a00ec004800b048a01aa056c5710ade16242bd85830159034e043808d156502fe01383eb1c3102be057810b020e2b1a057ca99021230d2051c1df04d1024e5348aff00062c84283812b09e2325a040c01b19a1019e2858478800b0004179800500ce0d44628406780020bc400282f305820d4463f400580020bc4179808100ce001404982c106a631fa049c2f305e20204033800506a63142033c2f100ce28ec1608a2880cf019c1798093058231441a48c4881270bc41798c7f069231c2040cc8705823162033c09502e20a8417880670582303c0d68b79055205342b88b4b0b12062434181fb17c9019e04a8171054230740d68b7d055205342b88b570b12062434181fb17e5001658782c1160500060498ab90002109c2148067158a0014176850880cf0d4c1a88a67159a2afc04a846b01022a841ad83330c3e17c42e78a7503122a3c03389bc81032b341608ab108c226f404686dd08e2120c393400181262ae40028aa105822ac44de82ed158a0d4c1a88a67159a02441f18a97035a29f422a808d082e00046b7842a800b024c00283570102299a002cab9157e26f4566846b06b6009c051803f000a0ccc30f85f10c56173c1b68a750972062454740a38ae218bc1b54093869e0d241a68a67158a2b3427683e3137a007404980a3069e299c1a68acd015e07ec096822d151d02be1a680af03120844320812c815f2afc56680af151d024e5668a67150207d4049408186a20d3414b8abf010226f2006c12105d60b9c0068ac50366003409082e705ca31fc1608c511926293c1f680bf163e00741438c8b069a32841f184ef03fa024c5e680d30c25024e049846d1c4502fe17382eb009a2b12057c4c71bad003609082e5001a045c1a88349190e0d4c6388b0f147602440d98c1c812302540fe88f702e9003609082eb052a0d44006835306920b044e48a431492295c514809506b62324335817503662872006c35302420bac14a800d16320d241608b1516060d6c3a6818915a606bc18f85f4801b0bac14a82c1069200741a8800d1892316405780bf0ce205d404840af83fa02460d98c0e801b0d241a880af191e00340fe81b318490036013800d0b7616ba006c351069202bc64783e3004e0fbc2b886650b121a0c006809101262f0c0d981af184a2e04277819b091a08ec2ef40af804e007414f809505aa02bc64d82dd0aae187409b82cd059615541e782ac85bb19ac0ba81b3185902be04a801d06b6159405742d5812a009c0d982d506b60fbc464856a85ab326c0fe8c2c852b0d241a982c1137a2ae45338abf15420a1e00e809506b623242b58dda8243048455382f318ce0d4c0908aa7052a31741798c6714662c241a482c118be31840088c4084db013406f4121824201345844121814e0a1c09081278366049a090c351069204846358c5f04da304a143c287052a31745198c610582310416a8c6b069a020462f42d598ce12040d98c130a0e07f4310429585da319c1a98b09061e045c17282ed18ce0a1e1a88c6b0692317c13681b3182509b604a81fd02ea19c468486831465045e08b82f105f5045e08b8ab08457059c11542118a560842125c43f08c9086613682d48353110c0d441bd9afa06f20f6c39505ed0756207809a83630e541fa41878b6e13920c2c27f0a86140424982ba82a305442a0853b10c5054641685391061051e416886104421fea001c0df031e000a04eccef0611000e4e68b27028e29ac59483df08a6000c0468b1305822c1458e8dd30c9e194c2ab865f035e085c56f8b17082e0d242158b2309e606cc5804003964e051c5358b2900062c141608b13163a01b457881af03120542001c09d08a60f7c0d88dd30006193c32c81af036616a42d98adf16021b740ea82550335054656f837715ad051e5938b2904b22c140a382f105822c4a0a3c453010e1c2c04ec9cd165202745358147164e118412c82c11609051e1618147058a2c4a0a3c9cd160a009c04e8a6b010e006c594844d05e200f42b786150641027659489cd089a05445858185058a2c4c04682e5030e2c1404e8146830f0b0c0c2cb29164e0f7c4e6846102a22c2c22681af05822c7456f8b051ba6193c32985570cbe085c66b8b1705ce0d24591415180a61ccc6ef4147835e2b7a08dc45701161bfa08bc2eb18b902ce1758b068137153c23740718cca0b72037cca1159a0424593404d83660edc10c803180de01340188df100de01340d78d6703660d9c297876f0a5614940bf8dad034e36741ab8cb88063054408b811b00e21cfc018858a80df0864037840f1b8635940d981af04fe092c14a8151032202cc6ef84cb1c2e342c07083c719d2061c0a383d90a8612541a9825f0dfa191c35d832717ae2e5c0f78c3680df0614037840f032101be68580e103660a5404d81af031601bc230827f1b86377c1278e1712c207b40f3847d1a760324143838304be05a41d486bb185630d461b8c3318460b042fb8c0c830b03540a880d7035e06cc1168354809b06bc0d98151009a061406a822d01ae)) (q (ReplayFast.packedGroup 6 0x8c06d81c48047028c07b80f301be026c29584b3099221d407c803101863524188832b1512281c5f38049004503de06f809b002e33140cf836701ee00ac1a983f481f7208c3ec40f9828e0dc40e786ce81ef026c0cf801706ce110c3b7801303160b1c15c868a81e7037c04d8cdd033e369c06dc17f1b5902c613082550eb217bc40940a98f8e3662051c09b1ac633140b387d28137026c6b6809b014602a443186f110b605ac14d8d0510c208a4135875e81530a0404d40a38136028c05482810f4102a6051809b0de202a43c280af84d60eda054c79b02d60a6c3cf822901ca1dea051c09b039a028c13582750dde1bc438780a9046a08a438680e50dc902a614d870881470edc04d409f84e60eda04dc11d078e1dc204ac40f1b85022e01485430406117a00cc1a3003101b6036847315f901b657f845300da2bd44e1808b14b609641608af281172bfc1ef82c115f206bc5798ad9053a374c0b784170c9e194c04585570cbe2bec10b842b15ee13b41a6800280db01b45688aff08a60f7c4e1808d0ee618cc56c801b035e296a036c9c3031201b2049c5a919960662036caef00da2be2045c3e706a20d240018af707c211ac2cd8216810b06743d2406b87161344076815f0bd617942ca85e10cde043c0888d5906e613e46908095052101660ce8249029607da025c19d034e093c07b8019007705fc3b7402b887e222a014c0290a6614840a2802b08c60f140aa402b805214cc290814505120a0c162845f07862102014c3531ba100260148493046600ac014847506a200240c483570096097c13c8a1f1686309c57f80450075012e1ab830280730c0407c402b846606bc02681b3005211d41a880090312063c093825f1bbe287c5a18c39184e2bfc5bb814d182900a6220818906ae079401c835d06a200ac696818f005100e601583510312063c01c8687055e346c0d683dd1afe0b041fc4039830a34b40678840805714940c4818f0a46110426c83f909fe09fc1a8834d06ae0ad4160835d06222c4451e8c7316b2307c0858c8080470aa470e80808043022c36e400980460d4401081a3034a0024271819d035a0f640d580190466008c0c4818f06a6357c061803901fa0b04014c4611081002601081a3034a0f740c78189009606b40ce8023046600a401582c7057a006407d82b506a60d2416f80590a32093404f867d058e0ad423080090622101a02cc2850696091c3f188cb014900ae1ee82c10eae0aec260865d00d500a601081ad00963602004c46100520c141888a3d1566021c0044029964a272c56a8a69000622d40438766804708cc0258021035a008c014819d034a063c01583570252026c02c402b804206b4011802900960d3c074802b0d76294461a8ac7010e1c0a015c04b004206b4011834f034606240c780f319763304015846104fe093465982c1007101660d6835702520164035c11905fe1ea44688ca88057008c01081ad005203a40ce804b005603cc6a2402b8d76046461a402986ae141a011c021033a06b401184df0432141435185451081008e0258021035a01140d18189031e086c011802909020d34074802a808b02bc57f8a69021a2c82015c12b008a2bfc0158a68808b04ac02280870d6e1ac426886b7076e030c06d87030d5a056c261404594ee2aec01dc025012a00742ec4029807602bc014403b94d2021c0494029825600a454c8b43187230f404380ad185d00a60148acf0057021c3818d050d6500a60fe80290d56021c563402983fa00ea011c04b004206b40958a1f139629444d58023148a0d3452c878f0075008e02589bf003e00840d68a1f031e295404a802301622962011c021035a287c0ce823b031e008c11a84bf0232124415d402382a61254500846903e2028c39586aa8013006c0044021809606d4138826f04d6094c0c487a50476086c01080a7005227bc4ed8777137e008c68f808b0b5628f42d082c10ced00a602581b500420d4c138826f04d6094c0c487a5031e086c1a780e9014e00a45b18a77010e008c38e86a5088a10540e587a9071a1ad2014c34f01d208ec0148acb14fe0d7c0dc85a30b5a34340ca81971552011420982e080530d3c07480a70036021c01181b917162e1c37181b9070a03a401487a906ae113434f8b8c80530e3435240238d521afc35c86cd118e179c2f585bd0b2a07fc0eb868507461b12010c04b036a09bc0c487a50476063c054802113962b7456a8a6903720d7c6668d1e8043012c0da827104de09ac0c487a50476086c01088ab115227bc4ed8777137e0fa468f85ab0b4205e44678029005628ac011808b058228f2011c6a90d7e1b3408281031bea231a010c04b031200740108a7f165a021c5c180ad171a00240848351170d008602581b504e209bc135825303121e940c7821b020e29dc043811700d6008c0108085010e241c485801d058211845ac87a9023600240af8643020637d208bc2a10d362d74084834916c501ae023816f00d615e42b683ee80d70074035810916c60d245ae88e70079041e012835f0b761692054cb2514aa2d945c58acb003a0094043816d0372011c35486b90d3a347c05485fc809706240c781b3035e1e94083804d022e2c9452a8c3916ca2e2c00e802502da377c09b8c6902420a7c02582d3045204fc2d7812d11a6158a08bc18f0312) (ReplayFast.packedGroup 6 0x3dc05e899f11d225fc04881b3127102f607880b1075a0ebc05e897708d60a9c1608946817b03c416280b1058202f207bc89f0162157430e866b01620134455889702ea06cc44d40f387620ebc28b40f181e203142a48547016203cc28a855d0c3a19ac1a9805b02ea06cc1ce40f3869203c62a98547016203142a480f10ab613b41d683af09f612d41b4862d0c760e3c1c882e70202377c28f40f187620ebc16184fb0abe133c27e40c5818a02c42a380f10a2a03cc2a980f7069e016a07bc4ed05e60e4c31e86611bda154407b81fd035a0e7207bc4ed05e60e4c31e86610c7e19c434083d10cf503ce06280b10a8e03c41a4851481e303c42a984fb06a6156402d40f185e61092075c3b1075e133a062c0c501620b04162894f133e263c06dc52907ce0f8425a85570c9e1002062c0b1075e0b0416280c5017a036c25a83690c5218b42ab863b0a5203c407540db87620ebc4a688a7004e0aac2f9862f01b503c6179838e817b0ec41d780f10be603cc05e894c81e70ebc25a852906d2163c4a240f1875e1584317855d06d212d44bf40c5928e03144c640eb8692252206dc98d01970ebc1b540c584b2228205ec2ab004e229a058c9a701620b0428740bb8ac21352058c953115a0ec41d780270556155c327850f058a265c4d140ab9abe0c2a051c0b71a22354406283f30249026e05b80f080ab14e434740298052015203fc029027901ee01481c680f300a430240778052107203ac02909b501666d583370155012649686da804701640798075004603cc02c80491062026c07c87f30116201c07287c88093016402480f31a4e20aa03ac103105d005e00b80a880b3012404d8059087e01d40ac83f080eb03e4011809b0092016403a80310ca201fc2be4075813601640c68d5301360124081851900ea01642a787a30fad016607981030046086c07c86c100f601dc2f385bd00f21f7c05e80a300b2036a051c0f30206008c36080790fbe02f403d80770bce16f407c821b0dca016602c820080f303cc04d804902061b0403d80770bce171c07c81591a4e09dc2f780790e1a1c2c37286ef068a3724015832b02e6365a03cc0490046026c2f7827701e6040c360807b00ee178c2ea85e70b8e03e410d80db039e0164430881300f236840b988591b4e0abc1cf80cb0d42102203dc09b01e6012412a82630fbe17bc03d40778092008c10d80a31a4e170403b40a3804603e404d80f30206086c0a8828f02c21c343ef870b0c9a1b94072808b0ddd01ee05881cf0ddd01de4ce885a80b3012404d81d703b202ec1378058809303cc051804900f613ac03b86c080f703cc051802301361f7c07c86c101d6036c03d8239105e0394045880680f7008c11c80f3014601243ef80eb039e03e406d86c110c2039403d881281d703cc05186c101f21f7c01180490dca08e438680e500f61bba05dc0eb0ddd028e04d8023011602ec07c80f70a86153c42e87f90fae028c072881081ef103c6a9809a81770e6404d40a380ee1d6a045c189010901ee04d807709d6022c223819d00f60d5c688815309cd01ee03b809b033a022c05d81bf00fe01ec6d680a28177062401140a381e602f4011809b033a337411d81b701460cac1888c8916fe105c0cb85a90cb62264643818d0109028e079851d0136337405181690362018405d8586817b13ac29a848301f6073c38640a389d6054413380a3024606c43838829039e2162045c023013606740c481c080ef026c07b807704e2012e26f804a80ef03dc0798103017a01dc04d81f3100e2054377815f0a7e26640e785e7102619e421f83f1011609f41fd8497097a120467083a1102103de0798103017a01dc2568831102e21940af89990bce171c3ef809b033a1a4c674817302fa052c3fe807903ae008c128818d0a32354a075c1cf102501de07b807701e6026c07c86e501b610fc20783f0817b086c011407781e6081c08180a300ee08741b840a382ba057c37a407781e6076412d80eb013606dc03b80a30dea1c3424d852d1332372415281390bd6178c0b9851309ae183c2ea8da70e0e08fc38281930a9a0bf434981c1061e0c4434a8396814703ac12d80f300ee076404d81b7017a17ac2f182990c1e175409c823f1b4209040c9854d0a22144c66e820b02e61a4c0e081bf0d2a052c08281cf0145041642c8851023e0c4417e40bd83b203ac12d80f300ee026c082813b017a041c2ed860f0212042c4ce899910ba092c430410b81e6026c0db882f1b9205cc6d388250216172c29e882d049620aa085c433086a07446fb8178821300a40ec8d9501e6026c2858511099a0a3c105882702e60abc084843f0a860c6a084c09b02e6369c41281b7105a17d41dc410783b2096c075809b047e368412081930a161444147820b105205cc0e081bf0d2a052c08f882a80ef0764079809b036e17242e285c30c1e175c2f1823f1b4209040c9854d0a16144c66e828f104a1bd438b8077105a0bf421f830f06310416296820d105e143449340f781e603dc43281038472008a07bc83102be096c075853f04460a3c2f385e30b8e175407b87fd01f308b401140f7813607646e4823f02e6064c34987de81e708cc01140db8fe6073c3fd40a38e2e2092024c7590fb61aba011c09b004610fc05480b501bd00c600b87c0804703dc07080df0136))) (q (q (ReplayFast.packedGroup 6 0x12d450a8a1f0e8e19543328451123a0f7c3ec832709160bc438f820f08d226c411780a0804b009450d4075881e02241f8843b012a01d43a94089868e0fc2012c2ed004500860448c390042008c179835318650086012806d143a022401082c1181e0d246128c2d0022008a012c089004a30e2044ca97008e30e40068022804b0314619402188c200941498a1d183a023454b8089004a2f641a280210dfe088c0758726811b09b4012c0ad152e30740c4891d143a0d140d78b41011a2dd401281b900ca22943648c0f07ca1dbc157868709a6129406640ad987203dc60e4021983a11841a28020808f026c6ef4037806e011a038c07101be26d40648ab100e2297c0568189156629bc1ef84530eb90326239807186ae00dc0038ab3152a2ab455a83e300e22a2425c81f90192122433985d3044d0326235834f155501c601b8aad031e06245588a6f069e04f4555865508d601c2056c01d136902762078d52812f075c0a340338066008a00fc01f138a006c52e401f803a007c4d9408189761d52023c047031e0202023c09700ae011c1618c191816062c59d8a15035e2a541a7801b0262305a023c461035e011a04bc26d0369020660f8c1d07be28540c483451676032c01282b316e2195c0d78573152a18dc24e405786ae0e9a023c3450c6e1ca201bc353000e011c1ab803701f63082023cc1f06ae00de30d80f2800f001c01b8357031606241b140378312342c05b834f06a60d5c0c582c7006e32ac68a80c919ee148c69e8cc70d4d00de1fb8357098e0d4c2188d0b016e00dc04e876318fe06cc48e86310dda1c9a003c05706ae001c0d681b3069e025c0568a3b025a32145be833f008e105c2d781150afe001404040ad8206032c6448a3d01a602b4559410396fe29e44f280870159032e22983df0126193c159409796ae2d6c5a88b59165629bc25a846b0b1a0d4c5aa4057800e06cc0d68c7916a631ec51b845d06ee2dea003c2c3069e063c05b835306ae001c68580e1016a10c4205805716a631b463e8c7718860a84235809703ce1fb41218dbf0d75025e1f5816d040e129c1b2817b082605142b4859d0dbe12143b14057831e038405a840b06a610c42078057094e08ac0d4884080af063c1ab80e1016a102c1a78dfd016e0d4c003843103ce1fb402b8a07147e274c51a8a25097214c202bc097019631140d9827100ae2a72065c40f06b6045c13586f8812f31bc0d982711556015e04380ca800f10c469f8103058605340038b5b16622d145a884b9012d001e02b8a3518ea2ed40f7800680af015c25c81510a622e7202bc0570bba311a0a8c209097207bc1fe81dc82072d4c0818c7d176e07bc10487b8829b2cd40818bed172217745ef414b85f20b8a08cc25f010a0462050c1b3035e028209dc13b05e20bbc601413b95220bb4546409982761e0c04c813b1015051e0ce86848027004c00a80e10815011625184f7008905161eb82d909c10296688840b018602920a0c0230f520e34048413f835a0b5a090c069024104f625a8606826304c42e74091866a02441e0413b99621e240e486f28273011c08a41378dce10340e6836e81a31014068833b06721662096c02300030004565405582ba01a402a402b805600ba095c40f06020fc2094c21b024b02dc31340f5816e058c40082a30146211407a883d0bda086c6c080b702c609bc40487cf0252210c11881250fe904a60518d8104de20243e780b701ca16143fa4127816e0c0a092c25d1aaa20e2090c38d118e09943ba411f8c2e10da08ec3e707d22d2208dc2150d1101de6858076801719bc0054117831600c2087cdb503d2040a086c01d0eb9042611c871e80ab109c02a4107820e0422085c10b0ed61c04193410b8ef21db410f879682131fdc3e8821f108d041e312844a820b1d3c5fa40078972082411285cd0ba216d42b980071bdd040e5048bfd020a2fec1618be103162cdc1f5802702060b145f7808d08aa22940d78b6e82072ff4545810502062fea082c10705820412083cbfd17de09b407b8a8a820b2ff41fd8be104b22a2c5fd82c117c206bc5b7841707be06cc5ea8453132e194c32f843908562ffc279835117f1040e16280f717dd01661ca8058805b00b411e83ee8203003464f40fb89da306a07cc3a904fe1bf207bc2f1004503ce64084ef190503c6207818481d708e423883570e3d02ae1f38a2680fb01f405540db86a638ba065c6b30e861c9205ec087156d02ee3598dbb0e4902c642181c90e4502463ee8db880b7067417f400b8c96016c0058947058213ea02dc05b00160244058834d01e502c602d8091058203c202dc00b017a036c02d400b8122002c1a680f712ed002e048832d00160d5c47180bb1141002e005861f0be2032c16280b0819703ac2af400b87620eb41d78331065e002c1e682b10be618bc06540f781d6227a02cc1410a36146402c40f38ab2251205dc0f301d617cc05d897681e315641a68514818b0bcc01140bd86ae0242058c52901e6229a048c0c5012203c446282c1117e03ac44a4091817a024445080f10582251c1f3898f076238142ab864f085902460488349016202f206dc2c111ad02c607882c10162159c315866d096a18bc32a860701b625244a788fd085e06240f0892a817b03c4162898d0582253407588a68123013407882c50162) (ReplayFast.packedGroup 6 0xc0422f803903aa01d413f8001036606bc06f81890012026c6888ddf022a0e0412f86bb16e62cfc0658c348013000c0d9809b123a000c03a840f009d000e007800901f2103c15b824b04fe17b400686bb0005003e00782c11239003e2078dc30312106c004869303420f743288143087e005c042809d10ea00d41ab834f1b3a0f4a006c0df1a160d3c1a9837e80130f1c2078dc304fe00040c3803906020fc4004800d05a2329c116834f06a63594685815306fe1aec0408cd8801b24740048207081e061c01c80230582034c1e3800f03120034024400f8012103c0c3830107e20f1c13f80df197e342c3a68041069e1d82006c001089a0034015800f0b4e121c53889b915820f7c250400f881e1f14000844d001e0bcc5b08a4b132226540438df8801b0004226834906a60d4400685a7001e00445b08a4b193a0f84250401180222d1c12c89d680230f7c06584a113d1003e5388ac1019629ea006c40f0f8a000422686c307c20ffc3278ccb001e07f400681ad007a2d845258c4f017e2e0a007ca6301662c6a006c02509422cf2004c00d0007103c0c38039123a0b0400080410006003c5638a5118a6021c00d86cf1166300c0048ca2801f24740208003024e0b042078dc31b0a061c18083f10072008c0698001089a0f7c00789bb01560bac1ff8a310c9e169c2d481b513d6383c13c400f87be003c1ab834f00221b3c34b83e7023a06245f14011810e108405e85f7153d003e06f8189023a1a5c0b28087003a1d745394003923a008c16080d3000211341a8874d06920d4c0c4800300220bac0078259010e0aa42cf8575169e196425a83c8801f007c00789d5145a032c2d389e6803f274451180cb0b4e278a007c3df1ba6003c1ad864f02ee2772008c011136626b44e080c9136d00461ef808f003e265c00886570b76298200fca6d003e1d72008c997199e085a001c0010022000c5518a69157600b453b4011945629644ed80c91489000e000844d055215d432c83c9096a3244001801118b5010648e80230582034c000840f089a00ac1a8874d06920d4c0c487c5007a2b045b08a4b193a021c4a5869e807b0f7c216864f0cae15cc01e8a7114c604344dc403d85d60aa43068a4d1482169c0ab89e88057312c55e8a4704b23252006c40f030e0c041f88039078e09fc0064027870a023433a82e917d500361c281270d761fb400681b50e321bf41bd834f1a2100360d68710800b03d43964001805608e448e830f078e034c015821b081e1134011812b00720b040208001001a0b242d381b50312094c3498047000a0bcc01389d913da105c09c40278036021c013803d0ade16c40e9871300921c940588d750c1e019a023c40f089a315c52a8b8b16ca021c032400d8046103c0208001123a0b0402d800d11b202b462b835306921f82020c91d0582011c015c0410bda034c2078023005600342d3805300c206d417980050e9a03c45278b850072006c6ed841704f204042b54041812a0102029c5ed081e008c015800d1bbe0002015c3c7123a103c603805301762b2c0c381b3005600e4010812908be045412f40bb881e014c52a8c07012a0f1c0438d6d00821b3c65f80bb0e9a327a023c40f0366008403a8047013635b42564047881e06cc0d78189008e003462b8b8b18d223545b241018b522492062ca0d01be01341a989af018a282a07dca85018a2f5a077c3530861016e006800102020ba4634404b81f6016c17c80ef00960e543e740fb8da203d439b805b05f203bc3e887c9009601a43e781030faa0e340e6842700aa1db456387bd0366149a02dc7cb0f9e03bc17f8ce30f7a1f240b480f50e6e03bc3e886d100aa016c30587d481df0f1c3e7405b80b6012c2a2883a80b7012c3e486d10fa21f5407a8737039a015407d404b8f921b443e887cd0f961fac30486350cde044402587d501de165c3de825300b606d2025c6d10f9a1f443e487cb0fd61f3c30486350b220b2c693873702ba01a402541118da21f343e887c90f961fac3e786090c6a180c2c882cb062e018408b87d51a4e1cdc0ae804b871203b4088880305fe094c0254117884e0e1c17a4115836632dc0394103873634da07dc7bd19c61db2063c0c7023500ee37586da802b005401d40f99ad20272035c26500d503de2558781096d03ce3aa873b194212e46494067890619fc34680671a41034e192891c819b0edc42040c9896a14c2055c0ab149d026604c87a905fe32a4072812e815b003464c40a18c4622da027c325065201cc0278ddf01f20caa049c71b0f29023633a82f309e9022609d8bf080a70de40954025943e008c02989b10112008401282f30119014e50f802300a6284c0448021004a0b9c046ca1b06920b041a88a19142e28440078a2080a70234029812500e5023604681af13c102360c489cf143e0224065802081130b14012c08d031e02340448025140a062c20784111a7e0a4c083408d8042023450f83df0312273c0448025142a0acc32786570cb2194c04986190b66197c4f08183035e284c4d8863705e2074c18e81b70295023601289f1140a1d2451081ef0ffe0082044ca1508aa287a012c089142a287c1a980248113285450f808906a20092044c06d144211cc0108a15143e02240fd8a050312273c065802313c20bc40d789b08113286423980211442)) (q (ReplayFast.packedGroup 6 0xd5c0538189001600241a9850701920094010801d00e201ec00d8a9b04b230f200ec2c10052017c6d6401180020d5c116800b04a606b4030801100b1006e025830f00d201ec29b82050b7e16f430785e701ce249c027832300ca073437b4011814e0b041a783531bfa01540608063009601ec10285b90b8636dc0dc8077171100060c480091abe004400d802d003a00041a6801f00e20d4401180750089007e067800900e610641a2863700b5000606785030002011a00ec02d031208b4005800901920d1431b800d00e6068c06180fd0001006e0088d5f031208b40d6804300b2002c031804b093601ec027825302d217e407e8519017205240eb891f040100466af8189045a002416084a9003600b40158011069a013c024803108ee0292008c02d003a032432e85030a321d5c023805d00210076012802100da1a6400e8639007e15d432c842d003d00ae6af80cf02d20c8c01a85a700620f5403c401b9a22357c0c4822d001206b4021801b0056018e067804e80370b0402780711abe033c0b480fd00f601dc2c3801b00de31546518ac904b2294a00dc32302d2033c00d8063029100be0db802e803706dc00d4001836e000203dc1b7019501e60db809880ef06dc05f4075836e047a002c0a9000901ce0458004806300c40024071836e0242035c1b7016501760db805c80d306dc056406783760012030c3150009017e2c5800480b306dc04a4055836e0232027c1b7010d012e0db8084809306040024047838a0012021c1bf000901060bf8004807b3314002403b8386001201cc4490009009e1b084ad004e043a019c0fb17b500661c28018805f0c8c68580e10bda05a43f286fb00ee017c13c807f059d00ae49f8278804f03dc17980f2803f2d0c61e813d185d006e19183bb00f5006613c80e90d75005e044813b0209003e0b38d63001e33143e9401181620b1a007c5ff02ce08dc057833d19da02f2006c047008200f40728074800b00442ff800f01d61e5c0118011019e024c3cc800b001a00141c683aa801b003c00880cf0f32008c00686bf0d1a16540028069071a099c089400d814e003c00684710f2d0036258800f0d7e0044002815d00ce033c3cc85390df61de4085800b0126008c24180e504ce0c5c034838d0032003409183ab0b260c8c3c8868d1b8e1e341ca8d350c1e04d42574011801e1e4c057801a801f005c005800f05160044067801f015a00cc048401f81d61b2c00740178146005c15187b2802f02dc0b180a301d613ac06e8403081900461458086801f003c00b80cf0055003e007801f045a34cc015400f81d6012411084eb0056028c01388c70bca19bc2f385c7040e002c241800f060e004427480ff00b201846ca81d7027e094200dc0190bfe027c14087b30d8e00ac39780550f35006635e80390032073c3c140198bfe1e1a009c2c5031e037c0778013000e1044161809d00fa00ec01740138822062c016818f058611cc1ab83530a0e0a4c0708013016a006c00c8031018e026201dc2c50105006e05a840a802b2f8c6008a8d04b2300a007c049002e00e4072801e801b01c40d98c1e8017003400585ff0095002e00581cf0036002c0e7828b011e03ac00686fb0176033c007853b02c200ec0408265051e17ac2ca85e70b8e0c9c03c849b02420df409980ed00e6083404b80148017002c006816b019e028c38186ab03b605a402786e103da1b643698d5706461b52005c00d019e1b8400580a30d560e34369400b801608cc005829b0019002e01d804b001a033c38186ab064e002c10d8d330d9d002e006804f019e1b8429c800b118e17942f4806b0cde199c36c839508620c8c36986d5084e10cc26e8c95096a116201dc0a3001b0034119803a801b00ec0b387d3001a33146b1400b80160c9c18781db0155002e06680430dae126405580cf0dc214f418786d301c6012c13d80a308621c0c1ca86d90b2e1344227800a808702ac06686d30086026a066c0ab061e073c071804a805b00240da400f801e00b2000c0010199032e00087b08133000404c40938002024a064c001023102fe0008140817b000409b40bb8002041a048c001012102ce000834280f7000403d40b180020c32056c0010f5100ee000803a8157000439a409d80020c4204dc00106250256000812e811f000417f408d80021be2043c001108102160008ca88103000439e407980021eea03ac0010de501ce00087c280cf00043ca4065800220d2030c0010f4d016e000872080a7000437f404f80021b72026c0010d69012600087b4808f0004393404180021ba201ec0010e5100e60008788805b00043f8402b80021eba013c0010e61007e000877e803700043ec401780021eda00ac0010fcd004600087aa801300240678001036600241518df1019a00240d783671b8a0d1a007c1cf0dc100260048001035e06cc02683b7194e037c6af84710f16107c04c400d80021da2004c1b3076e00240848001035e06cc026802f194e026c04c8df109960454308828d03d500260d7804d0012063c0c580d8801306bc02680090c8a0d02004c1af009a0024322814e801301341ac81af002a06cc0268009058e19140d78cdd055e070443980d1057d00260008cdd065622041dd83bd1be201cc03c876f034e084c0de4003804e02346014001800601342078003030e) (q (ReplayFast.packedGroup 3 0x36b400280670eca00f42958525007200b41a7835301b60b6c13c400386ea000600080df01c2000c1ab80cf06a6015c1da81ad009e00ea001c00101be0d5c00080df0bda002400180c5069e0d4c01380230066005c00c82c10029000e00080df0bda064400481690fca008c1a980ef0006009c1e183230b4e00cc017803c8003062411680090002058c05b82a307b600d403c803080030004008800700ae001c1ab80a7031208b40058009019200dc1a28637009a003400d8072800f0d5c053800b0012094c0d6800700c201c4031801b809601a403d8537014208142de85e7124e01440294011802200b400080d701aa) (ReplayFast.packedGroup 1 0x4c000800f046600060758003000201ac37d804e8007000410d80030012064402080b7016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18338 : (runProg 6 (evenMask 217) (s18338,get4 s18338 0) p18338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h76 h82 h86 h88 h90 h98 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102) u114 114)
  have u106 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u114 114)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s18338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5639 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1310 u18 18),(R (R Z6816 u68 68) u118 118),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7682,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3671⟩,⟨⟨(R u79 Z344 79),(R Z5858 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6968,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2965,(R Z7828 u118 118),Z2965,Z2965⟩,Z3866⟩,⟨⟨Z671,Z6278,Z671,Z671⟩,⟨Z2004,Z7127,Z2004,Z2004⟩,(R Z3224 u118 118),(R Z4857 u72 72)⟩,⟨⟨(R u84 Z950 84),Z6664,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2345,Z7476,Z2345,Z2345⟩,Z3380,Z5441⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5704 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1401,(R Z6838 u68 68),Z1401,Z1401⟩,⟨(R u113 Z2745 113),Z7717,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3701⟩,⟨⟨(R u65 Z449 65),(R (R Z6011 u68 68) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7006,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3049 127),Z7850,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4355 u48 48)⟩,⟨⟨Z717,Z6435,Z717,Z717⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z7168 u118 118),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u127 Z3252 127),(R (R Z4898 u48 48) u72 72)⟩,⟨⟨(R u86 Z1053 86),(R Z6704 u118 118),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2386 106),(R Z7600 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3500,(R Z5480 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5747 u48 48),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1470,(R (R Z6869 u68 68) u108 108),Z1470,Z1470⟩,⟨(R u127 Z2846 127),Z7773,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u15 Z531 15),Z6068,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 (R u98 Z1845 98) 100),(R (R Z7029 u108 108) u118 118),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,(R Z3118 u108 108),(R (R Z4804 u72 72) u102 102)⟩,⟨⟨(R u79 Z743 79),Z6572,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z2119 106),Z7350,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3273 63),(R Z5114 u90 90)⟩,⟨⟨(R Z1177 u88 88),(R Z6730 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2502 u108 108),Z7619,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3570,(R (R Z5528 u48 48) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5814 u102 102),Z247,Z247⟩,⟨Z1512,Z6895,Z1512,Z1512⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7809 u108 108),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3814⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z6148,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7098,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u127 Z3162 127),(R (R Z4825 u72 72) u90 90)⟩,⟨⟨(R u15 Z766 15),Z6620,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2237 u108 108),(R (R Z7390 u108 108) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3324,(R Z5183 u48 48)⟩,⟨⟨Z1274,(R Z6782 u68 68),Z1274,Z1274⟩,⟨(R u49 Z2543 49),(R Z7655 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613,(R Z5564 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5659 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1343,(R (R Z6824 u68 68) u108 108),Z1343,Z1343⟩,⟨(R u84 Z2680 84),(R Z7687 u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3682⟩,⟨⟨Z366,Z5867,Z366,Z366⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6975,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2987,(R Z7832 u118 118),Z2987,Z2987⟩,Z3875⟩,⟨⟨Z689,(R Z6286 u118 118),Z689,Z689⟩,⟨Z2027,Z7149,Z2027,Z2027⟩,(R Z3229 u118 118),(R (R (R Z4872 u48 48) u72 72) u102 102)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R Z6675 u108 108),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2357,Z7485,Z2357,Z2357⟩,Z3417,Z5451⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5720 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1425 84),(R Z6853 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2770,Z7722,Z2770,Z2770⟩,Z3725⟩,⟨⟨Z465,(R (R Z6021 u68 68) u118 118),Z465,Z465⟩,⟨(R Z1786 u36 36),(R Z7014 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3061 127),(R Z4753 u72 72)⟩,⟨⟨Z721,Z6447,Z721,Z721⟩,⟨(R u100 Z2073 100),(R Z7172 u118 118),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u127 Z3256 127),(R Z4902 u72 72)⟩,⟨⟨Z1065,(R Z6712 u118 118),Z1065,Z1065⟩,⟨(R Z2398 u102 102),Z7605,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3517,(R Z5499 u48 48)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5751,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1494,(R (R Z6875 u68 68) u108 108),Z1494,Z1494⟩,⟨(R u127 Z2852 127),Z7784,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6092,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1871,Z7033,Z1871,Z1871⟩,(R Z3122 u108 108),(R Z4810 u72 72)⟩,⟨⟨(R u79 Z747 79),Z6587,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z7366,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u127 Z3295 127),Z5137⟩,⟨⟨(R u24 Z1190 24),(R Z6745 u68 68),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u49 Z2509 49),(R Z7624 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3578,(R (R Z5533 u90 90) u102 102)⟩⟩,⟨⟨⟨Z262,(R Z5824 u48 48),Z262,Z262⟩,⟨(R Z1521 u22 22),(R Z6899 u118 118),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2912,(R Z7815 u118 118),Z2912,Z2912⟩,Z3830⟩,⟨⟨(R u15 Z620 15),Z6159,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1933,Z7103,Z1933,Z1933⟩,(R u127 Z3166 127),(R Z4835 u72 72)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6631,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z7416,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,Z3328,Z5192⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z6788 u68 68) u108 108),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2598 49),Z7663,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617,(R Z5579 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5676 u48 48) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1371,(R Z6830 u68 68),Z1371,Z1371⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7704,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3688⟩,⟨⟨Z406,Z5872,Z406,Z406⟩,⟨Z1645,(R Z6980 u118 118),Z1645,Z1645⟩,⟨(R u106 Z2994 106),(R Z7842 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3880⟩,⟨⟨Z695,Z6292,Z695,Z695⟩,⟨Z2033,(R Z7156 u118 118),Z2033,Z2033⟩,(R u63 Z3237 63),(R Z4877 u72 72)⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R Z6684 u108 108) u118 118),(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨(R (R Z2371 u42 42) u48 48),Z7571,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,Z3452,Z5459⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5724 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1430 76),(R Z6859 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2806,(R Z7726 u108 108),Z2806,Z2806⟩,Z3732⟩,⟨⟨(R Z484 u42 42),Z6032,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1791,Z7019,Z1791,Z1791⟩,Z3071,(R Z4763 u72 72)⟩,⟨⟨(R u15 Z730 15),Z6507,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2105 u42 42),Z7325,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3260 127),Z5099⟩,⟨⟨(R u86 Z1110 86),(R Z6720 u68 68),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7609,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3547,(R Z5504 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5793 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1499,(R (R Z6879 u68 68) u118 118),Z1499,Z1499⟩,⟨Z2871,Z7791,Z2871,Z2871⟩,Z3794⟩,⟨⟨(R u79 Z556 79),Z6108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1894,Z7057,Z1894,Z1894⟩,(R u63 Z3127 63),(R (R Z4815 u72 72) u90 90)⟩,⟨⟨(R u79 Z752 79),(R Z6596 u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z7377,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u127 Z3299 127),Z5145⟩,⟨⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R Z6770 u68 68),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u49 Z2518 49),Z7631,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3586,(R Z5539 u90 90)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5832 u48 48),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1535 86),(R Z6927 u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2940 113),Z7820,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩,⟨⟨(R u79 Z646 79),Z6168,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1940,Z7117,Z1940,Z1940⟩,Z3196,(R (R Z4845 u48 48) u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6643,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2300,Z7437,Z2300,Z2300⟩,Z3355,(R (R Z5427 u48 48) u90 90)⟩,⟨⟨Z1294,(R Z6807 u68 68),Z1294,Z1294⟩,⟨(R u113 Z2633 113),Z7669,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644,(R Z5585 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5693,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1392,(R (R Z6834 u68 68) u108 108),Z1392,Z1392⟩,⟨(R u49 Z2719 49),(R Z7713 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3694⟩,⟨⟨(R u65 Z434 65),(R Z5966 u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1656 u88 88),(R Z6990 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z3024 63),(R (R Z7846 u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3886⟩,⟨⟨Z703,Z6336,Z703,Z703⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z7164 u108 108),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,(R u127 Z3248 127),(R (R Z4890 u48 48) u72 72)⟩,⟨⟨(R Z1046 u22 22),(R Z6696 u118 118),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2378,Z7587,Z2378,Z2378⟩,Z3460,Z5463⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5739 u48 48),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6865 u68 68),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u127 Z2834 127),(R Z7730 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3743⟩,⟨⟨Z512,Z6052,Z512,Z512⟩,⟨(R u100 Z1799 100),Z7024,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3087,(R (R Z4799 u72 72) u90 90)⟩,⟨⟨(R u15 Z735 15),Z6523,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z2112 106),Z7344,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3266 63),(R (R Z5106 u90 90) u102 102)⟩,⟨⟨(R u24 Z1130 24),(R (R Z6726 u68 68) u108 108),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7614,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3563,(R (R Z5517 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5808 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1504,(R (R Z6883 u68 68) u118 118),Z1504,Z1504⟩,⟨Z2880,Z7795,Z2880,Z2880⟩,Z3800⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z6136,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1917,Z7071,Z1917,Z1917⟩,(R u127 Z3151 127),(R (R Z4821 u72 72) u90 90)⟩,⟨⟨(R u79 Z757 79),Z6608,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z7381 u118 118),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3319,(R Z5162 u102 102)⟩,⟨⟨Z1236,(R Z6776 u68 68),Z1236,Z1236⟩,⟨(R u113 Z2531 113),Z7640,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3593,(R (R Z5556 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1549 u90 90),Z6939,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2953 113),(R Z7824 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩,⟨⟨(R u79 Z657 79),Z6250,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R Z7123 u108 108),Z1977,Z1977⟩,Z3201,(R Z4853 u72 72)⟩,⟨⟨(R Z940 u20 20),(R Z6656 u108 108),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2329,Z7458,Z2329,Z2329⟩,Z3373,Z5432⟩,⟨⟨Z1301,(R Z6812 u68 68),Z1301,Z1301⟩,⟨Z2645,(R Z7678 u108 108),Z2645,Z2645⟩,Z3661,(R (R Z5621 u48 48) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5647 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1313 u18 18),(R Z6817 u68 68),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7683 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3672⟩,⟨⟨(R u79 Z346 79),(R Z5859 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6970,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2978,Z7829,Z2978,Z2978⟩,Z3868⟩,⟨⟨Z676,Z6280,Z676,Z676⟩,⟨Z2006,Z7142,Z2006,Z2006⟩,(R Z3225 u118 118),(R Z4858 u72 72)⟩,⟨⟨(R u84 Z951 84),(R Z6668 u118 118),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2347,(R (R Z7481 u108 108) u118 118),Z2347,Z2347⟩,Z3392,Z5443⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5706,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1407,(R Z6848 u68 68),Z1407,Z1407⟩,⟨(R Z2750 u118 118),Z7719,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3703⟩,⟨⟨(R u65 Z452 65),(R Z6015 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z7007 u118 118),Z1765,Z1765⟩,⟨(R u127 Z3051 127),(R Z7851 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4537 u48 48)⟩,⟨⟨Z718,Z6436,Z718,Z718⟩,⟨(R u100 Z2061 100),Z7169,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 Z3253 127),(R (R Z4899 u48 48) u72 72)⟩,⟨⟨(R u86 Z1057 86),Z6707,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2387 106),Z7601,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3501,(R Z5484 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z5748 u48 48),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1478,(R Z6871 u68 68),Z1478,Z1478⟩,⟨(R u127 Z2847 127),(R Z7777 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6075,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z7030 u108 108),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,Z3119,(R Z4807 u72 72)⟩,⟨⟨(R u79 Z744 79),Z6575,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2121,(R Z7351 u118 118),Z2121,Z2121⟩,(R u127 Z3292 127),Z5127⟩,⟨⟨(R Z1179 u88 88),(R Z6737 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2503 u108 108),Z7620,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3572,(R Z5529 u90 90)⟩⟩,⟨⟨⟨Z249,(R Z5815 u102 102),Z249,Z249⟩,⟨Z1513,(R Z6896 u108 108),Z1513,Z1513⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7810 u108 108) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3817⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z6151 u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R Z1923 u97 97),Z7100,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3163 127),(R Z4827 u72 72)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6624 u118 118),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2238 u108 108),(R Z7393 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3325,(R Z5188 u48 48)⟩,⟨⟨Z1277,(R Z6784 u68 68),Z1277,Z1277⟩,⟨(R u49 Z2546 49),Z7656,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3614,(R (R Z5573 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5660,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1363,(R Z6825 u68 68),Z1363,Z1363⟩,⟨(R u100 Z2690 100),Z7698,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3683⟩,⟨⟨(R u24 Z369 24),Z5868,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1606,(R Z6977 u108 108),Z1606,Z1606⟩,⟨(R Z2989 u42 42),Z7837,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3876⟩,⟨⟨Z690,(R Z6287 u118 118),Z690,Z690⟩,⟨Z2028,Z7151,Z2028,Z2028⟩,(R u63 Z3232 63),(R (R Z4873 u72 72) u102 102)⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R Z6676 u108 108),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2358,(R Z7486 u118 118),Z2358,Z2358⟩,Z3418,(R Z5455 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5721 u48 48) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z1426 76),(R (R Z6854 u68 68) u118 118),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2775 u22 22),(R Z7723 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3726⟩,⟨⟨Z476,(R (R Z6023 u68 68) u118 118),Z476,Z476⟩,⟨(R Z1787 u36 36),Z7016,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3062 127),(R (R Z4754 u72 72) u90 90)⟩,⟨⟨Z722,Z6459,Z722,Z722⟩,⟨(R (R Z2080 u72 72) u102 102),Z7300,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,(R u127 Z3257 127),(R Z5088 u90 90)⟩,⟨⟨(R Z1075 u81 81),(R Z6713 u68 68),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2401,Z7606,Z2401,Z2401⟩,Z3519,Z5500⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5752,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1495,(R (R (R Z6876 u68 68) u108 108) u118 118),Z1495,Z1495⟩,⟨Z2855,(R Z7787 u108 108),Z2855,Z2855⟩,Z3773⟩,⟨⟨(R u79 Z550 79),(R Z6096 u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1873,(R Z7034 u118 118),Z1873,Z1873⟩,(R Z3123 u108 108),(R Z4811 u72 72)⟩,⟨⟨(R u79 Z748 79),Z6588,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2169 106),Z7367,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3296 127),(R Z5139 u102 102)⟩,⟨⟨(R u24 Z1191 24),(R (R Z6746 u68 68) u118 118),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u49 Z2511 49),(R Z7626 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3579,(R Z5534 u90 90)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5825,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1528 86),Z6900,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2920 49),Z7816,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩,⟨⟨(R u15 Z621 15),Z6160,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1934,Z7104,Z1934,Z1934⟩,Z3177,(R Z4836 u72 72)⟩,⟨⟨(R u79 Z794 79),(R Z6635 u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R (R Z2264 u12 12) u36 36) u42 42) u48 48),(R Z7418 u108 108),(R (R (R (R Z2264 u12 12) u36 36) u42 42) u48 48),(R (R (R (R Z2264 u12 12) u36 36) u42 42) u48 48)⟩,Z3351,(R Z5418 u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z6789 u68 68),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2610 49),(R Z7665 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618,(R (R Z5581 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5677 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,(R Z6831 u68 68),Z1381,Z1381⟩,⟨Z2700,Z7709,Z2700,Z2700⟩,Z3690⟩,⟨⟨(R u1 Z414 1),Z5911,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1653 u88 88),Z6981,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u106 Z2997 106),(R Z7843 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3881⟩,⟨⟨Z696,Z6308,Z696,Z696⟩,⟨Z2034,Z7157,Z2034,Z2034⟩,(R u63 Z3238 63),(R (R Z4879 u48 48) u72 72)⟩,⟨⟨Z1023,(R Z6687 u108 108),Z1023,Z1023⟩,⟨(R (R Z2374 u42 42) u48 48),Z7577,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3454,(R Z5460 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5728 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6860 u68 68),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u63 Z2814 63),Z7727,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩,⟨⟨(R u76 Z486 76),Z6038,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u100 Z1796 100),(R Z7020 u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3080,(R (R Z4764 u48 48) u72 72)⟩,⟨⟨(R u15 Z731 15),(R Z6515 u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2107 u42 42),Z7331,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3261 127),Z5101⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R Z6722 u68 68),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7611,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3551,(R Z5505 u48 48)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5803 u48 48) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,(R Z6880 u68 68),Z1500,Z1500⟩,⟨(R u24 Z2872 24),(R Z7792 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3795⟩,⟨⟨(R u79 Z557 79),Z6112,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1896,Z7065,Z1896,Z1896⟩,(R u63 Z3128 63),(R (R (R Z4817 u72 72) u90 90) u102 102)⟩,⟨⟨(R u79 Z753 79),Z6599,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z7378 u108 108),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u127 Z3300 127),Z5146⟩,⟨⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z6772 u68 68),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u49 Z2522 49),(R Z7632 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3587,(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R Z5833 u48 48),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u86 Z1540 86),Z6928,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2943 113),(R Z7821 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩,⟨⟨(R u79 Z647 79),Z6234,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1944,Z7119,Z1944,Z1944⟩,Z3197,(R Z4846 u72 72)⟩,⟨⟨Z917,(R Z6647 u118 118),Z917,Z917⟩,⟨Z2318,Z7440,Z2318,Z2318⟩,Z3357,(R Z5428 u90 90)⟩,⟨⟨Z1295,(R Z6809 u68 68),Z1295,Z1295⟩,⟨(R u113 Z2634 113),Z7670,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3647,(R Z5599 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5694 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,(R Z6835 u68 68),Z1394,Z1394⟩,⟨(R u113 Z2738 113),Z7714,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩,⟨⟨(R u65 Z440 65),(R Z5987 u68 68),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1657 u88 88),Z6991,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z3025 63),(R Z7847 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3979 u72 72)⟩,⟨⟨Z708,Z6340,Z708,Z708⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z7165 u108 108) u118 118),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u127 Z3249 127),(R Z4891 u72 72)⟩,⟨⟨(R Z1048 u22 22),Z6699,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2380 106),Z7597,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3465,(R (R Z5477 u48 48) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5740,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1447,(R Z6866 u68 68),Z1447,Z1447⟩,⟨(R u127 Z2837 127),Z7731,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩,⟨⟨(R u15 Z525 15),Z6056,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1800 100),(R Z7025 u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3091,(R Z4800 u72 72)⟩,⟨⟨(R u15 Z737 15),Z6524,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2113 106),Z7346,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3268 63),(R (R Z5111 u48 48) u90 90)⟩,⟨⟨Z1168,(R Z6727 u68 68),Z1168,Z1168⟩,⟨Z2494,Z7615,Z2494,Z2494⟩,Z3564,(R Z5518 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5811 u48 48) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1506,Z6890,Z1506,Z1506⟩,⟨Z2891,(R Z7796 u118 118),Z2891,Z2891⟩,Z3810⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z6140,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7079,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u127 Z3152 127),(R (R (R Z4822 u48 48) u72 72) u90 90)⟩,⟨⟨Z758,(R Z6611 u108 108),Z758,Z758⟩,⟨Z2191,Z7382,Z2191,Z2191⟩,Z3320,(R Z5164 u102 102)⟩,⟨⟨Z1239,(R (R Z6777 u68 68) u118 118),Z1239,Z1239⟩,⟨(R u113 Z2534 113),(R Z7641 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3595,(R (R Z5557 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z5855,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6941 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2956 113),(R (R Z7825 u108 108) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩,⟨⟨(R u79 Z658 79),Z6252,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1978,Z7124,Z1978,Z1978⟩,Z3202,(R Z4854 u72 72)⟩,⟨⟨(R Z941 u20 20),Z6659,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2342,(R Z7469 u108 108),Z2342,Z2342⟩,Z3375,(R Z5434 u102 102)⟩,⟨⟨Z1304,(R (R Z6813 u68 68) u108 108),Z1304,Z1304⟩,⟨Z2647,(R Z7679 u108 108),Z2647,Z2647⟩,Z3663,(R Z5622 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5650,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1314 u18 18),(R Z6818 u68 68),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7684,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3677⟩,⟨⟨(R Z349 u72 72),(R Z5864 u48 48),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6971,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2980,(R Z7830 u118 118),Z2980,Z2980⟩,Z3873⟩,⟨⟨Z682,Z6282,Z682,Z682⟩,⟨Z2024,Z7144,Z2024,Z2024⟩,(R Z3227 u118 118),(R (R Z4868 u72 72) u102 102)⟩,⟨⟨(R u84 Z952 84),Z6671,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2348,Z7483,Z2348,Z2348⟩,Z3412,(R Z5445 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5717 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z6849 u68 68),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2755,Z7720,Z2755,Z2755⟩,Z3706⟩,⟨⟨Z455,(R Z6016 u68 68),Z455,Z455⟩,⟨Z1782,Z7012,Z1782,Z1782⟩,⟨(R u127 Z3056 127),(R Z7852 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4539 u48 48)⟩,⟨⟨Z719,Z6440,Z719,Z719⟩,⟨(R u100 Z2062 100),(R Z7170 u118 118),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u127 Z3254 127),(R (R Z4900 u48 48) u72 72)⟩,⟨⟨(R u86 Z1058 86),Z6708,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2390,Z7602,Z2390,Z2390⟩,Z3505,(R Z5495 u48 48)⟩⟩,⟨⟨⟨Z194,(R Z5749 u48 48),Z194,Z194⟩,⟨Z1479,(R (R Z6872 u68 68) u118 118),Z1479,Z1479⟩,⟨(R u127 Z2849 127),Z7778,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6083 u108 108),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u100 (R u98 Z1856 98) 100),Z7031,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,(R Z3120 u108 108),(R Z4808 u72 72)⟩,⟨⟨(R u79 Z745 79),Z6579,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2125,Z7363,Z2125,Z2125⟩,(R u127 Z3293 127),(R Z5129 u102 102)⟩,⟨⟨(R Z1180 u88 88),(R Z6739 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2504,Z7622,Z2504,Z2504⟩,Z3574,(R Z5530 u90 90)⟩⟩,⟨⟨⟨Z256,(R Z5816 u102 102),Z256,Z256⟩,⟨Z1516,Z6897,Z1516,Z1516⟩,⟨(R Z2910 u88 88),(R Z7811 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3823⟩,⟨⟨Z618,(R Z6152 u108 108),Z618,Z618⟩,⟨Z1927,Z7101,Z1927,Z1927⟩,(R u127 Z3164 127),(R (R Z4829 u72 72) u102 102)⟩,⟨⟨(R u79 Z788 79),Z6627,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2240 u108 108),(R Z7395 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3326,(R Z5189 u48 48)⟩,⟨⟨Z1280,(R Z6786 u68 68),Z1280,Z1280⟩,⟨Z2594,Z7657,Z2594,Z2594⟩,Z3615,(R (R Z5577 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1364,(R (R Z6827 u68 68) u118 118),Z1364,Z1364⟩,⟨(R u84 Z2691 84),Z7701,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3684⟩,⟨⟨(R u24 Z372 24),(R Z5869 u48 48),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1617 24),Z6978,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2990 u42 42),(R Z7840 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3878⟩,⟨⟨Z691,(R Z6288 u118 118),Z691,Z691⟩,⟨Z2029,Z7154,Z2029,Z2029⟩,(R u63 Z3233 63),(R (R Z4874 u72 72) u102 102)⟩,⟨⟨(R u84 Z1005 84),(R Z6679 u108 108),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2368,(R Z7488 u118 118),Z2368,Z2368⟩,Z3420,Z5456⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5722 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6857 u68 68),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2776 u22 22),(R Z7724 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3727⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6027 u68 68),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1788 u36 36),(R Z7017 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3063 127),(R Z4757 u72 72)⟩,⟨⟨Z723,(R Z6476 u108 108),Z723,Z723⟩,⟨Z2083,(R Z7305 u118 118),Z2083,Z2083⟩,(R u127 Z3258 127),Z5091⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z6715 u68 68),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7607 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3521,Z5502⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5790 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1496,(R (R Z6877 u68 68) u108 108),Z1496,Z1496⟩,⟨Z2859,(R Z7788 u108 108),Z2859,Z2859⟩,Z3774⟩,⟨⟨(R u79 Z551 79),Z6099,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1880,Z7035,Z1880,Z1880⟩,Z3124,(R Z4812 u72 72)⟩,⟨⟨(R u79 Z750 79),Z6591,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7368 u118 118),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u127 Z3297 127),Z5143⟩,⟨⟨(R u24 Z1192 24),(R Z6747 u68 68),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u49 Z2515 49),Z7627,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3581,(R Z5537 u90 90)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5826,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1530,Z6923,Z1530,Z1530⟩,⟨(R u49 Z2921 49),(R Z7818 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3843⟩,⟨⟨(R u15 Z622 15),(R Z6164 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1938,Z7106,Z1938,Z1938⟩,Z3194,(R Z4838 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6639,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z7422,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,Z3352,(R Z5420 u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z6790 u68 68),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2624 113),Z7667,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3620,(R (R Z5582 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5678 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1388,(R Z6832 u68 68),Z1388,Z1388⟩,⟨(R u49 Z2706 49),(R Z7710 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3691⟩,⟨⟨(R u1 Z415 1),(R Z5955 u68 68),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1654 u88 88),Z6985,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z7844 u108 108) u118 118),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3882⟩,⟨⟨Z697,Z6323,Z697,Z697⟩,⟨Z2040,Z7160,Z2040,Z2040⟩,(R u63 Z3239 63),(R Z4882 u72 72)⟩,⟨⟨(R Z1044 u22 22),(R Z6688 u108 108),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2375 106),Z7579,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3456,Z5461⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5729,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1438 84),(R Z6863 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2823 63),(R Z7728 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3735⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z6040,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u100 Z1797 100),Z7021,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3085,(R Z4765 u72 72)⟩,⟨⟨(R u15 Z732 15),Z6519,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2108 u42 42),Z7336,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3263 127),(R Z5103 u90 90)⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6724 u68 68),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7612,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3553,Z5506⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5805 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1501,(R (R Z6881 u68 68) u118 118),Z1501,Z1501⟩,⟨(R u24 Z2875 24),Z7793,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3797⟩,⟨⟨(R u76 Z594 76),Z6128,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1911,(R Z7066 u118 118),Z1911,Z1911⟩,(R u63 Z3139 63),(R (R Z4818 u72 72) u90 90)⟩,⟨⟨(R u79 Z754 79),Z6603,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2181 106),Z7379,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3317,Z5147⟩,⟨⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R Z6773 u68 68),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u49 Z2524 49),(R Z7638 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589,(R Z5541 u90 90)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5837,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1541 86),Z6929,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2946 113),Z7822,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩,⟨⟨(R u79 Z648 79),Z6242,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1948,Z7121,Z1948,Z1948⟩,Z3199,(R (R Z4850 u72 72) u102 102)⟩,⟨⟨Z934,Z6651,Z934,Z934⟩,⟨Z2319,Z7441,Z2319,Z2319⟩,Z3359,(R Z5429 u90 90)⟩,⟨⟨Z1298,(R Z6810 u68 68),Z1298,Z1298⟩,⟨(R u113 Z2635 113),(R Z7671 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649,(R Z5604 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5699,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1395,(R Z6836 u68 68),Z1395,Z1395⟩,⟨(R u113 Z2739 113),Z7715,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨(R u65 Z441 65),(R Z6003 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7002,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3037 63),(R (R Z7848 u108 108) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3991 u72 72)⟩,⟨⟨Z715,(R Z6344 u118 118),Z715,Z715⟩,⟨(R Z2053 u36 36),(R Z7166 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u127 Z3250 127),(R (R Z4894 u48 48) u72 72)⟩,⟨⟨(R u86 Z1051 86),Z6700,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2381 106),Z7598,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3467,(R Z5478 u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5743 u48 48),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1452,(R (R Z6867 u68 68) u118 118),Z1452,Z1452⟩,⟨(R u127 Z2840 127),(R Z7732 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩,⟨⟨(R u15 Z529 15),Z6060,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u100 Z1801 100),(R Z7027 u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z3093,(R Z4801 u72 72)⟩,⟨⟨(R u15 Z741 15),(R Z6528 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2115 106),(R Z7348 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3269 63),(R Z5112 u90 90)⟩,⟨⟨Z1174,(R Z6728 u68 68),Z1174,Z1174⟩,⟨Z2495,Z7617,Z2495,Z2495⟩,Z3566,(R Z5521 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5812 u48 48) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1507,Z6892,Z1507,Z1507⟩,⟨(R Z2906 u118 118),Z7800,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3811⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z6143,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7080 u118 118),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3153 127),(R (R Z4823 u72 72) u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z6612 u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2215,(R Z7386 u118 118),Z2215,Z2215⟩,Z3321,Z5178⟩,⟨⟨Z1259,(R Z6778 u68 68),Z1259,Z1259⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7642,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,Z3596,(R (R Z5558 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5856,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6943,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2958 113),(R Z7826 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3862⟩,⟨⟨(R u79 Z659 79),Z6259,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2001,Z7125,Z2001,Z2001⟩,Z3203,(R (R Z4855 u48 48) u72 72)⟩,⟨⟨(R u84 Z948 84),Z6660,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2343,Z7471,Z2343,Z2343⟩,Z3376,(R Z5439 u48 48)⟩,⟨⟨Z1307,(R Z6814 u68 68),Z1307,Z1307⟩,⟨(R Z2668 u36 36),(R (R Z7680 u108 108) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3665,(R Z5624 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5654 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1341,(R Z6822 u68 68),Z1341,Z1341⟩,⟨Z2678,(R Z7685 u118 118),Z2678,Z2678⟩,Z3680⟩,⟨⟨(R u24 Z365 24),(R Z5865 u48 48),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6974,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2986 u42 42),Z7831,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3874⟩,⟨⟨Z688,(R Z6285 u118 118),Z688,Z688⟩,⟨Z2025,(R Z7147 u108 108),Z2025,Z2025⟩,(R Z3228 u118 118),(R (R Z4871 u72 72) u102 102)⟩,⟨⟨(R Z969 u81 81),Z6672,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2356,(R Z7484 u118 118),Z2356,Z2356⟩,Z3413,(R Z5450 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5719 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z6852 u68 68),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2767,(R Z7721 u118 118),Z2767,Z2767⟩,Z3719⟩,⟨⟨Z459,(R Z6019 u68 68),Z459,Z459⟩,⟨Z1783,Z7013,Z1783,Z1783⟩,(R u127 Z3057 127),Z4699⟩,⟨⟨Z720,(R Z6444 u118 118),Z720,Z720⟩,⟨Z2064,Z7171,Z2064,Z2064⟩,(R u127 Z3255 127),(R Z4901 u72 72)⟩,⟨⟨Z1063,(R Z6711 u118 118),Z1063,Z1063⟩,⟨(R u106 Z2393 106),Z7604,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3506,Z5496⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5750,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1491,(R (R Z6874 u68 68) u108 108),Z1491,Z1491⟩,⟨(R u127 Z2850 127),Z7781,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6088,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),(R Z7032 u118 118),(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,(R Z3121 u108 108),(R (R Z4809 u48 48) u72 72)⟩,⟨⟨(R u79 Z746 79),(R Z6583 u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2135 u97 97),(R Z7365 u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3294 127),(R Z5134 u48 48)⟩,⟨⟨Z1181,(R Z6744 u68 68),Z1181,Z1181⟩,⟨(R Z2505 u108 108),(R Z7623 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3575,(R Z5531 u90 90)⟩⟩,⟨⟨⟨Z258,Z5823,Z258,Z258⟩,⟨Z1519,Z6898,Z1519,Z1519⟩,⟨(R (R Z2911 u88 88) u118 118),Z7812,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3829⟩,⟨⟨(R u15 Z619 15),Z6156,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1932,(R Z7102 u108 108),Z1932,Z1932⟩,(R u127 Z3165 127),(R (R Z4834 u48 48) u72 72)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6628,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2241,Z7414,Z2241,Z2241⟩,Z3327,Z5191⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z6787 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2597 49),Z7660,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616,(R Z5578 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5662,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1366,(R Z6828 u68 68),Z1366,Z1366⟩,⟨(R u100 (R u84 Z2692 84) 100),Z7702,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3686⟩,⟨⟨Z375,(R Z5870 u48 48),Z375,Z375⟩,⟨Z1629,Z6979,Z1629,Z1629⟩,⟨Z2992,Z7841,Z2992,Z2992⟩,Z3879⟩,⟨⟨Z694,Z6290,Z694,Z694⟩,⟨Z2030,Z7155,Z2030,Z2030⟩,(R u63 Z3235 63),(R (R Z4875 u72 72) u102 102)⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),(R (R Z6683 u108 108) u118 118),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z2369 u42 42) u48 48),Z7569,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3451,Z5458⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5723 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1429 84),(R (R Z6858 u68 68) u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2778 u22 22),(R (R Z7725 u108 108) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3729⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z6028 u68 68),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1789 u36 36),Z7018,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3068,(R (R Z4759 u72 72) u102 102)⟩,⟨⟨(R u15 Z726 15),Z6492,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2104 u42 42),Z7323,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3259 127),(R Z5098 u48 48)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z6719 u68 68),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3524,(R Z5503 u48 48)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5792 u48 48) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1497,(R Z6878 u68 68),Z1497,Z1497⟩,⟨(R u24 Z2869 24),(R (R Z7789 u108 108) u118 118),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3793⟩,⟨⟨(R u79 Z555 79),Z6106,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1892,(R Z7036 u118 118),Z1892,Z1892⟩,(R u63 Z3126 63),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6595 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z7369,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u127 Z3298 127),(R Z5144 u48 48)⟩,⟨⟨(R u24 Z1202 24),(R Z6768 u68 68),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u49 Z2517 49),Z7629,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3582,(R (R Z5538 u48 48) u90 90)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5828 u48 48),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1534 86),Z6925,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2932 49),Z7819,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩,⟨⟨(R u15 Z634 15),Z6167,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1939,Z7107,Z1939,Z1939⟩,Z3195,(R (R Z4840 u72 72) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6640,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2295,(R Z7429 u108 108),Z2295,Z2295⟩,Z3353,(R (R Z5422 u90 90) u102 102)⟩,⟨⟨Z1292,(R (R Z6791 u68 68) u118 118),Z1292,Z1292⟩,⟨(R u113 Z2632 113),(R Z7668 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642,(R Z5584 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5679 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1390,(R Z6833 u68 68),Z1390,Z1390⟩,⟨(R u49 Z2707 49),Z7712,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3692⟩,⟨⟨(R u1 Z426 1),(R Z5959 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1655,Z6989,Z1655,Z1655⟩,⟨Z3018,(R Z7845 u108 108),Z3018,Z3018⟩,Z3884⟩,⟨⟨Z702,(R Z6332 u108 108),Z702,Z702⟩,⟨Z2046,Z7162,Z2046,Z2046⟩,(R u63 Z3247 63),(R Z4889 u72 72)⟩,⟨⟨(R Z1045 u22 22),Z6692,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2377,Z7584,Z2377,Z2377⟩,Z3458,Z5462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1439 76),(R (R Z6864 u68 68) u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2826 63),Z7729,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z6044,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u100 Z1798 100),Z7023,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3086,(R Z4767 u72 72)⟩,⟨⟨(R u15 Z734 15),Z6520,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z2110 106),(R Z7338 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3265 63),(R Z5104 u90 90)⟩,⟨⟨Z1129,(R Z6725 u68 68),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7613 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3555,Z5507⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5807 u48 48) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1503,(R Z6882 u68 68),Z1503,Z1503⟩,⟨(R u24 Z2878 24),(R Z7794 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3799⟩,⟨⟨(R u76 Z603 76),Z6135,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1912,Z7067,Z1912,Z1912⟩,(R u63 Z3140 63),(R (R Z4820 u72 72) u90 90)⟩,⟨⟨(R u79 Z755 79),Z6604,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z7380,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3318,(R (R Z5161 u48 48) u102 102)⟩,⟨⟨Z1235,(R (R Z6774 u68 68) u108 108),Z1235,Z1235⟩,⟨(R u113 Z2530 113),Z7639,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591,(R (R (R Z5555 u48 48) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5853 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u86 Z1546 86),(R Z6930 u118 118),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2947 113),(R Z7823 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩,⟨⟨(R u79 Z656 79),Z6246,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1950 u34 34),Z7122,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3200,(R Z4851 u72 72)⟩,⟨⟨(R Z939 u20 20),(R Z6655 u108 108),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2326,(R Z7442 u118 118),Z2326,Z2326⟩,Z3372,(R Z5430 u90 90)⟩,⟨⟨Z1300,(R Z6811 u68 68),Z1300,Z1300⟩,⟨(R u113 Z2636 113),Z7672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5702 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1398,(R (R Z6837 u68 68) u118 118),Z1398,Z1398⟩,⟨(R u113 Z2743 113),(R Z7716 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩,⟨⟨(R u65 Z446 65),(R Z6007 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7005,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3045 127),(R Z7849 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4353 u48 48)⟩,⟨⟨Z716,Z6348,Z716,Z716⟩,⟨(R (R Z2055 u36 36) u48 48),Z7167,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u127 Z3251 127),(R Z4895 u72 72)⟩,⟨⟨(R u86 Z1052 86),(R Z6703 u118 118),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2384,Z7599,Z2384,Z2384⟩,Z3498,(R Z5479 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5746,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1468,(R Z6868 u68 68),Z1468,Z1468⟩,⟨(R u127 Z2841 127),(R Z7771 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3747⟩,⟨⟨(R u15 Z530 15),Z6067,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1817 u97 97),(R Z7028 u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3110,(R Z4802 u72 72)⟩,⟨⟨(R u79 Z742 79),Z6532,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z2116 106),Z7349,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3271 63),(R Z5113 u90 90)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6729 u68 68) u118 118),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2501 u108 108),(R Z7618 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3569,(R (R Z5523 u90 90) u102 102)⟩⟩,⟨⟨⟨Z244,(R (R Z5813 u48 48) u102 102),Z244,Z244⟩,⟨Z1510,Z6894,Z1510,Z1510⟩,⟨(R (R Z2907 u88 88) u118 118),Z7805,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3813⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z6144,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7081,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u127 Z3154 127),(R (R Z4824 u72 72) u90 90)⟩,⟨⟨(R u15 Z761 15),Z6616,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2236 u108 108),(R Z7389 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3323,(R Z5179 u48 48)⟩,⟨⟨Z1260,(R Z6780 u68 68),Z1260,Z1260⟩,⟨(R u49 Z2542 49),Z7653,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3598,(R Z5563 u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5857 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6944 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2961,Z7827,Z2961,Z2961⟩,Z3863⟩,⟨⟨(R u79 Z660 79),(R Z6276 u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2002,(R Z7126 u118 118),Z2002,Z2002⟩,Z3210,(R Z4856 u72 72)⟩,⟨⟨(R u84 Z949 84),Z6663,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2344,Z7473,Z2344,Z2344⟩,Z3378,Z5440⟩,⟨⟨(R Z1309 u18 18),(R Z6815 u68 68),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7681 u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3668,Z5638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18338 ok18338)
