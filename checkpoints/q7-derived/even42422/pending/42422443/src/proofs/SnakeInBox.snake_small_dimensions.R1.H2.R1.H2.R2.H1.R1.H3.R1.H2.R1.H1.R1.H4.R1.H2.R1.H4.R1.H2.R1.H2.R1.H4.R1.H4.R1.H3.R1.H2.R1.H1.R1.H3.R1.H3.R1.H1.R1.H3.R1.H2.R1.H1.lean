import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457287) (lf 13288128548) (lf 57349)) (node (lf 6936696433977169445004) (lf 1080971124630487086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 14630469676) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 15570108511) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3522875) (lf 107764085456946) (lf 10268778629)) (node (lf 56628003266567) (lf 1135020368882270286) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315628045) (lf 9150666024534118629430) (lf 7315628045) (lf 7315628045)) (node (lf 16175194287) (lf 127550597431391) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059469) (lf 3244397) (lf 7453367412465659838520) (lf 114908697059469)) (node (lf 11289920815357025861650) (lf 837753097467297816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 8559955859918876213260) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 89620398571544) (lf 1098992666073071696) (lf 14429905047)) (node (lf 33539064487979) (lf 9150404801462079504412) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 882786897200971796) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8560235083095773691916) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3326229) (lf 107758314094628) (lf 1597579)) (node (lf 1319055) (lf 1116999922186387510) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1135030259721961516) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 936849883938816056) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3211591) (lf 107764756545596) (lf 13624369291)) (node (lf 15570616456) (lf 1080987066810892384) (lf 15570616456) (lf 15570616456)) (node (lf 8781650092566125297862) (lf 8855419042361449857082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541480) (lf 7231790284410349322248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570207763) (lf 3473785) (lf 891816087560699964) (lf 5570207763)) (node (lf 16443187349) (lf 8264961083723387158552) (lf 16443187349) (lf 16443187349)) (node (lf 16443416725) (lf 666607515869544456) (lf 16443416725) (lf 16443416725)) (node (lf 66528440393833) (lf 91268860657676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893321) (lf 1116999920173121560) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029098) (lf 123155772080156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 108864469516324) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 747678908178284564) (lf 974943) (lf 974943)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 6789167522324991524902) (lf 13221568645)) (node (lf 4362346521) (lf 12885426211) (lf 4362346521) (lf 4362346521)) (node (lf 6107553867) (lf 113261375242286) (lf 6107553867) (lf 6107553867)) (node (lf 16175145189) (lf 909835982755938374) (lf 16175145189) (lf 16175145189))) (node (node (lf 79174300680324) (lf 3342675) (lf 134153572876356) (lf 79174300680324)) (node (lf 8633913991695749628042) (lf 1008885487811002384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 9298113881832055013440) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662515) (lf 101164197019656) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 3506559) (lf 7453376426261984362564) (lf 46731190542357)) (node (lf 101717107957927) (lf 119856968712216) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255893) (lf 1044940126038065160) (lf 15101255893) (lf 15101255893)) (node (lf 17249018089) (lf 9396125708) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107127819) (lf 1080971123422527516) (lf 6107127819) (lf 6107127819)) (node (lf 12953559227) (lf 9298239962830412316700) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 91265841201190) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 801722103706828820) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 107763548586026) (lf 11208351879)) (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (node (lf 5436432397) (lf 105565330604086) (lf 5436432397) (lf 5436432397)) (node (lf 68726792478765) (lf 945870277333106768) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222795) (lf 3318163) (lf 14093746258) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 9150593946049359642640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 131955623329876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 909801898767892488) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295474325) (lf 10939924496) (lf 1044943972449714246) (lf 14295474325)) (node (lf 1515703) (lf 10469343260) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 909832137485139980) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 882782500026875916) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 123156241842220) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 927843783054671916) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 12819333180) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 9002947938064399990804) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 753700) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 878307492667850806) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 16912449580) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 16375513183) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3408193) (lf 11946262578) (lf 2885787659)) (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 43435743043599) (lf 7600923351756606799930) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 630578717038575624) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817677) (lf 3457393) (lf 909828285973217336) (lf 114909770817677)) (node (lf 12550824083) (lf 1008889885857513496) (lf 12550824083) (lf 12550824083)) (node (lf 64327135158293) (lf 8265123246295321624660) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896983) (lf 9395535884) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301653) (lf 878301993096364056) (lf 127550597431388) (lf 31337759301653)) (node (lf 94902964506261946789871642) (lf 8855274910680699322396) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 909808494965243924) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975676) (lf 1098955282677727244) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3375389) (lf 108858899480612) (lf 1089541)) (node (lf 1564827) (lf 13087752250) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 100067235512366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 103360267542588) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946263563) (lf 3195211) (lf 115461338054716) (lf 1946263563)) (node (lf 1400875) (lf 1117024662070427760) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9298239979323086733370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663492304) (lf 7748299118475156291592) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10403094675) (lf 3219847) (lf 9002920938456868274236) (lf 10403094675)) (node (lf 134152768077972) (lf 8043618169236979400728) (lf 134152768077972) (lf 134152768077972)) (node (lf 65426781003847) (lf 74773166325768) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 765688909715030028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268876937) (lf 878297595318222876) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 9298086840443081441308) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 114355585286180) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 765693306687799316) (lf 2105591) (lf 2105591)))) (node (node (node (lf 882786900221427845) (lf 3309861) (lf 114360350015526) (lf 882786900221427845)) (node (lf 6510092321) (lf 954868679756505152) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 131953073193006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 108858027245638) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3424599) (lf 114362765934666) (lf 1171471)) (node (lf 33538124898317) (lf 102264245534736) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429430990) (lf 9298167925027583557696) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315699) (lf 9127559176) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 734170311808974864) (lf 909834884116725828) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 138548666662936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255833) (lf 1098983321566609416) (lf 15101255833) (lf 15101255833)) (node (lf 9445854497302812360888) (lf 7231952416195958210572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 100066497314860) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 11677319212) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564843680) (lf 801734198536060970) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067521) (lf 846758099980615700) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 127554758180906) (lf 13356032135)) (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 116560447045686) (lf 7315628107) (lf 7315628107)) (node (lf 68726792429613) (lf 122609506025552) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892968591) (lf 3473761) (lf 16375513180) (lf 13892968591)) (node (lf 96218744414351) (lf 6420169582758764707864) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 123159664394326) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 9002956938666584981512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 954870333050617872) (lf 945866978596896842) (lf 3691192343)) (node (lf 12416639129) (lf 1080949679992438812) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357895706) (lf 1044940126306500620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 7674755338759085572108) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 136350381572140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 1135009369000722476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 13288333382) (lf 1925315) (lf 1925315)) (node (lf 17248821441) (lf 1044916484659019796) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 909828284765110308) (lf 1335429)) (node (lf 270351) (lf 927848737836482614) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 1008922871206674476) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 936846585403932722) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3522881) (lf 108863999754296) (lf 5033517067)) (node (lf 15503515783) (lf 981902379597906006) (lf 15503515783) (lf 15503515783)) (node (lf 131405666967755) (lf 116560715481146) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 630578720796672008) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936828446616682632) (lf 3178869) (lf 9002947957855609290808) (lf 936828446616682632)) (node (lf 12685090995) (lf 6715398552731947221016) (lf 12685090995) (lf 12685090995)) (node (lf 64327135043605) (lf 9298276025712291807322) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 891789696731217932) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338296188937) (lf 13087473688) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399648923) (lf 7822284264148849655836) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 81370236551188) (lf 6510321749) (lf 6510321749)) (node (lf 140754468896956) (lf 9932406804) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 114356457701412) (lf 4630585349)) (node (lf 1564815) (lf 963877535123947578) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 9150422825756193669166) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 936856481008582724) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 3408207) (lf 134153036005436) (lf 24740957888517)) (node (lf 90068884532266470469812234) (lf 83572547584016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 117660629778496) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 9127100424) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3441021) (lf 936852083834486844) (lf 14161207443)) (node (lf 31339772796967) (lf 9297996766251510611992) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 860285394489851912) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 103363488743436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416458905) (lf 864780749122306076) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 8265123215508996046876) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 127556167467044) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 108861583835156) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 909818390368567334) (lf 4764803079)) (node (lf 15100813469) (lf 1116999922857476160) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 9150593962542034059310) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 108858899685446) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3391835) (lf 13556875338) (lf 5301739535)) (node (lf 59927477723173) (lf 116557896908816) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670224) (lf 117661569302606) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727597867123) (lf 846751502910849032) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312403) (lf 89619861700624) (lf 945863680062013508) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 8855446045267516456984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852185) (lf 765688908842614796) (lf 16711852185) (lf 16711852185)) (node (lf 8389615707) (lf 828739304498331660) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 105564055535660) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 864791188308672556) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 909832139498405930) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 891794097328144404) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 828755797172748330) (lf 13745036271621)) (node (lf 1315075282931302404) (lf 16913031292) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7315529797) (lf 136351656640566) (lf 7315529797) (lf 7315529797)) (node (lf 7584211023) (lf 1044950569250971730) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3162467) (lf 7748515314347014651954) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 85772107743256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 136354072559706) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 1098953083654602760) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1008895936393117712) (lf 1044946171472969802) (lf 10268893331)) (node (lf 16711688377) (lf 95667980976156) (lf 16711688377) (lf 16711688377)) (node (lf 138003407790235) (lf 105013292859412) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 909804097791148044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 878304193596047406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568800) (lf 963875879145439276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 13960208464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 11408850980) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 909830483788398628) (lf 1335431)) (node (lf 188431) (lf 1008906383028650038) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 1117012562409111596) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274535) (lf 1044940128856637490) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3260741) (lf 12348784696) (lf 13624254603)) (node (lf 15637733513) (lf 1008926176385433690) (lf 15637733513) (lf 15637733513)) (node (lf 131405666967695) (lf 131953878499386) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242064) (lf 6272559592575707807752) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1204243) (lf 3252619) (lf 7674728343549600366652) (lf 1204243)) (node (lf 16443220147) (lf 8264925054926368129048) (lf 16443220147) (lf 16443220147)) (node (lf 14295916693) (lf 9298276037806919712880) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 1044912086343516172) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345582600) (lf 963877532842246168) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 9298023790048298139676) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 105014769303588) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 1044916484390027284) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 127550597431332) (lf 4630683653)) (node (lf 2214830097) (lf 1080966176089964602) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 8265006131814288850990) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621361843598311524) (lf 107764958199876) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 86321394720907) (lf 3195219) (lf 115461874925636) (lf 86321394720907)) (node (lf 837765199679471754) (lf 9297861653864642740240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7584096337) (lf 136352327729216) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 1098953083654012936) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 103361341521980) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 9298023787849274884120) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430036119) (lf 945830694914506760) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 114358605185036) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 954870333855924252) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 8855446047466539712540) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 134153237332004) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 9932865556) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 1098969576328888358) (lf 9597689991)) (node (lf 12953329809) (lf 14362894422) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 102266795671606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 111063493083210) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3178845) (lf 13959528528) (lf 9731956875)) (node (lf 11068532865973856059404) (lf 136349106503696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 47834460741651) (lf 138552290541646) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101522781798484) (lf 7453376393276635529224) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537345173) (lf 878301992559493136) (lf 1044942872938086468) (lf 10537345173)) (node (lf 66524279136281) (lf 9298239960631389061144) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867253227672) (lf 860285394758287372) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599027) (lf 7453367388276404027404) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 116561319460908) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1116992771199516716) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 93465736896554) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 9002920916466635718676) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1188963496839159812) (lf 3391803) (lf 9002902914162754109482) (lf 1188963496839159812)) (node (lf 10773348923200854310916) (lf 1008919577168183374) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315529741) (lf 8265123229802647207990) (lf 7315529741) (lf 7315529741)) (node (lf 7449731119) (lf 7248535644) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728588) (lf 3178857) (lf 7231970454783723536440) (lf 10035389081661512728588)) (node (lf 1466419) (lf 9150287705672744402968) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 138553498501216) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549845) (lf 7305577262904345001996) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159251) (lf 1116982327450206224) (lf 945870278205522000) (lf 12282159251)) (node (lf 12953526425) (lf 7084369465202851627036) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967331803290) (lf 12819005460) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 8560226075896518934540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 954870335063883822) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 1116998268757737516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258181) (lf 1564764) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 11945787428) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 13556596772) (lf 90117)) (node (lf 720662262378037388) (lf 1135014320159031342) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 15033172012) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1564780) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268844169) (lf 3277117) (lf 114361155321906) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 963886881576763476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 9298239977124063477814) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1099005865245966440) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059465) (lf 3285391) (lf 7674728341350577111096) (lf 114908697059465)) (node (lf 12550856883) (lf 864774695634173976) (lf 12550856883) (lf 12550856883)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 666609717912698892) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026202252887867526) (lf 107212584615960) (lf 9003056057440805912656) (lf 7896026202252887867526)) (node (lf 67624059232299) (lf 9297978754052024352796) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 891817739512496148) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 945832894810177548) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3375385) (lf 1044942872669356068) (lf 1335443)) (node (lf 1564833) (lf 1135014320695902262) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 1117024657037197356) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 105015709237304) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3260743) (lf 108864268189756) (lf 13624500363)) (node (lf 127555698213000) (lf 1080987068958376032) (lf 127555698213000) (lf 127555698213000)) (node (lf 8191291231262545068174) (lf 9150593969139103825978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507124957392) (lf 7305577260705321746440) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570256915) (lf 3506553) (lf 7674755365147364638780) (lf 5570256915)) (node (lf 16443220117) (lf 8855256894083166552088) (lf 16443220117) (lf 16443220117)) (node (lf 134704470204565) (lf 860268901815189512) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295481) (lf 747674510131773452) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416393367) (lf 1135014318682636312) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 131951865233436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369885) (lf 108858027065380) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 9002758786880050085908) (lf 909407) (lf 909407)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 765703203366191142) (lf 10000375941)) (node (lf 6509830169) (lf 12886237248) (lf 6509830169) (lf 6509830169)) (node (lf 7181295691) (lf 116559910174766) (lf 7181295691) (lf 7181295691)) (node (lf 16712016101) (lf 936857580520210502) (lf 16712016101) (lf 16712016101))) (node (node (lf 85771571798154) (lf 3424597) (lf 114362497499206) (lf 85771571798154)) (node (lf 33538124898341) (lf 1116971880478507024) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573265) (lf 8265123235300205346880) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 103363220307976) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 7674755369545411149892) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711868629) (lf 1044909887320743944) (lf 16711868629) (lf 16711868629)) (node (lf 141303956185273) (lf 134149814779916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187741) (lf 9298275991627431346204) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450596896) (lf 1044926379995160614) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 7305757411287486660628) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 108863060230186) (lf 13355835527)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 8265006136212335362102) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 114355585384528) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706443) (lf 3375457) (lf 134154512400466) (lf 13892706443)) (node (lf 11142328850567594852390) (lf 9298167898639304491024) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 136353669906516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576213) (lf 7748569334452799012872) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 13087408144) (lf 936859779342139466) (lf 14295408773)) (node (lf 12416639129) (lf 927827290380140572) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 1004413776973873164) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 9002893890470824935436) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 123158389325868) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1008908577555300396) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 13154902084) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 945837291782946836) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 15570108452) (lf 1106053)) (node (lf 846764701413179532) (lf 12214255651) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1630403) (lf 1117005965339246636) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 882803389875388466) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3440961) (lf 134152364916786) (lf 5033271307)) (node (lf 15503581351) (lf 1080980471888609364) (lf 15503581351) (lf 15503581351)) (node (lf 100949364644900102929465358) (lf 8265006138411358617658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 76974940848136) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817673) (lf 3482023) (lf 909828287046959160) (lf 114909770817673)) (node (lf 16308986035) (lf 1080947480969183256) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045637) (lf 9298276022413756923988) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798679) (lf 828739301008506892) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759301641) (lf 878304192119652376) (lf 1099005860212703324) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 936853735786283028) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975676) (lf 1044912086612508684) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 872488965) (lf 3391773) (lf 111056849027108) (lf 872488965)) (node (lf 1826971) (lf 927843788759089210) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 9150404811357684154414) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3244363) (lf 12617220156) (lf 24740957921293)) (node (lf 32438747504683) (lf 1135043458626453624) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 9298276008120105762874) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 666607517815701512) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3375485) (lf 7748569363040101335100) (lf 12013707411)) (node (lf 134153036513428) (lf 8264979098121896673304) (lf 134153036513428) (lf 134153036513428)) (node (lf 47834326425623) (lf 860280996443275272) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515448) (lf 9002776796880513089548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393365) (lf 878301993364799516) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026797) (lf 8043735265026314502172) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 115455096930340) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 101165002326036) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3326245) (lf 11140825126) (lf 1105927)) (node (lf 10805813401) (lf 954870336271843392) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 136351119769646) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 1044943978019749958) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973579) (lf 3473751) (lf 115462277578826) (lf 1140973579)) (node (lf 59927477723179) (lf 105562780467216) (lf 59927477723179) (lf 59927477723179)) (node (lf 123159329751184) (lf 9150666030031676768320) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 9127690248) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187332) (lf 878285499884830736) (lf 9002920942854914785348) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 8855364980474223640600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711868569) (lf 860268902083624972) (lf 16711868569) (lf 16711868569)) (node (lf 2056315) (lf 7453313345080875483148) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 107214597963820) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1116988373152940076) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 828755796300333098) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 882786896999645204) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 11409391658) (lf 7305658333200028598407)) (node (lf 1368227) (lf 16107724912) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 117659958689846) (lf 6241738765) (lf 6241738765)) (node (lf 8389500973) (lf 115461539463250) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 15570141288) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 6715317487938654404632) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 131955757547606) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 74774039199752) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838675991) (lf 963859940119330832) (lf 945866979670638666) (lf 5838675991)) (node (lf 16711622839) (lf 1116978477548273692) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 1044912086343999500) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 7748542315054057996300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 136352529055788) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 12885426220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 13557555274) (lf 1925283) (lf 1925283)) (node (lf 9482761497348356702400) (lf 9003056024455457079316) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 936849882931986468) (lf 1597573)) (node (lf 778273) (lf 954870335600754742) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 1117009263874179116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 945860937054306354) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3547567) (lf 111063023042616) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 117660227125306) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926084186217) (lf 8559919828922833928200) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936836693155233932) (lf 3277173) (lf 945857082992246840) (lf 936836693155233932)) (node (lf 12416606357) (lf 6862972505321892069400) (lf 12416606357) (lf 12416606357)) (node (lf 12544200348022960848916) (lf 9150666047623862812768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 909804095509135372) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330320810210796666888) (lf 927848735823216664) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393267) (lf 8265006121918684200988) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 1044940126843371540) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 828743699055018004) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 127550328897572) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 981891933633462330) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 9297996778346138517550) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642343) (lf 945863680263340100) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1946263557) (lf 3457359) (lf 108864805060676) (lf 1946263557)) (node (lf 102816082649227) (lf 8264825971336519286800) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 119859653066816) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 909801896485879816) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3506557) (lf 9002947960054632546364) (lf 12013756563)) (node (lf 31339772796951) (lf 105563317338136) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650899) (lf 882780300131205128) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 107761535320076) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416393353) (lf 10940022812) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 8855419025868775440412) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 127550328922148) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 111060607123476) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 936839988132839462) (lf 4764852231)) (node (lf 10805780625) (lf 13826023502) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 9298167915131978907694) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 1004417079669555274) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3473755) (lf 115462680232016) (lf 3154239499)) (node (lf 59926403915789) (lf 119856431841296) (lf 59926403915789) (lf 59926403915789)) (node (lf 131956429430928) (lf 123159127523406) (lf 131956429430928) (lf 131956429430928)) (node (lf 68727597867093) (lf 846751503984590856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670547) (lf 107212047745040) (lf 1044942872669552708) (lf 117108525670547)) (node (lf 1515577) (lf 9150593950447406153752) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 9395757068) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 9002839847275296391180) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 1335340) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 12214255660) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 105014769713194) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 9002902902068126203924) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1188959098322862084) (lf 3522871) (lf 7305793452179133595690) (lf 1188959098322862084)) (node (lf 1315106069726666786) (lf 954876383787122766) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5436383245) (lf 138550679928886) (lf 5436383245) (lf 5436383245)) (node (lf 7584210991) (lf 115455969452114) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3195235) (lf 7748569357542543196210) (lf 10035172900632860393480)) (node (lf 1071961176664260750) (lf 8043483061248158040088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 138553095848026) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114389) (lf 666609713080860684) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 1008913528579162128) (lf 1098989367538319434) (lf 10268893319)) (node (lf 1515673) (lf 8264925057125391384604) (lf 1515673) (lf 1515673)) (node (lf 1126021967331868874) (lf 81370236092436) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 9002920912068589207564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 11678277678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 141300197728441) (lf 981890277923356716) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 13959422032) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 828755793682972708) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 936852081955274788) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 1008913531129298998) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 1135026961187029036) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927719) (lf 1098983324385181746) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3293509) (lf 127555697705016) (lf 11476787339)) (node (lf 15637880969) (lf 1080983770423492698) (lf 15637880969) (lf 15637880969)) (node (lf 131405532717255) (lf 136351925076026) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 81372987424776) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1543675923) (lf 3375481) (lf 882808887232200764) (lf 1543675923)) (node (lf 16443138197) (lf 8855220865286147522584) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319253) (lf 1564767) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 76973061996556) (lf 16577650871) (lf 16577650871))) (node (node (lf 84122774184073) (lf 981891931351760920) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 113260167282716) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 1564708) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 81371108507668) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 1099005860212703268) (lf 4630814725)) (node (lf 4362346525) (lf 1080971125435793466) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 8855301942174068244526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 107759388057668) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86321394720901) (lf 3227987) (lf 13154091076) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 819734300642869264) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223377) (lf 138551351017536) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 93467615510536) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 3408255) (lf 1098981670956793916) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 113259898847256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650839) (lf 74772965220360) (lf 16577650839) (lf 16577650839)) (node (lf 17249018101) (lf 115458116829196) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 9150593952646429409308) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695248) (lf 765703202493775910) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958111) (lf 127553281785876) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 97867943788586) (lf 10134560903)) (node (lf 15100813457) (lf 14631329882) (lf 15100813457) (lf 15100813457)) (node (lf 5436432453) (lf 8043618185729653817398) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 111057922941002) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3244381) (lf 134154378182736) (lf 9731956871)) (node (lf 1433647) (lf 138548129792016) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 117661971955796) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250566740) (lf 891787499184635912) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 837759150552727568) (lf 1098986069003436100) (lf 10268876933)) (node (lf 66524816023577) (lf 9298275989428408090648) (lf 66524816023577) (lf 66524816023577)) (node (lf 136353804877976) (lf 882782499154460684) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599019) (lf 7674728317161321299980) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 117660831105068) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 1135007169977434156) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1098983323848310826) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 7748569341049868779540) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9731907719) (lf 3440955) (lf 909820590465564714) (lf 9731907719)) (node (lf 1368103) (lf 1008919579315667022) (lf 1368103) (lf 1368103)) (node (lf 7315628101) (lf 9298140897932261146678) (lf 7315628101) (lf 7315628101)) (node (lf 16175194347) (lf 134148203970623) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728584) (lf 3211625) (lf 7453331383668640809016) (lf 10035389081661512728584)) (node (lf 32439284424723) (lf 9297861658262689251352) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 136355548954736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547861) (lf 7453151215494289850380) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642899) (lf 1134996725959720976) (lf 9002956978249003581520) (lf 14429642899)) (node (lf 136902151184537) (lf 100066027552796) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956382669815962) (lf 9932890132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 936825695555420172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914654638229) (lf 963877534318641198) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151776) (lf 1135012667535654956) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 778332) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 12348489764) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 13959299108) (lf 155653)) (node (lf 846764701413228692) (lf 878304194132918326) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 614467) (lf 16107044908) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 884831) (lf 7852564517) (lf 7852564517))) (node (node (lf 684626317392527492) (lf 3350935) (lf 115460666966066) (lf 684626317392527492)) (node (lf 10847144912192639614982) (lf 981901280086278228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028331806791) (lf 9298276005921082507318) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 134153237332076) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3375473) (lf 882806688208945208) (lf 88520417976457)) (node (lf 12282388627) (lf 10200907800) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 9150593980134220103758) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 9002677717688710758412) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 878297595049787416) (lf 1098992666073202768) (lf 1253401)) (node (lf 32439015923739) (lf 102265050841116) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 891794096455729172) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792886373586534460) (lf 1044912086343974924) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597587) (lf 3424537) (lf 107759387836452) (lf 1597587)) (node (lf 1269911) (lf 864793393975787578) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 1135043453861691436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 101162318291000) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 111063291478076) (lf 7453250302387237781643)) (node (lf 127555698213000) (lf 1117015865977405536) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125297806) (lf 9298167921729048674362) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 7453151213295266594824) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570453523) (lf 3539321) (lf 909830484996472892) (lf 5570453523)) (node (lf 103366442500244) (lf 7084387477402337886232) (lf 103366442500244) (lf 103366442500244)) (node (lf 1098995421161226388) (lf 666607518017028104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926621122665) (lf 93467883945996) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88520954912905) (lf 89620667007004) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 136349911810076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121531399715726983196) (lf 111063492804644) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 115457138689183988937637950) (lf 93468420816916) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 107763280150566) (lf 13221601413)) (node (lf 4362346513) (lf 12885450816) (lf 4362346513) (lf 4362346513)) (node (lf 7181393995) (lf 117659421818926) (lf 7181393995) (lf 7181393995)) (node (lf 16712081641) (lf 945864779774967878) (lf 16712081641) (lf 16712081641))) (node (node (lf 85771370446980) (lf 3359063) (lf 13288308806) (lf 85771370446980)) (node (lf 24741897609229) (lf 95667175669776) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595473) (lf 8855446067257749012544) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 107761266884616) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046451145187346) (lf 89619861889040) (lf 7748542345840383574084) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 131951596797976) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150809) (lf 105012488142856) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 9002812825677532119052) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 837765192095219756) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821457) (lf 91266713640998) (lf 17248821457) (lf 17248821457)) (node (lf 8658067569) (lf 7453331363877431509012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 114360618450986) (lf 11208417415)) (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 8855301946572114755638) (lf 7315480645) (lf 7315480645)) (node (lf 68727060930605) (lf 1044949469739343952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3408225) (lf 15570108508) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 9150666003643397701648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 138552693194836) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549875) (lf 936823495458422792) (lf 16980549875) (lf 16980549875))) (node (node (lf 7822122132367603810436) (lf 927831143100301328) (lf 936859780415881290) (lf 7822122132367603810436)) (node (lf 16711622839) (lf 954848888547016732) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 936825694683004940) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 8560181039900245147660) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 131952334995500) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1080966172666970156) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 13154115652) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 1044916484390486036) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 884772) (lf 1138821)) (node (lf 270363) (lf 12214362166) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1135020364117164076) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 891817741525762098) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 3473729) (lf 103366441533496) (lf 5033287691)) (node (lf 12282290311) (lf 1117009268907638868) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929432590) (lf 8855301948771138011194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 6936606350433440595976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720655664502898824) (lf 3506545) (lf 7748569360841078079544) (lf 720655664502898824)) (node (lf 102816619585683) (lf 1116976278525018136) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 8265123247394833252438) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 846753699786424332) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 864780748853870616) (lf 134148204101724) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 9297996768450533867548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 936830092729516052) (lf 6241869853) (lf 6241869853)) (node (lf 140754468946108) (lf 9003056020057410568204) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 111057922768932) (lf 1409359877)) (node (lf 1237135) (lf 927848738104918074) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 7084387489496965791790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946296333) (lf 3342667) (lf 127555966140476) (lf 1946296333)) (node (lf 58827831894059) (lf 684626311150501904) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 113262583201856) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 666607518889443336) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 3391869) (lf 936852082760745020) (lf 14161191059)) (node (lf 134153036562580) (lf 8855274908481676066840) (lf 134153036562580) (lf 134153036562580)) (node (lf 12618104422856248672278) (lf 12818907144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 97865930522636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715631349897) (lf 837759151358033948) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026781) (lf 8265096193911231774748) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 12818546724) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 103364025614356) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 10805813393) (lf 1008911880586788928) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 138550143057966) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1044943972181205062) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973575) (lf 3490135) (lf 13556744266) (lf 1140973575)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 59926403964941) (lf 59926403964941)) (node (lf 131955422773392) (lf 9298239982621621616704) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224480056519836713138) (lf 801715506637062152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 734172510832263184) (lf 936856480807256132) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 8265123213309972791320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 105012755988492) (lf 16711950549) (lf 16711950549)) (node (lf 8389615731) (lf 7674674273965792755724) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 102265520603180) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 1135002771930857516) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 882786898073387028) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3359031) (lf 134151828045866) (lf 1122313)) (node (lf 1400995) (lf 16644595832) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 123157516910646) (lf 7315480589) (lf 7315480589)) (node (lf 110016824881924623630630956) (lf 115455097012306) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1187857) (lf 3514795) (lf 134155988795496) (lf 1187857)) (node (lf 131403384971407) (lf 6862891440528599253016) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 123159932829786) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980582645) (lf 1098953083654471688) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659591) (lf 963877532305375248) (lf 111057922916426) (lf 5838659591)) (node (lf 1581241) (lf 1134992876326191132) (lf 1581241) (lf 1581241)) (node (lf 120410684874907) (lf 76973062479884) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 909804096717406220) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 138549404860460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 927847081589604396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 14966931530) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1098959680724369428) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 101161244229668) (lf 1138823)) (node (lf 221207) (lf 963877534855512118) (lf 221207) (lf 221207)) (node (lf 125908377182341) (lf 1135023662652096556) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986815079) (lf 105015306584114) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3178821) (lf 114361557975096) (lf 10403029131)) (node (lf 12416508041) (lf 1080981571400237142) (lf 12416508041) (lf 12416508041)) (node (lf 131405666967751) (lf 119859250413626) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 9002641686692668473352) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233928) (lf 3309941) (lf 101162318266424) (lf 936836693155233928)) (node (lf 16443187379) (lf 7084333434206809341976) (lf 16443187379) (lf 16443187379)) (node (lf 14295916741) (lf 9298240000213807661152) (lf 14295916741) (lf 14295916741)) (node (lf 16577880247) (lf 936825693676011532) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598996) (lf 954870333587488792) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 8855301932278463594524) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 1044916484390510612) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 909808493555646484) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 7248511012) (lf 2483134469)) (node (lf 1318945) (lf 1008908582051905594) (lf 1318945) (lf 1318945)) (node (lf 127008023044231) (lf 105564793733166) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642341) (lf 107758515617860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3020136461) (lf 3490127) (lf 111063828348996) (lf 3020136461)) (node (lf 129205167055019) (lf 85771570872336) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 123158187999296) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896979) (lf 74772964999176) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161240211) (lf 3539325) (lf 945859283089244220) (lf 14161240211)) (node (lf 31339772698647) (lf 8265006119719660945432) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 891817738707189768) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 108861046964236) (lf 16712130793) (lf 16712130793))) (node (node (lf 6789122479188201341064) (lf 13087506460) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 9150566931048665137180) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 12818677796) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 114359142055956) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 9002956955159259398182) (lf 4765048839)) (node (lf 12953329817) (lf 14228414548) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576127045770) (lf 9150666020136072118318) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 945866978798223434) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 3490139) (lf 13959397456) (lf 3154239495)) (node (lf 59927477723149) (lf 123154966773776) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 131955220676686) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681428) (lf 7748515291257270468616) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14295408787) (lf 878297594512916496) (lf 107759388033092) (lf 14295408787)) (node (lf 35737953558553) (lf 9298167903037351002136) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354475983060) (lf 12818939916) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255332411) (lf 846753701934104588) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 1597484) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 963870381587218476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 1044940128319766570) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 909808494763917332) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188963496369373188) (lf 3277113) (lf 882798992701292586) (lf 1188963496369373188)) (node (lf 10773348923200854310916) (lf 963883583041880142) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315628113) (lf 8265069186607118663734) (lf 7315628113) (lf 7315628113)) (node (lf 7449960527) (lf 1098993770618060882) (lf 7449960527) (lf 7449960527))) (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 9002947954557074407474) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 8264843990133075312664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 131956428636256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 81373255860236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282175639) (lf 1080953530431176720) (lf 945870277131780176) (lf 12282175639)) (node (lf 2039993) (lf 9297942725255005323292) (lf 2039993) (lf 2039993)) (node (lf 999919527894007962) (lf 747678908379611156) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 7748569336651822268428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 13087653934) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 1008911876090232876) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 14094426194) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 936842186350477348) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 103361341259812) (lf 1204363)) (node (lf 1319067) (lf 1080971125167358006) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 1080987063388209196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 882806688410271800) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3342661) (lf 12348915768) (lf 13624270987)) (node (lf 12349390984) (lf 1117012567442522202) (lf 12349390984) (lf 12349390984)) (node (lf 113813078204559) (lf 138550948364346) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 6567707497755597504520) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111379) (lf 3424633) (lf 882808888305942588) (lf 1812111379)) (node (lf 12685090965) (lf 9150368770466037219352) (lf 12685090965) (lf 12685090965)) (node (lf 16443416773) (lf 860264503768612872) (lf 16443416773) (lf 16443416773)) (node (lf 9150697582724241866934) (lf 1098955282677268492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893333) (lf 1080971123154092056) (lf 10268893333) (lf 10268893333)) (node (lf 138001260044443) (lf 116558702215196) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369941) (lf 101161445556260) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 7231871355800711905300) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 134148204101668) (lf 9463472261)) (node (lf 6509830173) (lf 1116999922454822970) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 122608700719172) (lf 16175145191) (lf 16175145191))) (node (node (lf 702640716170477700) (lf 3277139) (lf 127556503011396) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 864770297587662864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965201) (lf 8265069192104676802624) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 765686709618032648) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074131) (lf 3441023) (lf 1044938474891575356) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 116558433779736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 105012488011784) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114409) (lf 9395994636) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959644179) (lf 981891931620196380) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 9298167905236374257692) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600452128) (lf 12819152934) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 9932996628) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 101166478721066) (lf 11208302727)) (node (lf 15101075617) (lf 15033172003) (lf 15101075617) (lf 15101075617)) (node (lf 6241787979) (lf 9150422830154240180278) (lf 6241787979) (lf 6241787979)) (node (lf 1126030764498567338) (lf 122609103372362) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3293533) (lf 14093615186) (lf 11745239183)) (node (lf 25841409253391) (lf 8265123208911926280208) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 119860995244116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 891787500258377736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295441557) (lf 878304191582781456) (lf 1044943972181180486) (lf 14295441557)) (node (lf 1405189058732695606) (lf 819740897712635932) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 136354475983000) (lf 1004410478438940684) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599003) (lf 882782498953134092) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 119857706909740) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 864793387331960876) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 12819251250) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 936830092528189460) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10268778631) (lf 3473723) (lf 93465736871978) (lf 10268778631)) (node (lf 30239724199943) (lf 1080977171206242382) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241689613) (lf 8855446061760190873654) (lf 6241689613) (lf 6241689613)) (node (lf 16175194343) (lf 134153237332060) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512712200) (lf 3309929) (lf 7748479288848530505784) (lf 10035389081661512712200)) (node (lf 63225878470707) (lf 783709901133545496) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 138554572243056) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 7674512144379207122956) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 1135014318145765392) (lf 1044949469739319376) (lf 12282159239)) (node (lf 16711622809) (lf 8043600157037493141532) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 801722103908155412) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 9002947933666353479692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 981891932828155950) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231119008) (lf 13825065004) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 1826908) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 12616957988) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 14093533220) (lf 155655)) (node (lf 846764701413228684) (lf 864791194952532022) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 680003) (lf 16643981356) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 16376127604) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3375425) (lf 11946131506) (lf 1138699)) (node (lf 12282355879) (lf 1008922875703066708) (lf 12282355879) (lf 12282355879)) (node (lf 61028197556295) (lf 105565599039546) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 5460866824533992112136) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 3408241) (lf 882806689282687032) (lf 114908697043081)) (node (lf 16308953267) (lf 927825091356885016) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 9150666037728258162766) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 765688905285795852) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 819744752580083736) (lf 115455969427538) (lf 13745439023113)) (node (lf 67623924949035) (lf 8264979100320919928860) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 909832138022010900) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754468946164) (lf 76973062455308) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 909835981346619428) (lf 7158066364012550996100)) (node (lf 1269903) (lf 12483584058) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 7084369475098456277038) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 882808887433527356) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3342663) (lf 114361826410556) (lf 1155085)) (node (lf 15570763912) (lf 1135030264486920288) (lf 15570763912) (lf 15570763912)) (node (lf 8781650092566125265038) (lf 9150666026733141884986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 7674512142180183867400) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 3187075) (lf 909830486070214716) (lf 10134659219)) (node (lf 134153036562610) (lf 102264782405656) (lf 134153036562610) (lf 134153036562610)) (node (lf 1761367) (lf 105012487553032) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 6567806579146423091212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805780629) (lf 107212853051420) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 138548935098396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 111057050353700) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 6936741465019331723284) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 108862791794726) (lf 13221666949)) (node (lf 6509830161) (lf 13087801408) (lf 6509830161) (lf 6509830161)) (node (lf 6107521035) (lf 123156980039726) (lf 6107521035) (lf 6107521035)) (node (lf 1117024664621465828) (lf 108864469696582) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 85771571798148) (lf 3408215) (lf 13288439878) (lf 85771571798148)) (node (lf 59926403964965) (lf 100065222246416) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 9150593972437638709312) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846315731) (lf 114358336749576) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981044251920580612) (lf 1597475) (lf 909834883042984004) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 136349643374616) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 74774039224328) (lf 16711950551) (lf 16711950551)) (node (lf 16712016057) (lf 6936804511016068513804) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361547) (lf 107214061027372) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 864786790262095916) (lf 12685107357) (lf 12685107357)) (node (lf 15101206689) (lf 12819185706) (lf 15101206689) (lf 15101206689)) (node (lf 8658067553) (lf 7748479269057321205780) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3227955) (lf 11409260586) (lf 13355901063)) (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 113261912113206) (lf 5033730061) (lf 5033730061)) (node (lf 7584194605) (lf 114356457824336) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892706439) (lf 3440993) (lf 884828) (lf 13892706439)) (node (lf 11142328850567594819598) (lf 702645107706527768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953392339) (lf 119861129461846) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662549) (lf 9002947931467330224136) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 927848735286345744) (lf 9002947967751213940810) (lf 1237015)) (node (lf 12953526455) (lf 1008892084880769052) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 76972190040076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 9002902897670079692812) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 131954482479148) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 1116994970222805036) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 13289119814) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 81371108966420) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 16375513124) (lf 1204357)) (node (lf 270359) (lf 13087719478) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 981901273039798316) (lf 1728707) (lf 1728707)) (node (lf 134155989721284) (lf 909832140035276850) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 5033385995) (lf 3506497) (lf 107764488110136) (lf 5033385995)) (node (lf 15503646887) (lf 1135023667417153620) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 9298023806540972556346) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 936849884811231288) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 1134990677302935576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 9150593986731289870426) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 882782497342259212) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759285257) (lf 878307490654584856) (lf 1099005860212736104) (lf 31337759285257)) (node (lf 103916399648939) (lf 105563585773596) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 945837291984273428) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105000128700) (lf 1098955282677858316) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 114355383959588) (lf 2483101701)) (node (lf 1564823) (lf 954870335869190202) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 102266258800686) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1004413780731969604) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020038157) (lf 3359055) (lf 12617351228) (lf 3020038157)) (node (lf 90068884478223274941366282) (lf 7084234350616960499728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 116561118134336) (lf 7583965263) (lf 7583965263)) (node (lf 8255348851) (lf 9002677715489687502856) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 3416479) (lf 8560226102284798001212) (lf 12013723795)) (node (lf 1499191) (lf 9150422813661565763608) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 9127583752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 101164465455116) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805780617) (lf 878304192388087836) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 9298113862040845713436) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 6376095780) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 107762072190996) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 12953329821) (lf 1116998271643877440) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 8265069182209072152622) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255266891) (lf 108864469827654) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3359067) (lf 127556905664586) (lf 3154255887)) (node (lf 33538124849165) (lf 113259361976336) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898670224) (lf 116562057658446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 7674692286165279014920) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 878287698908119056) (lf 936856481880997956) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 9298140881439586730008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239449) (lf 860280996711710732) (lf 15101239449) (lf 15101239449)) (node (lf 8389615723) (lf 7748461250260765179916) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 107214866432044) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 837769590141796396) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 891817740988891178) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 891794096254402580) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 6789203553321033809962) (lf 13745036271623)) (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 6241787973) (lf 131953610063926) (lf 6241787973) (lf 6241787973)) (node (lf 1957999) (lf 1044950575089516626) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 3539297) (lf 16375513196) (lf 44531361898509)) (node (lf 855780147877691534) (lf 7084252369413516525592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 131956025983066) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 1044909887589253128) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 1098989367538188362) (lf 5838921751)) (node (lf 12953526425) (lf 7084333436405832597532) (lf 12953526425) (lf 12953526425)) (node (lf 138003407855771) (lf 122604942622732) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 8560199054298754662412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 878301994572759086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 954868679756480556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990819) (lf 13959299135) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 765703198936973348) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 101162317971492) (lf 1204359)) (node (lf 221199) (lf 981891933365026870) (lf 221199) (lf 221199)) (node (lf 125358554259650) (lf 1008926169741606956) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274567) (lf 97862910967858) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3195205) (lf 115461069619256) (lf 11476770955)) (node (lf 15637880999) (lf 1135024766928781398) (lf 15637880999) (lf 15637880999)) (node (lf 114912858267791) (lf 123157785346106) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323242088) (lf 666607514057605128) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 936836693155217544) (lf 3342709) (lf 7453367414664683094076) (lf 936836693155217544)) (node (lf 12685041813) (lf 95667712540696) (lf 12685041813) (lf 12685041813)) (node (lf 16443416787) (lf 9298276029010826690656) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 76971988254732) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345598984) (lf 963859940656201752) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 9150449837458353291292) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389402717) (lf 81371108990996) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 81370034765844) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 134148203970596) (lf 2483200005)) (node (lf 2214830105) (lf 1008913531397734458) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 7822284274044454305838) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621357445551800420) (lf 1044942872669577284) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 114362363281476) (lf 80999653353768227677749252)) (node (lf 129204361715851) (lf 8264843985735028801552) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 131954281152576) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 74774038741000) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 3359103) (lf 1044938474623041596) (lf 14161436819)) (node (lf 30239992635415) (lf 8855301930079440338968) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650887) (lf 909832137216704520) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 111060070252556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 927848736091652124) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 9298140883638609985564) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 7248535588) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 115458653700116) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79187223900077411688054791) (lf 3391789) (lf 91266713616422) (lf 79187223900077411688054791)) (node (lf 15100813465) (lf 14228676692) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 9298239972726016966702) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 111057050501194) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3539291) (lf 127557308317776) (lf 5301985295)) (node (lf 11068532865973856059428) (lf 131951059927056) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 50033618231379) (lf 136353267253326) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 9002893888271801679880) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321931657349) (lf 819744752043212816) (lf 1098986069003305028) (lf 86321931657349)) (node (lf 66524816023607) (lf 9150666008041444212760) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159665344664) (lf 9396019212) (lf 123159665344664) (lf 123159665344664)) (node (lf 8255135803) (lf 9002857861673805905932) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 113262784528428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 1008906378532012076) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 105014769844266) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 909808495837659156) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1188963496839159814) (lf 3359035) (lf 7748524317148222898218) (lf 1188963496839159814)) (node (lf 1315106069256880132) (lf 981897981551394894) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241787917) (lf 8855364996966898057270) (lf 6241787917) (lf 6241787917)) (node (lf 7449927727) (lf 127550328922204) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 945853784457363506) (lf 10035389073414974177288)) (node (lf 8781505959233624260750) (lf 8855139800492854706200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 136354475212896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 6567707499954620760076) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 1080971122617221136) (lf 8560235120479169036368) (lf 14429659287)) (node (lf 16711622809) (lf 6863008536317934354460) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331868826) (lf 860280997248581652) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 936825694481678348) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 1080969471201902636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 14093639762) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 93464662720548) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3293461) (lf 909834881834975268) (lf 1335435)) (node (lf 1319063) (lf 1116992774085738550) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 1117015860944044076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 891813887665029176) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3162439) (lf 134152767569976) (lf 11476885643)) (node (lf 15570763942) (lf 1135026965952036954) (lf 15570763942) (lf 15570763942)) (node (lf 131405532717199) (lf 9298086856935755857978) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 6936642379230459625480) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 3449251) (lf 7674737350748855124028) (lf 3422724115)) (node (lf 16443220153) (lf 100065759117336) (lf 16443220153) (lf 16443220153)) (node (lf 14295802005) (lf 630578720997998600) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 1116982327987077144) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010609527555859234970) (lf 119857237147676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 107758515421220) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 7748380189865518874644) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 6567806593440074252326) (lf 10000343173)) (node (lf 2214797329) (lf 1135014320964337722) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 909835989198389318) (lf 16712016103) (lf 16712016103))) (node (node (lf 702640716170477700) (lf 3293523) (lf 13154222148) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 9664036880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 9298086860234290741312) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 765686710691774472) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509587) (lf 3473791) (lf 1098981670956924988) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 117657945423896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 74773166784520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 127552744914956) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 3959644171) (lf 3959644171)) (node (lf 11658900736126696652828) (lf 9150666010240467468316) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 12987084341976450695200) (lf 882796792805621798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 134150351650836) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 103365502009386) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 15033720928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7315529803) (lf 9297996782744185028662) (lf 7315529803) (lf 7315529803)) (node (lf 8389501035) (lf 945870276460675135) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892722831) (lf 3342685) (lf 127557442535506) (lf 13892722831)) (node (lf 61026049810471) (lf 9298140877041540218896) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 123159530176596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 909801897694150664) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537312389) (lf 864780748316999696) (lf 108858899660870) (lf 10537312389)) (node (lf 12953526455) (lf 837755296490553372) (lf 12953526455) (lf 12953526455)) (node (lf 136354475966616) (lf 891817738975625228) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980598971) (lf 8560172032700990390284) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 119859854393388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 12482723884) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 12819300408) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 936830093601931284) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907717) (lf 3506491) (lf 101167015591986) (lf 9731907717)) (node (lf 56628540203047) (lf 1080977173353726030) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315431437) (lf 9150593966940080570422) (lf 7315431437) (lf 7315431437)) (node (lf 16175194319) (lf 127556167499880) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 3342697) (lf 9002857885863061717048) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 819738698689380376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995625029) (lf 138555109113976) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 666609716838957068) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 878287699444989976) (lf 114356457799760) (lf 14429642887)) (node (lf 1531963) (lf 8855256896282189807644) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 846758098034458644) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 945832893736435724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 1008913530592428078) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 14227767340) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 15570821224) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 13153894436) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8e36b8413113624527cecf9d1f454b1612783faa587207c48a52c181ca038401344138802104a95fc5a90faa16fa95dcfb92156078479e504d875a4aea7cfc75d0f1513de20784f69f3b3e747cf851120993e7628485051f394af61db92bb8b2a4a7a95cc3e501ba47aa95bc23b075a4ad60dc81eca567074c06c8232841f1f342d692af09ae233c4688939125e238c46385bf041e14b2958c7cd0b2a3a7c11e88ef03da20ce4498832a53f092494f52af83861d5c26b8566a55b094c0da52ab8ebe0e822e1c5a90b851076020841ca55319f433d85f0a54f0f8c0ba8348a54b239c48ec91f12393a7e2d4823d0b2a16fa746ce8d1d3e07940f38e869d3f3aac0f08e909d1b3a7c74681e31da14a8e232847f1ee541563d487b10f0d413e2008039028e49ac20944f78d9613da7d1cfa320aa141c82752a1a1823efc28390e289ef04dc27b529f8b521f542df922f07dd4a76206865b0be10e8e1f083a2a537087411281b4a5334a4c125822504094a5e09684f8a52b18b431487be85ff09a417f5293849606d216ac2d51e114a46207812d09ed4a3e3af83a2a44f1f64913528d8fba0fe2945c40f09ed23f647e880791c2201a944c40b0c4610ea44fc3df04aa0f3c1fc4859913e2162943c0cf05cd0e961f083a4a50b072410352838cb6028c15f42f587ca0bd2940c3df049e0fd293fc5f90c7149f6178927b8d121a142f8527784ce022415843fd8fd20ff293ad27524ee3d742328f86a4ef49d493b84631ec149e62fc8412a4ef11a493acf711eda11ec7ac52739d8203c4797527188d6119c8aa526f84ce0244158489b91c2226a936c121006e14248fd91f3028d207e470881ea4d72274410c88510411dae2ef85e10ed549a62eb85d90ed5499e1ef87e904ba0fe2932c7e904ba0fea931c67307ba033c17249078f8a1d44331858b0f021a64496892f120d498606e8112a4bf0f4492ec7dd07f5496e33986650d3149663e483eca4af16a43e884bf0b81495612c83fa84f317f40178278855f180432682670112483415788531081453e91f87d70f7d1d0e12d914e8e6f1cdc3a187be90cb249c43241178cce198c6104111822e0884088525381be043a19dc3db067549464028896a45b0f5c916524f8132114a926c1cb038e114a925c5b5237a009c0e28232a493221c923c93910b149161118231021d490e2d485c103d64906472882b925e20aa91fc75b0eb217c28b2c259229f037408a40c78ca61a32061c0c3001a031a8a1c09908a93dee86c846521913da67b4914f1eb6450a7b4cf6908ce11947bd4f69a2ca11fc7b4523d8cae1154228801f0ec217c291dc3df07f948e610b80f8a46f1d743c65235837615a27adc46d08ca3d6a252c5b701d21292919c09908ad13b63b084ed0aed48c62d48249245a1704917c88f11d723b4475522d84920fc2915c04323aa009a914c3e10ece489e33d87bea44b16cc1f087690f7d106e023841aa4471bac3c5522184ba0ff2105c0dd04b20432104c209043a082a90fc511023e052290ec5fb04ed486e30e8055085548660398929908620164948804a42f1a04352427984c60b4413c52158fb21e1a909c7ef112948462ed85d50875483e3b9850f0db14836131803505a609e2905c0bd03ea07e41195209872a08ca480c9191201481e0fe8105017948163ba86d88fef1fdc48986d8a4071c6c0c0834ca4031a3c26651ff8042003420d41a5802a00340498107010a066e0d2819b046547f62848121029147ee3028278a3f308f410d85bf106a24e447151f7880e1ac409084e2a3eb05248f9c847103b240c40e51f1832e1cbc8f7c82711da248a8f6c67f0d4947ae34082f4a3d30f6c0b48707067a1cbc8f3c86d1272246a8f2c0970179478e32391d98e6a1d043df46a9881a4762351c6a30f561aa28ecc65b014611528eac129024e08ca426d1d510994736017802d1f2247648e651e197362dc4252c68b09490bce1f282f295fb2c1c57e8ff78b6e1a2c254479185963fda3c7c78f0f4e1e428efc17506c606d28eec5b70949476e42888a591c222928ecc029239d227e49c89048fdf1fbc44f51d7913e475649388f88a4710242914853924e214a454c8a11151474e23490baa3a305dc11948bd8fee22f247dc61708511fce3f988fa91431fcc45051cf8812147c20c51cd806200bc7ff45238c1a148a8e5c4090c16106a291c52308390bbe1f282eea393147c8e3c40908394716787860b1e31470e493884c90cf102420d485590ce246442a51c191d2204e4858812a37f093405d8202a37b05ec0bf8026a37705f40bc8026a37316cc06f80db004e13bc2bb85750cae11528dbc17302e2009a1fdc3df07f546d63ae81cb0aed1ffe06780fa87df0f5c1f747fd8ce612e43e885ab019e091c2e088e311d21ffc3fe88cf102624242b480f908da1a628d9c07b00fe009a8d8cf2505a641aa8d7cf09201a0b347f851ad85a63d0a8d5c21f044a081a8d4c1c70396115a8d3c7ad0f56102c20684a8a34b4694885847f220146962368467220d468e1108227040d09d61318274a3431ebc3d381c90745467e8578695215946768cc919b99ea12ec56b5199897212bc669519780c20194119441f808a107a8cad195232e00ac0178ef2a32f465474b80351d0d46560168033006e3a228c9c2cb05a23fc28c8c24907d9) (ReplayFast.packedGroup 6 0x4d9e041825326ba4d9611681b4a6c71d5c2208568a6c30fb49828196891b035c246531f8b364c7a9afc7690af50de612a837924754c7e11e84bf0156495c98f88e9042e204c07c535d8106094c086535b82ea0d329acc0cf26a94d5e02180bea6ab0fbc99280f8a6a7036c08a53518ce64cb49a7d3090d3124d63c08833906624d29a6c1c30eae0e32417c82f01f14d2e0e18568a69305d41a75347857a0e9a9a2c7c70b2e19ac977d2ef0b8148e691c81eea6874c941f7534182d6065a99fc2510b914cf60e58578a67718bc21e5339844e043a99bc1bb0b1e4cd63a88568a6672214499531f847a4c7a983d3070d314cc63a9921f0ce60aac981c905248e21dc98182e4a65f07543b48578a65b08ec993532ba6424ca644788eb0b854c9e3e983eea64b2054447532381ba0bca990c7d507dd4c7e92b931da48207ba98dc0dd25f54c663ea83ef262f48bc2e0531592121a6a989c1b903dd4c4604c80c4a61f11c4799530d83de49042e0530b8f260fba984c891121d4c1e97f85c2a60b209c4475303842e0e32980c4d70acd4bfe475890ca5fb22bc40652fb8d020bca97cc68b05e54bde33c82e6a5eb182c20b482f902620ba44cc8bd11311fd648187f4a5e71d442b352f1a5b64bbe3c092ed92262392975c9130f014ba61ef83fca5cf223c47592bea5cb226c41d52e391e2238a970c24f24754b7e02c805b04654b7610d88f4a56703e434c8817121d4abe33f84a69f47180c7d149398ea224e2943c0d101f549f633f86a6a4f33ffc301900ea4e31f1c936c59b25b5496e2828faea4b33cfc87582cd20d1490e07082eea47b242434c52358d020bc2918c38d1103220447752278efe17f43c051b981b246e2905c043241547e62d491f88ffb15fc3fe420f8e0a083a911c3e524f9488611e9242834b02540d245bf8f9a16fa90fc7c524b5483e2fe920ea43b1814902520787ae48c28f4c35923d147ee2d992b2a32316ac9574f5b88da49c24a1c03124f125063ad922685ab0b4416a493f87ba4a1a49ec3d724b124ee131926c855f0b4c15749398b5648d2497c7e5244123ee20188fa925b00dc8fd492784c6487248fc45f1eb5246601e92069217103491e48ed8072487a470c7d7244509c6131827087e30f5c1f842e587ba0b92158c26705611126202844891ab09143ff45c18b521702212c403084910ae201842a867b0f6c19e428584ca0a12141c26505050b9e1ee82e685c30f74170433f87b60cfa171c3dd05c509de131827684e7098c139430184d20c02449c3d723210fb61eb83ec87d70f5c1f543e987ae0fa2270c40709c1109e20184268853100c214442d880610b226ec40709b9139620384e489bf101c26f45698b5615a2245c5af091520d644988349123224c448488191262202439c89310e5218e4498862902f224c40b421b91da086a418c8ed106122d647688b4910b23b446a481591da2052413c8ed104d00264428008909722144254809910a2022435c88510d51fe647087f891bb238446e480b91c2202a45fc8e1117d015e48580569213242c48448b3921622ca42fc90b10bd230e48f88c29193247c4644913925e24b2468c92f11a121e6497887890af24bc42b48f1927223c23fdc9390ff5233e49c88ce918b24e446248af927222ba43bc93910ed21b649c886c9207240c48948839206220a43ac90310e9236e48c88da91572464455483f924e20fa3f6c9270fd922de49388b68f4b24fc3d2493792861e9247bc93b0f4923d64a087a491e724f43d248f1926e1e922e9c8f30ba520fe47885d2907b23dc2e9483b91ea174a10dc83d043520e641d821a906b20fc10d48019072086a3fdc8350435015e400805680131fec00447f98ff200223fac7f500111fc63f880088fdb1fb4004438987b20e221c5c3d907150e361ec838c8acf16ac2b3452d8b5a14b2297c5ad0a5d12362d7848c89c7101c27152db8b5216fa2ddc5a90b7516f62d485bca57f092495f52ab87c24aaa20ec40908394a361ef928c87fb09741fe441f8812107a94ec26d25394a3e1f0928ea52f103c94b489f86de227a92bc24724ad48b63ea922ca4df194493752d984b24982926c40d2499493e206924ea4671034919520d8c0248328a1c40d2285486e201921a8837102420d44ed8b6613b28f5c3e523d54b5e0228866a393182c8e451cf808e473a178c3e505e10bde1f282f6895316dc25442b984da0ae215ec26d05790aee13682baa5ab103420f45738b6615ca20cc4090831105e204841688b3103422c4453881a114a228c40d08a1128e2db84a2894316dc25044a78b6e129a1a5c3e306950d3e1f1834e86a30f8c1a844f3881e13ca1d3c3e1074d0e861f083a0873f0f841cf429384d60a4a15fc26d057d13ee20784fa89eb103c27a443d881610f229fc5b50a7d0d261f18348869b0f8c1a6430f84de0c3a160c26d058110ee205843a886f102c21b4439881610e222ac40d08a9115e206845689f3103c27c43f787be0fda1fcc3df07f10fd61ef83f48af716cc2bd45778b6615da2bac5b30ae915e62d98578a35310348d445c98b621722941c26d2505497e127925ea4070f8c90152d3808a472a291c0470a454b460ca92cf91ce209648f8824906f20dc10d52cd8072104a466c8ed119921be48f886ea597018411952c98d021a82963c2530229)) (q (ReplayFast.packedGroup 6 0x2cc457ec23d27e1082e92e80dd04b20f7c96c820b095601b4a2a836d27e64d7491d83fd07ea1f043d387ab0f5a1f8c3f383a9079a0f0417a827b05322bf415b8b0b19f22d245978c72961712ac5858ba126ba01b42558b5b0ea62bc4255824326892d6e5bb8b2f15d92c2e9ae806d1616325c62c8b27165f0d64a334b0ba6ba0aa43a9938d10f621dc412892b1616166c19f4b0b8f021dfca3b872728f10cfe036858f067e2d3463c823706b24eea19fd28300fe01ec13694610af2103ca32809f23650ade15482b71946344c68b8bbb0ea64e3433288771256514215bc2b7165e2be45ab8b5b0ea608f42cd9474856f4a0c03f807b055209b40368243067e2f0c6428cab155605a40dc85c311ce238c412887703260e340a094411a165184a0484ef056e46ca19fc243067e2e2c5df87530cca170c97788e30b0221dc5da838d036e15e219fc2430b364e4447388e311ca2094437887712264e346538c5d0cca51cc0b4819325de1b3c09d879b06520be419f4afd81ba4d7415484ab15fa307c5868c2517ce2dac12193910ea606e49184afd81ba4a0c9ae82a900da12ac16d8f5b057e007404f940d0466059c29c8c030b52516c57e8b0115ce2bfc5858b0f0ce20f6411e870727221d4c971545b84864dd42e1835911c62f3c5ae8bdb10ee4e327adc0dd00fe4d74136806d095617a415b91b323aa15742af91bd046604cc194851d1eb63084a2d8b669eb751a4a2f8f5aa8fb0d64a3dc1690e0e0cf2a34d46906b22f4aa3ccf3f05a6402aa3bcf2f05a63fea68ac1170cd63452a30d28304da15ec04f81cf057e17a40134ca1994251dc6008b6117be1d440dd838c994332646509461174551de332943f0f021d4c64a54758cca4bbaa39c6650f0951c60c0853ea8df160457d546d8486065a8d6d00f235a43baa35c7050e552f560b4816b17a951a66038b0517a6519e0b49458a8cb04d40988232a8c7199c3318c24976f165c2cc857f176d51860dc838ca8134a0c15f801d013e47eca04857aa8bf165c2cc8afa9eb72c3c7ad8b0aa8bb05841004b598cd6199c5ac539d8b2e16642c88baea4eb4e7493a545ba4ea168c7ad80b518393d6e93a86631eb645b2a2cc7cd26eb090c9ba4ca18ea61d44650545786da48eaa25c0dd04b2512ca2ac2f328a70db43d5923aa897497468b83c119461d4c1e68bbb0372307c1d482a9071a512c43b8d13125619943e29451a8361e02a25c0dd04b21f9c8f5944b247549761e7925ca89f002c00a80c4a89b03b4061544b852e4b22a24c1c9078e0802a23c7c90ea2162c9c1544587c20724119544383920e92a20c7570ea63442a1fc7d10cca1d442c08780a7b70af434193da95cb2b94689543d8d1603a4253543b9ffa3cc4162905ea80705bca015439871a50e41f7532185560eac3ab81c326420e34a1cc879111150de25c8cfaa86b21dc1c65433895a12ec5674d0789722b962568d0695c350cc57084b915c950ce25d84bd1a254fc60dc87570b060e349f881eea47b168c33187c5047a12e49c8923d25dd4e6611c87c5015a4e62967c8f1259d48e611c8815106248e2a18c0ad047212eca17d391285b470407c53cb8fa2091c9e553b7a76e03e2a15c24726da03eaa14c03d0179509e0278284a84b1334a03c68b280d508e177822d06a1508632c82bea83f13342e4541d8ea21e02a0dc5970b462eeaa0cc03f0109505e0bc8348a82b122c45988e8a827164c1219411a5b64bb43bf540f89f61492a06c233030600541448684a5df1f1c977540b881e10342ba540989ce060aa03c0e905e950160e48204a8071c3419d5401894a4a0c97c53ff839e08ca9fec06d01f54fee3f485c8a7f31e9c3d593f78af24fd611391dca7e70d9c91d93ed8f521eac9f653f1906221fa49ac1b90ea624d40f7523d91d21e7491e51e5808647929f7c2270af14fae14382f105de1edc9f553ed850e0bd49f5c22d069d4be607492f8a7d301b413d863105494f9e1289388a7570f849d553e5807e4b7c01353e3a5da4b6a9f0c22702294f7e0208418a7bb209444583f0a7b7196c8ee53d980ce14e4315843ca7af20ac0f7531984924c627bdcf7b216d4f5646488e6a7a7234447253d187de07bc9e7c831111d4f3606880f8a6df4dbc20953cb8ce2034495953c9a1b20b4480253998cc64e629e3c7db267d4f163f39254a78707140e391b2a78302ec92553bf827606529c5c1b927154ef60e281c7004d4e2e1da938aa77705a40cb525d84b249729dcc1cb040d4ede40988389163234445852cf920a1a620ccc5c3259e06629dac7a90f621e329d9c7c907724df29d8c7130f7d4ebe22093ad8cf2122a9d5c76307461b1636287bea753093c3f383faa74f19e417253a5849e4a129d1c63927431fcc421539f80be02129ced39d08fa11ac85a539da176119c866539b8fda210413a5399819e19cc959539783720eb40f7539587761f241f75393819e03e29c8c59b0f8e17029c7c7b307494e360dc938b8ea60e329c4c7e50b914e1e12487d50b8547462da91d0a70b1f249c1c3ef27031e049bfc91311114df612280af26a94dee0ab814d004d4de6143834f045a47aa9bbc2ab07194dd62e192cf032d4dae055936aa6e7011420c468585de0bd434282bea6e3085c9aa536f909622729b6d1c10b854dae06782ab01f2498c9b4d2471019) (q (ReplayFast.packedGroup 6 0x4848fe86d90b1e138a638c35506b631c26edc1ff0189375e63083591971375639e8646914700c4209925100e51fde3fb88a29ba702a43f64dd186b20d6c5e84dcf87c20f8c1f28dbd8576524415c4db9900e35da5becb7d1a8136d602e82929b630dd43a448cb9166232a6a2c03b1a8936b642582769b4b04943f64da1820e366601f81a90109364e0b5946b1b1747bc0ca4d87a64a216449f4d498076352413b4d7780a201d263cc037031e31e26b8c6bf025a146c9454d4990861fcca084d45a6de09da6a0cde31c0611ec6fc4d358cb6028c1604d2b913a349e42589269a3b00bc4934b7d9b7a525c68e85f30c1618341f283e30baa0a4c02e83e10bae005416085d9002e0c3c693804b001610646958b7d1c9e5264723845708d238fa695cdb11d0639fc6ea8e190a2a147c1638e6f23d2364a5bec3e107ca0b045be8d991bb6375c28f802f1a5635dc6e989271a634eb49074b7d8c2e100c1338b7d1b7236d4695851f0c9a20fc6b88d311b592df61338617080600bc69a8e1b1d0a145432682c71cea09d435c8b7c9a6b099c30b84031a56249c42087ef107e23ec328864d0906115472c4d319222483a695c6b30d6214547094d279a92351469a8d411a4e34ac698864d0806185c13182c70d6620fc42082729b074e8431b4d698bbe115268ecdbd248a105c68e88669ac3048435884e09abf19248a148bd917a228a6a7c5fb2746249a3fec1c30eae1ff26a6c60504ed34f61c5926e9a6f16bc06b821a9a47047ca284d1d89fa525c1f083e307ca002c006800f0052011c02080450526177c2f086110c4a0b041878d1d1a46392c6e78d831b4238342fd82c5023e09d4424881f0292078c7234d2387c20f941608d371b26362c6918d711aee17ec02882c504ea210442488430fde201c3f9842900e618dc24180ed240134de1f083e3061e0f9416084fd1a6e349c6958d31058a047c1388849103e05240f18d3c9a6f0f841f1830f07ca0b04a4c84571a6e11ac0458dad04c6014420183e107c60c3c6a787ef0fda10ac090811f0a4e13ec7094d4b908221243f6881f0152052268ec3e107ca0b046b48d5f1a3a35346a5805108aa249c24188410fde23ea6acc8bf1091353e401884100e602bc7ad4d379b0e38fc6e88d371b4a383c2018267058a0224028811f29363d6a6a5cd691a96357c6ac8d611a3a35346a7840304d2047c0288091124e526e3fc8848a48b12ac11887bd292e129c3d7822310ce010402292450b9250cea198cd309622b52a4cc7b5045214542bb549787c60f94a4ac62f00d20a4aa49c037031e5142a48c5df002a0a4aa47c085291b005405f548b8a6210f2212c61708495226298948780be10f2613c60d082d21c61da8bdc904f21c44138194962b309c1ac8b14a90b1afc37e51e98d6600dc13a884110ca047c17f88471206142449d86d90dae1f0c8f4548387c20f8ca40c1370d960c3aa3fc60b26a94726305841e90ab011c8e442b1920219b2001c003000a0ac442a8300a8eb332c1ac8c64a8e7218c49b5469898a0452a33c3e107ca51525eccbf906aa2f62a30c6b3023e518417f886910ca207c488814706b61b5aa30c35706aa516e0a392c30dad515604b82b8a8a3051c8f98926a897185c028842aa88300dc0a39415a3e609daa08c61724fd4a462989290a81b14c4a04c62308794fee35c812509c11076306851d08394fce13a93f18dae4eb64818846a6ab010443352978d7e4a5a992c6730d314abe26292aea63b0f643a988f0a5c721b444352d9848a4d52918c26d04d60bc21bcc7e706f148ae26b84410b0a45a2364c7df0c8a1a82362c6c90d8947863a987809eb700dc1384d15815a08e40f74d0b8c1a4b5a683c7e504b6131c2e44cab81ae4eb2653c7a90f6e1a82651c70502d614ba650c24701a250542e14c8584aa0fd263dc02f0c0a31e603a892904ed317e0ea87690aed31763e3941098b7036406d8026983b4c941f84bbf83721d4c1c5425d84ba4fea5ddc57f088212b48b14bb5848e12d49e6433d8e1a05bc19e4b8b84b224d2105c25901ba082ca2a4b838b3607ba5bfc16b0e0a14b2439c5a310e52df6425883c96ef0be4367832a96b715fc8734afd8c0e104a49ac3710fc648ea439c3b512691e7e397879f0d350ff62e1947d10e623ba19fd1bb004e0c141a642b7812e09b491541179a2a045c60e420b84b20db491d83f507be082c3f380dd0f560bd414583c1056e1eb43d38097057e175c8f182a6856f082c04b825906da0fd41e082bf0bd2037491d87ab05ea0a241e683a90fce1eb43d387c107be0ff4154826d014e497401e91b328ca518415b8c0316b62d8215bc25906da48ec3d380dd0f560bd4144820b007a0fd41e083df0f5a025c15f85e904da46cca329461020e50049f9808304f60f341d487e70fc61f041fe80a724ba0b6c19f82b71a0e512a19fc08300da4a0c1548afd192e33e43a98ba103724e3443d887f10ee2094418892b067e1e040f78665046e2d4257ecafd16b647842598ba296b708f45948cf30b364b6c47188e510ee244c6504b29847a06ec2c18b0ba63a4b6a57ecb0b04862cbc2e188e311ca21dc415891316522d6c63d8afd18bd2d6e2cd938d03de06ec62d4b2997062df4a1f8b7e96172c2c578823d0b364e4447188e510ee20ac9c681ef03762ca2585cb4f15f6) (ReplayFast.packedGroup 6 0x15e02080571d6e0104778405782da0be40148047008213f432d86490d62101c131860500ae3d1409081231082211c6928d211d5a3a64429883f12060b4c90e82af24ee1b6436b86770ea61f0c38188f710f20e2a0b6c041008e3c7402b812502423a7202bc4fd0c0a002c01480410d62196c7a2884712061b5c36c87c304c619242038841107e22dc2ef84e309c216ac2938751087a3afc2408ebd0e16098c04482af0fda0f7433b816d01aa0a0421180570f493afe75f8edd0112108c3f64f45a41a09d41628ebe9e3b010475b8ef189023ad275cc0410052011c75781211d72002427e8f991de13a261678e889e0b47d49064ef98a121ac409081e30ac647f42718819916e2062751c43d1d453bcea4788bf917e21a245ec8bd09b93b861c782be8013002420b4e958eba15ca747c5fb04e93a260f091f504e93a1e13185090d6204840f191fd1032207445b884709c624b42b08563058a3b8475f84438cb6115a004c0450082011c208860d082a182c22180089a4f0dd42af40b780de02da221c00b001a00a422185090a0643a2221c4431f75348e2af8e6f0fbe1efa221c4431d3506c60d881a30465110e2eb85d51dea110c69185d70be63e447d9845505a609d442087ef09063c346938fb09cdf157c38785569a4f11e42478fb49a473fb47cd8fd70d62347422b8455108221242b084830fde22dc4038f0d1fa210f424785271fbe1394078800700e5110e2368fed0a023f9a004c5d70be61754014800d0016101c0048d231a4e110c7818ef31e0a098c358892710821fbc45b8e6f1df6192c41f86171df210f429384dd0ac63bfa737c45708aa158424184dd1e1a149c21e8ef88887175c2f985d5080e3a1c7f68f9b0d62098c7378fd100a2110c401884100e602bc13a44438c2e1fbc41f8f0d0886120c22a8fd69cdf1ac421e8527124e3a244208fd7116e39bc22b4e8988d63f9a743c5d70be6175474384811f2d3a1e23c82d304ea21043f78e871fc211b47ec8455091e120c7868fd29d0f3a1c2368fb29d0f1ac41698275108222dc3f7845708aa158424184e309ba001c293843d11f612047e74e6f8ac21372693c5f31d5a3a5c7578e870d62483442389030db21dcc7554d238bae17cc014800d0016048469186b11cde349c75b8e891d1e22dc4888eb70d62483c75a4e8f89c6158422b846d1d65349e35881211d2a349c271856108ae3a3c2b18e909a4f349c4604e9584c640cc7f486b10242138c2b084571dc2158c7754e6f8be6175474a8e6e9e1b185c02884289d2b3a5448a881f1e393a562ea85f31d2a1ac42eb86d70e3e3c3446088211e3b47f405a8bfe9e1b1ac409084e109c6149c2b0843d08ae156c0c28147103620147868d7720513c366bb846d204d3a5635881211e1939be35881211d2a39bc786c2771082212442388b7103e240c7f24e6f9e363c7435889170dae39bc3938f0d06223c2a78ec121104247f40a3818f1e160c4478681e51e2d3c4630c94269d2b1ac40908e95028e206440d881d116e201442384e1124e149c21e8d771e213a560c6818f030e0614358812106520cac1ba836d06c20ea42ad8ce3195e31a429387250e420fb4270888b111e230445b886f10622084435884b12220cec8fe8301124e1b649cb87731e35348e09085f30baa00a40058f6f1e3a3a547a98f450d72348c13b81851082210c45b87f309c2149c21e855b1ece1c7c31cc6170c713d4e0908f1d29263d4c13b8849103e05241888f5703ca3e2281bc4c308753dbe2f98f6f207a048401482771092207c0a481e323193e669068849103e05240f18eec9edf3dbc24090369edf0b4c5ff4eef8cc63382004c5f31f3200248c7903b1f1a0484014920d1092207c0a481e3231500262eb85f30baa00a4006800b1ede40e47778f8b04c60024819c8c11042212c8fe80b51259002635881210052003400584e109c6149c2b0843d08ae45848b88051011600227b7c6b10242175c2f985d52066471474994a9001252ac271856108ae111c7b754ab84c6230445b884b122224b433586d8a95304840288f65087a149c2708dad1181002613186b10242101c3f68009103224444608fe5828e1b5c27081851fc940ce7f4848120653fae4608821028d3fa6358812104c60b4c49d892d030a210442388b71206138436b8fe58a4e1c7c2ad4f999fd23fac7cc8f010d62483442389030db21dcc7f254a78e3651c2a52c5d70baa123c21d94a3802a1152a4ec1250602527413a54a18c0e4802a4fd3ad0e5552764328840a9334e543fd8886a92f08ec9e85415a82a0522a47c125291d5246303803b04e9523e35c84e284ff34dc47a427d96fa09941f083e504fe09f441e87ed0c92021c16054518f6a1ebc3c654118f9e1cac1f893ad912224929d1c86b10794c963e783f0a4df0eec5f452518bae179c37e52458ac6138a902c6232911393e2e782fe9c73366c72786070c0238e2900c03b04ed47a600e800f01813d6e00a80c09d0b00f4a474e83801e007405f4e7f83b2030a727ce4f1af2378ca418d450a0e37d273ac01d018939be28486b12409393e7278de29cb336b448b4b1186ae0d6c5884e4f8636520c6a28e070a0a37d2725c5050dad391e39386d69c7f01cc47e863680070e040014e1b8c2e18da70cc05d1b31384e35f928a9c1f182428e91c69c1b)))) (q (q (ReplayFast.packedGroup 6 0x13eaa62ce8d0b854086383872ea03f53148108469203d5316232847b2055530e1898200a983017c94454bf83920e8aa5ecbf70cc62feaa5dc0dd05dd52e606e824d02293c3ea5c901f08da3c3aa5cc47f08ca3c4a48dc097018121b6383886d123552de00a8084a96b0874113810ca2b7456c8b984671f1d200e0278283100601caa59c107296300f406054af849a0802a56c491228552a6359811f0601527606e948f849a04327b7c11f1edd246e48d872aa8e30bac15d51b9844e46e26a5c5091a9551be35c949c8333090c0cc4e478bee391a924c24524913b6e2818eda83bf1f0c0ef4ca1896a32826c3c6731b0d35262fc8d48a8d751e487553cb896e4f2a5c1c23d1705504e3e39412a73312f49cc53518fa64d42998c3b326614d661229358933308f44cc5027848e409aa15c03704ed3d9e2818f66a84f17e4966412384c6048a69bc3dd1a6d4ebe06b93aea6c7070c9b15415848a4e4a98fc3bd263d16fe2d485bea72b1f9c91d525782fa495a8b0c71b22c14e461db932c9d1f00bc74740a982ea02a25dfc3b5177d4a4628c9290a52f08ec9ca4943847a4e42200c401128524be1ef892e925b098c49648938faa224a28dc51b252d4abe06f92ae913f1f7444f51b58b6646d29ffc36d07a94f4602293109f2f14247cb40b7880a022c05b87eca72f1a1415c538d8bf248029c1c61f0c421efa9b8c70706754cee04b809305e54ce62739315839615da97fc5e30bb6191a973c06708714b0e112821f04054a3e313843aa4ef018c1195257851a0d3a924c3e9249224fa922c24d01b608ca903c11f1ea547d61898311040947962db80df046547161208194a2e309ac205862f247d458628b94709333160c96d4997932e26642f85033a06611ec81dc465224940ce88d8469222d40a634185f0a04f033c25f942d24ad3fb63ea92069fd319943e286988d831b0437e4fe5812e0afa7f0c7ab0f661e1a7ecc5b327fd0cf63f1833c9fa7096c26381129fa3093c1fc4fcf84964d9c04180bb017246dc0da4fb1847a07b25a9c35706aa2d4a417c23b0156034441793969f331f34a354f97806e352a7b7c6b305fd3d9e09092449eaf07fc8f24f53806e50527a2c8c512353c763e68b289e0b22944244ef98c1a107a63cc5fb2926001c63c4ef183fe4d5a770c5090dad3b7617982929db707943bb8d4a9db31bcc2ab4803a386200a766c09705793afe40488a69d7b05840614d118afe344275cc12506010a0e30c804f05053ad6203850512853a8e12487d525ce0fc274ec4b501a250aa74dd2ff0d313a6602a861d0851352e3588d4b23f93a5e3a4855c9d1b4a94397452b8d661b62294c16b04861f1c96892da8913179c27d44878a5614a4244848725b92d2e25c8b4a9d1324743974e87a6fe1df26d6c71f0ab9352e96186d89a7b1e3418f8786969f0d341a78307169b0a3c2f8416d82da34f45a6859b169d34f62c1858f16a934ee1e9878a9a43035c9d3493392660fc2579d2ff0d3524ce98a888c926310e421b800b0baa219a429c05f08711e963e387848e17168c25e80ad04721f141dd937127a11ade3b481d5074919de3e487512705186e77a8fb308ce3eba211c6b70ea60c021bdc5970e564a9496d433d84aa0dec91d42dd84d60a7a140c0692675077e2d485930da616fc952872a83b70f24947416d95e651bc57a40a986d20d3a02bc21d2671014e0048eb900ae014c02080471d2e048435884fd005200340b68eb308ae158427188c1104202a20b6c04102d902a68fe81e31d69014e02b8eb90d62002427e802904c6181405482811d120b7417c81df00a60b1449688411092211c42988b7103e240c27191fd0db21b5c0ed81e30f861d443c089331256221443b8d3d0ad1077e35884fd008200a4006920d1e0a21040f188b709c6158422b846d1dbd014e01480a91d72181400484fd05023a2413186b10082101c19e892d127621044248847116e207c48184e309c247f436c86d70b5605ac0ef81db03c61f0c3a887050f0224c449988c9110a14bc2b4808b0ff2014c69d821a867b0b7401480a91d72181400484fd05023a2402b80450082011c006833d0846207c8fe8ebd057e0e3c74644238c0a21247a28ee11da50b7601480a91d7200241408041001a0b741698eeb067b0b4c74342dd8052181427e8e8904c61ac4020892d1276210442488472386219445b881f1206138c27091fd0db21b5c2d5816b03be076c0f187510f861c14766830105fe0f641ac8197104621b443b88c50ff623c419e938d0a5e0b7430d82af80aa0a0a140c041008e3a6a054c0470082048474d40579d720024020804700ae02a40908ea508d63aaa054c0091d72015c35884fd0082011c014800b01523a5c75282630c0a022c157884105010abe2ef8649080e22dc41f87ed09c2149c2118ea28503483475640a99d72002433b82810c0a010405482af0c921ac427e8029080e230441e84e10e16108c6a582768e17002c2ef8527087a015c0208ed908d63b6a33bc029050218146d642818082015c14042af84c63ada054c057008202a41318280815317f432486b1080e0abc054883e855f015c020884102460a06759816d88d63ad2091c2d3125902a601480570bbe1ac427e80410016101c45b84e10a4e10f405487ed08463b6477c8eda8153022c75980a91e09) (ReplayFast.packedGroup 6 0x5732b0ac7bd0f76584e04a80930465535e3de87bb05d60bb4a6b52098f7a1eecaf8959124115846031843aac1f195415e560d813e08cab05d295052557968db95e5004d582630f86290549573e125815906e64a64102808100fa07140e3802704de0c92ad2c3730cf619f433f87b704a6020cae7935b23ce495c0ba95a5251206d429f960782ba1552ae7c08306e619f434095cf0d3a0a9ab02c1f50189573e0418373258e036cae753e1843a4f82b01c30303b65806112834cabff194c8a1558dab1a32d2afec043018a57ee00e8164abf3089c1d355f78f86165c96d55f586b61664a6555bd828216843e395bca7d3087c9f454138ea60ecca0954f786b653daaf9c583037647e2986c40f18be2a7a920c59926192e0e2cd9241170557c632a82baabdf233444754f7876e05042c48214a97f016c0c152a589662cea632c35906b63192401c68129ed0ff6121957311ce24743e6816907fa200c59752218b324882185c3c7061652fa504c3592549263e4c7835914113a36ab987051d19508e136826b04de508aaf6d5a50a7d57ae4ea89d30be157a69d788b5111d538e31394e2a3cf0da41535021a3ce4082af3c15b018957960a781b4abc709ac14e4e9f86c63a7aaf0c247096a170aaefd3af17e524f611d83bb127a4eb4ada55dd836e0e9aaedc5e10bce1a32adcc5af26c61d5cadc4215846e0fb4445888f104a20c410a55d982d21c1c6c54bcf875e2f3aaebd55116b957569018558aa37546c40055d3845a04529f4c22d02254a961219573254a4fa2ae8ce8f1e0a512a9f4c7cd27d1573e149829cab9b0a4c15255cb82ee1552ae4c5e90d19571e3a99412ab8b07241e383030745570e37c8fe0ab8309ac137834aab7f195476655bd846e4b6c47388e5104a20ac10ac215032956ee98e8753076a24ac3bf55b991a223daadbc61f0c8d0d9e1b3923aa0531a1c81445658aca122aadac7c30da61caaad9c01300420312ad8c35517b556be1e9878cab5b07240ed55a786c20a1cad349db881e102c4ed94a7139556ae0218164ab530a1c1b582a4ab4f0c1c1a552d18f561edc1ba92d09ba32fac1aa8bd297b337445ec480390064082ad2c26f081e1b2c2f855a38972300a9f4d53f165e4fa481055a186da0f3c1fb49eb9302260c2f849e993d227ac2f849e393c2278c2f8559f860e0d32acec36326b54b4637087489d3f0c1c9ad4c3f848605049688e9e8e6309b413594ba8e5b1cc43ca872c8e5f1c143974c37986e30faacdc1cb040556661b982a6ab2f0ebc3a995958da61dfaac9d5750d4503ae0758232ab23026c15e48b1a6c622c49d74c37987a1b4c61b558f895a2ceaac6c4ad1959562e13d829eab130ee41ad893ca7c74f8c8f054c986b65322ac3c7c726e956160908f52ab07145429f4b6787762d9aac0cc03095a2ff23d2c59704861e92a97c7c30da654ba419c0b5077a0504419557f80ba0212abec14103e153661ba94d8aaf70d84ab4557986da24ba6c5cd8b0e5555de1c782baaaeb19fc26548338cd6168c0f888330f0955ce3e685c2aae302b45b0556f803a005c075556da75e3002ab5c35307ed55a61819202aacf06041a85565879a4ea2ab1c2370f86166c3d2d3e30f4955860b7852caabf307c1ac8bd69007200ca68555d80da0a82920d24125b5556e028944b1d7f3afc03955598f8e164c96d555789ae14b2640c35b06aa3202aaac1692a59554e12691e4aaa3166c1dd94caaa9f0d84196554d86ae40826d8c7b70f5636c2aa5c28706c20a7aaa4c30303b5551e05a85992a8555160b493708fe320143f85543847a4c4e1d89312a62f1f5498b8892aa831f34a9fc24307f954f63e885c2aa771f442dd553986ea0a9aa0ec3bb17b54dfe49e937f283954de1b6923aa9af535c11955358c2e353a47ec05111fa386aa99d1d5030554c638383590e5d54be2ce8784aa5b1f549ba552b826608ca8d2c0df234947c6383816923e1469604a809923ca53e42514f4ba34a3d447a484651e9554a630e842caa4f07540e684f8aa4b0dac149552383020d3aa90c5150831547e00b808485630ac442240f5848e170c8e080f4855f1874157551d877624f2a79c10d29e604420f9c8d1111107c60f8820d03e5500e17c9402842b08540f6551b90de4dc2a8cc59b128649040f955178876039417755158a4e1572a89ccb718de0d545a25511839a46caa87c38f065154363e7936184824d82a85c3750ab953ae04a94eaaa130264060550780820212a82d0251e36119c816550380b614faa80c1d5074d53fe02294e0a03f19ac67e484da03e40b4812846320690a0e30c8283109a18da971c7cf04824b8aa7ec2411d1153ee38381dea9af089ca6b82eea9f3019c29c843c900700b440154f78d161322a7ac24d09920452a79c25b099153c627c853ea9df1f3412185c2a91b002ca4654ed895a5322a75c1f7017953a60b49374a9cf002ca7054e58cc63022a71c49500d210eaa70c09503ee0312a5bc00d296d537e02888a2a9bb301c1ad8beaa5c751f497183ec95ff0d5c57f54db8a2a529aa6cc7ab0f6e1bc43218748a9af0e5404f8684a9ab0e5415f54c58f9a5312744c3ed1d12222aa64c2412991534e12494c4a9a34b442e154cf84925322a66c22d0219532e95f922f112553263ea9329112523f647e8072a477096491d54c7a8ca)) (q (ReplayFast.packedGroup 6 0x54f27acc495251d2ece5d98cf49ea34274847847f1e5d3d367b48f6108e211e422f8f589e933d447a6847108f23d227a6cf4d08fe440a7a8d10f220e11cc7a851af820e1a8a8a4c46f08ba42d27b8d1af2d6a46c41628f409ec33d84230847322913d867b0845b1ee15b2602f928ead8f40149b790b6a60b065c98283e8ad4f1ecc3db853f044a15da950c58d0b32342292dd6a724b64a82b62d6c51f7e142c7d756c58a1e14348604ff39fe641c2b61c69d02215b065cd84af17455afe12d84c324a53a6e3e88e9b2a755af606e810caceb1f44b3a5309a6125a1ab5dc30325553fce7f982cd1e15568ead18c04ad732fac7f68c02a43317ec0289218ad6f050410a5071a02e3d441629070ad6b46bc16391b0ad67037408756b1a6124c9a952d2a516894c269849682ad5f2da45fb56ad84b20f3c946536fa922181c01d936ea09f0484283904ead570cb41a0832aa4f3181487750398bfe17e481c4ee98bf6180430391589daf0d141924ed5a1de14447de4eaf8a3258f2754d2790c0a181c8604ea19daa3a8475485051d5d3b5676a85110a0e3ba276aced70a123b52b54d00129be3ffab53d6a725413ece7d98fb908c63ebab53c5090a2242e273ac00f1ce95a9635886d8ad3b3b2c75882c71d755a6e86c82c720c95a4e37c86ed0abd59deae993e1022a4794b0856578abe15540bb853eac131bdc37292a8abcf0eb4b4955cd8d0648ccb1b55a5895a3352a95c2eb2c1d4866017921904ed479e137952aa08f014402790468d971b2cb2b51938c0209da63fcc7f2b9a1a048c991e70c825692ae6c6452ced464e3d987ab2d3a341c63fc7b30f56464c63f4d3d847a56ba63fcc7f010634f28f3c08306e6582412982a52b9a479cb2995e7296a4b2aae1d00505a63ce263fcc7f0f561eccb4d96a52b8601fc39884191fc21bdc372927b2b671034ad99274ad4b1eac3d991931a79417e835905eac3f402c83482c721d534f63d987ab0f0e34f4b0f55c3ab861ecc3d59192ad47117c23890b4acbb41841638ffea0c740041639062ab873f84b1595c30f661eac2ad878d1a7a0c64901965cad435a545c78beb0762321a8c9c6ed0f0d41ae8c9906b05864032b0fd62b054d2bd657a961ea0bf417c85782c71ff95a7e5ec8b02ad3b5a6c2af4d3d8f661eac69e569b8df21e1ab4cc7d115e55a5e67d835718dd5a56b4a83b7075a2f7ab4acb6107562e12b49c1b9292d5a4611d9650ab97572c0da4aff97b22bfc586568f87920e92ac1c55f192b560c2ae4af9837606e464a4aeb95d62be2ad7c7d12b5d587eb18961ea75b1f3c9d683f0ad1b1ef43dd8be5a8ca13d25b4cbe516d20eac5c44aeb86b62baab45c011003e0312ad7c4b90cce4c1a8ccc2ab1a4131fe3d987ab2b5d2d4e8cc8cf496432d4c63f835b16415a26a6e8b049443263c5104fb18376160c7d856878fa60fc2b42c53f0ab9592679f87271e85263eb24835b131d5a0e3e98698ab4b341cad256818f661eac3c5567f876e0fa2b3ec25b0b91496e92d8fb6a6534ca4916567b82560592b3cc2ab05c559de3d587b706ea59bab3ace9b0b7959ce464882c930f0d6c1ab8986ace30924995c7d5265559be3768748ac2b1f4c34b959fa6124c9a5f2c3b7075a2f925a7c3612b822d3a5a6c3612b820604a91959f1699579e0da96152bcd4e2e120823b15e12bd6b18824104762bd25decbbd075e0eec5c34bbd994a0eb45de4b818abe13ac2ae4af997020d5457c4881928622049c54c7f96a631fa510ca21134159b625586a2acd7194c2488450ac7f1ef43dd8655058258fc04d8232a483091c92056698da6164c62e53338f920ebc9b1933323c149060569240accf12d465656658a6a060a9d6d3ad0e59598e02a8284888f111ca4d526d8f8649b2528c7cf14a159862d18cc8ab731614adc565f854e0d0c15055cd82ea0684ae65573848e55caa76c35b29d95976153829f00ba582ab2dc9130ef554aea958026acb30a9c14f807d05254b2e3de87bb2c6a4b2c149557f853e00f4abf4e8d8f9a3a32b2bc13709f1534e38394d2acab584429f565382b24a4ab00c3032c020e8ab28c70706ae3a22a94c0552a51593e01e8084a9a71f3ca69406b886201aab26c3bb2be90c1e18386cc9d731acc75c564b94c612b4529558fab1e2d0a575caef06ae2baab24c98f06ae2622528c7c319912886528835514414a969528b42a7c7166c9f154c38392530c1d1552b8f7a1eec097952aaa230744a88564784b6037c2618112ac8b0d3414a8350ac7f027cb164d119a2258fab21c26f026646cab20cb9319160ed4664563fa836345a688d41b1a2158f60968164ac770ebc5c256398cc64bbab1bc0df094551d63e687cf19893a263e78e88966f036c0354b2396460d5c59b4c81990251d2a7ec7cf29f958d6032960aac6732dc67d835b16892ece2cc857f176558c6124963098fb33149718c7cac6308f41218aeeac5f495c19f562d8caa0b02b15c6092b6d58a630595b6ac4f189c21b54cd843e5332346c5d50d19589600c801500160a348dd806aac472d0c1ad8cf6ac430d6c66b4c6b82d605a463555d3843e574ab0fcb35046e2e4ab0ec7cf0fa633eab0dccb7097232d2a8cc23d2a311a362eb868cab9b05cc0d195ccab93178cae4560b8f7a1ecc3dd87ab2c1558663298454ac2f037c26455cdac12) (q (ReplayFast.packedGroup 6 0x1a823d0c59b047a3172377d705245e5a1a36fc1cb04a208122d3c5872321126e37786df0be1112611e8b0a83a70c649014053aece014a0e7c1d3039d084e01e973a80a7334c02997732e7e126c10984ab27f2014c30692d52e921122109c49b2eae1fa410985a70b56339c2a48b4106b632ca3ccc25907e9084e2d585a919da126c3f485a700a61b3c3d085ab0f321cac49288911966084c3cc83f08b4f169c24d80530b5616a439d8d0e8b4f126c3f085ab19e1127ebad84a6893716a424d97670b5633b224dd7750956126c9fa853127dd126ebba97670936089c24f97610f6214cc2bb449b88965dd402984ab2ec6126c35e85a700221774433973e8b4f1034bb480528937169c0299775093612acbb1844b081a2a1cbb4c5f10c1a5cfa543d7672ed216a4bbc8a8689371afc2bb82250452126cb8e5779aeea169c25584e70aee0894114849b0f7e14dc25357778ec217c42258578aecf5dd42a09766aeeb5da42d68cdb00a65dce28e973eaee30d5c49e4449889239e2bb7c1d50ed20e8abb6c623290d5d86118822d0b4e12ac3df976d081610bc24e85a914be5d843b0576d8a7e15ac250576b86a60fe2bb4c4fd2ecf014c613973eaecb182437e57638d0e10bc253576180a61834bb08e5b08b638eabb0c45f08e238b2777ceef19c9073e0e78026aebf09349295381a7020fb29e7d3cf07d95d7625084a30f6e5d6e116853ea7df128425187b327dd4fd62b985750f664fd29afc1d526bd5d5e2d585a919d91d9642591928ec31d843b285f0ae871f6c6b5c75d0f0d014e02997571cee35ac2378e369ad75d5c02997431ad6014cbab84771ced5d5ebab846f08ea11dc6b692d31c755d6630285010eee5a92babd75725a6359c23c8e78aeaf38d42388e789ad74b5c6b5575581be129aba9c5ad0b5233a2ba8c0a108ad126e3db849b0a7d5d3e008802302c957ee00695fa8e27188438985f099a716bc2d48cd2ae9b1504676574b82325102029c0532e865d2c02984711c6a11d4029574988ea11e4ba491c6ae9711d423c88672e9301146b35745808a026405f4ce78b5616b467346519a3a36ba029d73f2e86382473c80532e8a1944460884b1a3a36daba2c4fd0a1e471c0238d968ca35d0c704973d1ce614548e38045089311dc6b640918b5e16ac04886510891391e1e386b69a3f1ac4b9e88b71222391a029c86725ae4d5420b8d1f00a634e628a8d38ae875cfcba1860b2e8a381425586a30d2a16b42d48ceb19ea15049b95747802e0592ba2d7451ada11d46b3574588f23812ba1d73f0c163802713c2791c4d5cfeb9f8de4ae5f010cb97574190963472b9fc46f1bf55cf62d585ad0d62137240cc81923f9479608291e4ae770264013419b812a584c0cd81052c9d5ce6049809923b95cde27e93de884b16bc2d6842491332264b9857358a864bd2b99c4fd08315cc62d585ad0242137a213c051084d5cbe0ff9310ad9b1ae417f53d58fba0fda297d53d27aa14baa8dc7750bfa19b298bc0d72d99047612493168237047408d811f2a355cb6af88d3523b95cae1f187110f7d5ca63f284c7242d110e0518442a3d7131406e91eb2e4301a4b90572787a61e3ab92c70f0e915c8e008801f0181465e8cb8292aae302bcab857218c5e10ea9f9c60527e53f367f38fcd08c63f5a363d0e7219a11b479e46c38d8e1b0c3df571f86da4ba2a10c3972841584694486232c2201a48f5571d8d7a1aec3df571b84720ef405581eeae330914b8bc3b907dd5c560a8815f25815c4e12283ab07dd4bde06b92f6ae230eec7d8570f9116223c46488eb1946578470d91d711f55c363f1837125c15c2e1228c1d01f55c260b587050f9e0fc44458825119224748e28b7f0a121caab83c7e324755c163e88247097e170ab81c35b24595c061e893c4adff093410156fd8cfe1f6435240798a7a019c21e407780f2000403b56fb8ce24d3ab13c4372c4e5be631587beadef4e0c32356f58c4a0a720abc28105ea1a2cb13414d82ae05341f292c10466071c9bd56f384d60bdab78d28305ed5bbe12296b090b309141f746998ce61a6442c82e6addb0aacb6756cd8cf232acb6682e6a8e716bc1ee867928e60b9ab75c9d513ea28a49988a70add3307407c56e782ea06d2b72c03704ee47ce8f98142adc742dc86a850d1f695b8614e86250c8d5b7e2f08646adbb19cc4785343a68603f2b6dc9d313aa009ab6cc5e12c215b16b6290bb21d214447dc56d78a1a42e2b6ac75304195b4e85d90dd0a0e3ee2b68c047083150e632b84509fa30f341b78fd0a6531ecc3d386a0a64f0924994438d8f661e9c352420d87560aac3e98673041a0b9410882172871083642d924710f2221c1c6820d264d5b3e6908cab2d9b22d443056cb8c7a190491f534f8fa64d3c1f5414b8c0e141c0909440828b052c0028144a937098c0278271a93609c2b4cd395044247aa878c121023e43c2b20c61f1ba9079e0f181e71f592ef65de9640ad1f14449b755a799f232d41dd8ba09f2f18147cb532184924c82107c57d041d40e6303903894a31f3452855a18ebe5a3aa3ac7cb28e955163ee95a0aa471c54ad3550386b25512246c679091951c632a94709d3f1c5474f430b8ec60c2aa56c75d267946c638d9522a21f194ca5640b7805602da243c5af090d0dee3e1837a9ed3017ca814f61ad32) (ReplayFast.packedGroup 6 0x43f64d594a713753d1e2c18a9e9d2b10342078e9497772eec2c7859b15312eee4df858113792d6e0b08524951b0c0c1934a838d16102c20680e90951292e112821f040928be205840d0cfe12a23c8ca2f0f2240d2517c2c305a241f24cac409081610342078a5314b616142209169228e141428384d722de3f5452c85490a8e529c51083212211224e0e5940a90db16742c28a9e846b102420689b9046a49d2377c7b3095116fe204840d24e908d611a81cb150a07245178409081a16fc54486ef149627642bf83ab206644e2377d3a9046a089c2df8a8903962a14205840d0dde128c5dd8a728ddf2a2c11a82270dde25a42df8a89039228bc0e58a850816103426787fd2f751bbe2df8a89046a072c54293c5151627643338b5a8b7f08d40e48a2f21fa341c54589d90dde199c1d590ae846b16fc54482350ddf49945254235a8162a1411a8a8f0b163d1a11ad3a1132a16fc5448251040a04ec11a878f0482102c20797be846b16fc54482350042004c3e98a8b1a0e03020edc1db0ebe0c6c3c545bfa74226542df8893145e55240ed8a131506292c377878f0faa1b3c3768a8d10da5f12541c7dd049e5f0a449c5bf1126497c5254893a8162a142bf87d528162a143ab81c307b24e844ca85bf04864b142d58a8325b6238c46787fb2696224c3d5878ca58b102c207816902d65ef2541c75703860f6412185ab0816103c3d887b325b6238c467934b11261fec0b3816b0a7e2a0a449c40b081a0324254844114e516fea058a85151e16042df8a8d2e1a3d1c52545bfa58a28bca058a85151e16049d08995048616fc4778891287e292c1d7835b112550fe4728913287d3fde0748ff6a87f4b14517940b150a2a3c4ec83b3287e559454552c5a8162a1454785812742265412197c114965c3454685bf11ce21bcbe291a125895f1617c83032a06284abe1d1f525c15f06a058a85151e16047a353a18496056410250fd8042004c0604f47951e27641dc866b22711bbe11a85e906a60d6c1aa8a8d14261c44181834b073e0a1c76642358412081c0ac8235049e09341288995149625a454490fd145e3d1c3778a8f0772276287dc3032e7d1bbe54489952a92076c3af8a1306360d543c587d90dde2a2a7a3d40b150a102420693a1151e55240ed8a1306260d5487c90fb08ce3d1a9d0c409081a4e8287ec20704a22a24a058a8508121034be090fd151e4e862c08f552236119c89250fdaf82081c1288a89049e292c3ea824d12d208240ac89952346502c542840b081a43f44ec9713111e23ac9d08a8d0fae1e2c3d984a92bc229ca9d0c88f11d61f54205840d081e53249d095e109562a0cbae8a72a1fb103420786ed06422a341ad94cb21fa158c87d57c1840e093c52583ab13b15efe36786ed151a0d6caec8d932f7b284ca538a82af773fdc4fc463b8baa178431d93f8af7307140a88204ada34dccb688202af6f093c1e68204af6b12e43319674aa1f543c19657b3984a55445b5550584965112787cf0f2a09566e125959aa51f501c94782f4af631efc2b597af8d8613e2bd6c30306a15eae26286a2af5314c429257a78c561c6ca434449837216641d880b5089147861d791e0975715fc2cc859117554bbe2cd823d25dd5e963eb87490dd6155ab64c659057951b6315870f290d40e633f96c8a04b05a41ac946c81d7584c07550238136027432e4ee99dd240e481285f520455e8e36e86e90be15e8612d8112af3f501c354579d8f4e0e92bcdc6c106494a061e69280af33037c06c845486031acc1805797a67603126a2c6071a895e5606e82f48013002420c556781be19fc26291dc91971f64964448b8e0a05ac25b867101a2122c465852c9077152414042d585aa40341678f4081131c6cab3402b80a2185c203802b0bea099c044864d0ba620ec45087f909b2512a45ec8bd28955e4eab88abeaf23123cb9054a58bc217643234d69a94a123c433800b001a35a421d4db99b722122bc7c28705e94d0e12283b701564d0a984c35526115e360dc83b503dd5cb615c80e32e594eee1aa93baa76316d49d85435a86a20a2bc5c6c5061d5e2605a9496af0f199c86848b388821d5c0e193630ad2234c10888b309150e260dc8388a8b71ac4090945a87230e4418757858cce5a0a5abc24d040903f66408b5681ef03dc10880fc8f3f1f2c445888d123a24243cf578387b605a441a4b4b895a2d2abc0c22507455dfe3e481bb0b1e525a9e9c57f088215a62e093d30ad1474e23291d290b7215c42d577d8f360e2abbdc7e707ed490625d9240aef31f9c91d577587825c161b683f4ac1b0ae404d960c95e719cc3e89705097e2bca9b5c23926d51b2e36594a6aee7480c2ad53dd84824f72b66c1252d995c261209708aed3191435157678c7e190c2f85533aa6608cabb1c1610ab55a7e2f285dd0c8d2bfe57f969e9a33518c611866b1a315d862ea843c920f0ea448357578bbe175c32356f384da5bcaba4c3e50fca1a043df573f8e220d32b9dc30506915c3e9de8200a7f34aa435053f5891e530257fc3e715fd2ace120824515654e86445891d119220941ad82490dde1f34651816b0e5e3e64a3685f700a25c3a0f3c1e71dea07947984e5984ce02243f64ddb8bae47fa687c6051cb25a92673c0431bb5334e09085090d62138a585c5fb1d1e4e8431c4a878fce))))) (q (q (q (ReplayFast.packedGroup 6 0x15720c4c6cf0312268c55582430f9a09fc4498a9f06ce15fc96d436791ce24741bd835306b64a04523427f83122aac4d186cf138a1f3412185a90816103c13f92c5148e280c1ee842312460dec1ac8a23294e2a5c0b5848711c61ca4af980c9019e035c4be8a81234e0d9a394c3dd153e5f24a058367036e25f406787fa890f1f34121859925b5108e3e682430816103420788eb133253bc54f84ab281615cc9f781b7044a1ec45408d370a7e05ac54b437b8f9a102c207837a84ff1f34121840b081e0d6c13f837b8e563e6438397c684ff248c49288eb112226641f6930d075a28fa0c4c6cf090e0624962824904fe108c4bf83fb06b60dea211c40d081e0eecaa8859b1b160d6c3a587510ae6266a13fc40d081e270c1dd859b1b161d2c3a885731539062621184870efe1f1c36785b9081a103c13f85731e8e06245239631257e239c47288ef123a244c448872913862a741dd94968e531ca44bf83fb06b61caa394c3bb2a3a525c1ad899a8313103c20685730f8e1b3c2d4898b07521ca43d487e7031226844cd897f130a26743a88999076a0f7433988e311e21c1438389a9131106263f383a9081e10342b987c70b52090c96d88e311ca244c4c183b503ba062454e8aa90ea2198c3bd418984864b6c473891d0f5206247cc872b0e0e283c4d4c40b081e529c1af96011461269e205840f13de529c4fd41898f520d4c1ac8189134e27c4b0089ee934f1ea41ee91f90192035c8d38a2d2c0228424c1c9c3135226f44e083fb07ba1d44b6e47298efe269c3bf86cf13160ea401085e9076a0db41fc82bd139e08741d2427f8b7209fca058f4713061b3c3a58d8b07521e9c3e385a90bda176c2f485e304864b6c47388e3123a1ca41dd8a4713d21f1c367824325b6239c48e89e72ad61caa4f3c7050e0e276a394c7b30e96270c4d483dd07f61cac478872906b619cc3188a47150e27021fdc40b081e1c1438390fc84ff1ecc3a587b10f8e16a4205840d081e06dc11282270a7e12a41fd859b12fe270c4d489bb136e090c1ee816b0e0a09fa1fdc40b0f62103c112853f043a1e9c3a586cf1b160fec52392bf0776239c4bf89c3137624741ad8f9887f70ea41fd477f8d9e1dfc3e385b90b52102c206840f0b362eec4bf89c326be502c2b98243135e06dc11282270f621d2c3d983d9095214fc4db89bb02d61c1413f89a9258a56241ad949e84ff19e413f477f804217a43bf92c5148e0af43c8898b881210342078d8b0e961d4c3a8857314662a744de899b0782558c81d911a8eff1034207824907724afc62e88e511de1d2c3a88913112215cc4f3899a890f108c367859702761f1c205840d090e1dfc95f85bb25b6291c255824704860f344a593c52c6e2d2a3bfc8930f8e239447789131122262c12189e7148e0f34bdb81c92fce1994bf2877f07664ea451d49e787725624a4b8a9c9317224c4cd87510efe0ecc1dc898b148e15a60e497b6890f224c09d87c70bda176c01085e90bc6004c20589eb13be090c3a892db18ba23941d4891304121dec33180c113ce4abc12689d7040a110425681b70ad1108e3678423112605846bf848711261f1c36780210bd23bcc2c08a9d1336090c6c9835b258a291c4fe83cd2f6e072451982ab057a3e9a6c9c40b081e364caec8fa99522529c50b4ef39f920f3494f8a469aff224c3e386cf004217a46bf83b307724b1452382bd2f6e0724519898b0ea216041218fa925b60b2cb2d88e49aff224c36784878f8e17b42ed85e90812178c20689eb13be090c3a8858125b63f2c7ea88e5122611943bd44238d9e16e427e840f0a42121c1d48319063e35fc7a38fe31f8204946c587511de6108a6c5c7a118ba090c4bf4d7f8f8e102c206840f281615cc11287b10e9614fc1a687a1137626ac4bf89c302d61c141ac82431b15121e3e385b908161034207976b1f8a3f0c6bf8fc71f92166c5dd897f281615cc12181b7044a089c3d8874b0f6614fc25489bb090e26dabb5c6cf0b725dac7a38fb8aed71f1c205840d081e4d7ca058573043a08943d887a70a7e5dac1da83af12fe270c4dd8a4702d6090c38283f906a6362abb5c7c7147a262c4d78a310e0a05ac12183bb1b165dac52357f18816103425584b32c6e294abf7c7d50f922a9abf6c40b081a5fae26484d32fd3037c25457e78ef65f963a9875114655f8e1eb83dd258a27fabf0c2bd1ee15f7e3e9869aafbb15ec54c57db94f62a0c4ff57d9815a409abebc67314fd24e62208938ad9b28c49af8a90a92f1d443e4877e9c9702aca4b422b84561efa435c6030d665b3443589171c955f56900850527e15f4e388834aafa307241cf44e58b5a16ac272539b84c600d4045939a867b0cf45234b838f8e2e0abe7cc7f26455f3696289f4af971f8c1fb578186060d2c1a487b12f015f26206840f0f4e1f742b98a9eacc71874b3157c79446529c54b543f8b361604a1f57c587b60f744f755af8ce656babe1c57f11615d6ebad84a8af831be43c757bf8816103433f84c109413d1e5dd8f4713894b16962820b148d5ef6206840f14524d7c52d57bbaa8a291a549ca1b294e2a4a4b6c959294e25b2ab2c21d07f150fe4a7889312dd4b16523943f25892a96ab28aa50fa22aa2ab2c7cb0f9a2a8aa1fc36d25014d2e12783d125194b160108013017e16fa7a3cf47154d) (ReplayFast.packedGroup 6 0x204c236847f05ca1d5407d914100564512180caa50166102424184cf06024b142b28671095e11145428a9913fa25bc2c882471942409cb3a80a7123d0c0655280b3090e11145428a99153625bc2c884ad0b76092465088e92cea204c1804383954a02cc1fd83fd07061b649628487088a2a1454c904d13791b6655285650ce2111454c89bd0892277a2b2caa31536280425697c287070fec1fe8565070616d6338867914010e0e2d78aa507b229b40598445150a2a6454d89fd0b2212b4a9d88e311d6491c2be88f524be291c94f83831a4115f6205840f0e0a1c1c7d44565a58a0fec1fe8aa5090e296c222c4450afe12b4459444587b229b405984452b722a22243c79d0ce22a8c54d8249095a070c9e943fd954a0f6453680b314e629ec53f8a770b52083c25c857d0eae12142dd870711d623d433989f7258a0d5c7f643fb8166102c207837b0f6e595a1b3cf5d1efe14147c4430188da2ed2141d1d70c71046e206840f245503d663f86a0816729b4059854506ce2962059c98314c60d9c059840b081a103c4c494a707f60a0c255899101ea046c076956707f9046e25594ef11ce247443788ef04861f64205840f294e1f342d4876d09fa283c0b483592a7e2664132804f005a132ca81953106b2102c20794a70b6a0ffc5418a2f0cfe2684be280c904621efc37f97830e56046c35985f70db2244443287ed037e0c0207ac0b306ce260c531840b081e2624a5383fb0506264424384ab0f9a2cbc2b28959099628bc06480f5015e272a2b2ce9509562cbc50b840d2ace28442bf84411dbd121e25594ef11c6233c4578e950036004c206806d010a2cbcab38a17142215fc9d79363134e2814962897f2992272c1db89aa8507260c2058989081a103cbae80b307f6592c34794a714c61f341b38e95090e252c47388e31322296c5078a53123a22bc1ac87072a7e54c459793af0e5617dc141448781da0ff64c883fd29dd0fee205840f1312529c4c18a6306ce02cc74a840d13165d741fd848701da1f3474a83fd29de16ec2bf899a87fb238c45788e7123a1f344c88a0f14a605a41ac9531165e266401683fd2ab612321fdc7cd0b5246744a5896311c6091c4c88a6b14b60fec5078a53115e05a4383867101a21fec2b288f09343102c206840f0f621eccbad494ba9de55cc4a5499d8e561c1c5074999848653424c5c9830166134c63f97ec931315744c1c3670a8229624bfc3cb12fd25ce33f86a092db12ec4b14487afe229aa1b3c3670166102420786f902ba14921bdc40b081a5fa21b3c99101660d9c74a8a5a86cf0d9c4c180b3090e2094445837b1312262c3e7824107e10dee4b6837b0f9e0d6c1f8437b82d616b49628a47079e49941bd448786ce02cc37c816b130616b4204840f133225b424392c5148e0f3c1bd92670a4a0d4c9df437b879e25b42f685db004217a42f189bf2fc625cc4ff81bb06f620e442f836d251a5dec15e89e3043a2a8cad09263055628da243c6f90812103c1ad8486933302cc37c816b0812103c4c4898b090f121c8e2498b81664974523498986a60d6cb568a46930b0f641ee89f08fef17dc3fb88fa930702cc204840f0df22d6a4bfc7d90042004c3af81c90f1614841048b57018125b611b823f129d257682e8ffb058e42724a9d05d1ff60b14797477f848657da12ac0dd2f1d02ce059854f14c629c43bf825492471f1cb8c922f2bc12316012801b0042004cb6d477f804a006c01080132db60ee494f85810b3618d652d88931369095653880b306e6298c523825507ea291c1bc92c5079a0f0431a89b514d64c7c4ea463594d6258c319d7f12dd50fde3f392e0816702cc1fb8a62888b102c20787050e0e2a4a1fbc18914e20fdc2a089b525fe13f41ff8409081a103c449816114d629b44a38a5914b6162c3318fcd231245548c3916d0c6618d4a1384db088a4b923bdc3c7280914a62d685ab15210fee1eb83dd2f990fdebdf8a5309fa102420689b51126296c220858b228e3514815437b81a2033cbed427f8fca131c352418983b21024ad940b388121034207818914e209fc4c880b326be149409d83fb153a593496283f7148d02ce4c88a7104fe166c3e3823d25b62394489882b11c621dc0ec818909fa0dec52383bb2aa257d451e87532f1a2efc95b8d8b244e02cca30437b8b361f1c11e92db11ca20ac1f392c50a5204ec39489f106da1dec1bd977b12ba5f6451d477b875207c405a89ce8a531024207852487ef166c3e3823d25b6239441588e7104a102c207872914660fdc0ca852902d23ea21fbc3c1004217a41a983f507ee0af410e979c8e530ed495a448782761492242c40b081e2844a538a748847102c207896c87f71f1c2cd81bb047a4b6c472882b2e224b147d883bd148e0ea41fd823d25b623bc2d489c707ba033c8fc978302d6276a1fdc95306f709643e392db11ce2094205840f24aa1ea41fa835306be0654294816702d214fc50a427f932209fc53643678b72545213fc24314e21f1c0c485b90b521024205840d081e09fc4118825118a239ca7792db095614940b083fb17764d7ca05857327de26bc11287b1136e4c7429f8485194626ea13fc1890816103c1b394a704fd0d9e1b3835306b2288494089aa86cf090c204840f0a4a04ec0b0819502d226aa180c7072a060c04395427f8b72)) (q (ReplayFast.packedGroup 6 0x5f4c143840b081e529c2438225090a26d2243c40f081a4d7c294848714e2163c12083d702ce06ec41b88d11271121e1bf97bc890b00842f488b286f700ac1a9837b090a103c206935f0816529c294802b0e220c042da824106fe0d4c87d960302ce135c2438a9710da26ec1e387fc89af00ac18197d304f61c44b0184d72fde176caf088e3248e4bdc5018923138d176e01587112c065fbc18197d304f617b42ed85e90bc627fc55392f7248e221cb8c89e289af27d401587110a9a0c0cbe9827b21f608940b39603081e10349af80210bd24bdc42e92471192221c26b885907521d5226bc7950f9214b454f84d7151d205e13d82e6890b0c042da8353090a00ac010840b081a43ec1818225045a5f4c46988170951234e015830321f608940b387112c06103c206935f0816529c2948241004217a453b8a8110da26dc459c3c70ea921b61eb81bb29311ff6015830321f6089401085e90eab0af41cf4301860216d42c3c355141d0c060c285b506aa09041808353090b00ac1bdc303050e5f4a180c35300561d54388837b2c060c021bdc0c9005600842f4840b081a033c06889f721f60c0c2c3430180561d54388840b081e529c06483530ffa0c043ef8a2f06f612142dc86451db21d22242c02b090a27fc377c4c72ed112160648a2f01ae294a1bdc95501ae259a180c75501920d4c01580210bd2102c20686ef06f625544bb830121f60c0c2428587844a12a4211c7b3268d0dee3aa837b084627d4242c7c90056085c207840d26be035c53d8a77090a43ec181854d044a5f4c539827b0b0e135c97988d311ae217c44882e307de0aa41d4839e86f700ac388840f081a4d7c205963706f612ac261866f0f662a6455189072c011ff60158021140625f406b90fb06062a04112886d2fa51bbe3aa83530056008437787fd140243ec18180d7044a5f4c53f886d86f6205e3d9952b074d1bbe01587110192102c2068955287e4a7c06b83a912ce1bbcb0047fd842e103c206935f0ffa27f42c092bf11c6233c99a8581257e23a448484410972198c4fb96830cde0dea3fec6730fe3165cbda4755881610344f780cf01ae256450896372ace0dec25584c3143a19bc63f97ef14364c1c3318a228e9f1c441a7474d8f8e4b6a2e9d707005516d61a98a4707825f2c01543cb8ebe1f6c1e595ad04a207243c5831b0409121e206840f2d99076e3a7874d0ba506261e08c8482371c1c1ab872a8167120c206840b023658da015c02b081e10349af8189016617b42ed81db0dfa21b43aa41db831216d41e4840f081a4d7c2c2859f090e26f43ed82510392076c10247558812103c87490dd0a0a42ea36cc75f2b8916d6204840d0afb439c8e990cc8acf102c2078a31294e28122b2c7b10f15121e2c88585153100ae0158a2887fb31fc3524235837616341db9788831302cc52b402b81660ff4015856507fa00ac0598189090e26e44498a850b1608d42049154846b26e44498a850b1600842048013081a08d41e68a4722da49d4999845b018229cc261917e890f00ac0598189137229b41fe87c31512165c2b28487148e0f3411a45658cd62762243d1e125da4afa222d15b2546452c2368f6280570ff42ce8a6d0da617b42ed80b300561bf4204840d22de455c232918c884716d4beb89f687fb00ac53843fba066449c88e8463227100ae74a802a83db1fc403a411b8986294a015c189023612ac52d802b14da02cc0f68585046a26e41d483d113b20fec5238a730f9e11041fe8d0712d203449be43fd93b21034bc38a8a83db0ff40f68a4724be26d21fec0b313720f4c11a43fb8042004c26180c10b7d07b653687cf07ce046c52d81c30eae00ac205840f136a07b446b892507f646442b3816714b2529c2a4898f07fa222c412899d0a1247144c843fd94da1f3c1fe41ed94da1f3c1f380b30816103c448881703da156ca53898f07fb0fc4120899087f700ac53687cf07ce296c3ed840b081e235c492919114b2529c2a4853f131e1bfc3d8872b0d9e34ea107c2412d0d07b61f384ab081210342078549132a296454184c309ae27d44b1916922a2119ca0a411b94b600ac3ed80b30042004c205840d278e1724b3e822104ae02fc251811b137226dc4a78585088212c48b1411b84ba02cc2c6811b12d229cc05684b11eed046e52383ad0b1a29b42f685db0bd2178c0f6820f132e046c4c9420f8f9e0d6cb5b41ed948e0eb411d8a6d0f9e070c205840f294e152451083ed111e20c444281ed26c605044c9402b94da02cc015820f150a2a644ef87cd089216444de83fb12de12ec12383d90b8627f447792c511225c4a1fdc40b255e5c0453b8a47095a0eac98c420f94c6083cbdd43d98976091cab980af11d2204c9c9420f816615fc95f88e3119e4d8c1ec8a83041e27e499089d8841f29b41078ea3253e0d5c1d589da87b329b40598a73041e12141ab94cb0756275a1c1c4d72ac10c06338867312ce2a0c4aa402b870629b4059840b081a103c18083fd00562a2c5518a9b041e2a54269975c80570c041fe8a83154a00ac53187570b562a0c55283d914da102c206857f097216ec47583fb11ea19bc26984a087f71c1438389a70ffa108a015c3d914da02cc204840b081a103c5428a9913fa15f44b785910b5212e42dd80cf15e619cc123902711c623a4b3a924711e2) (q (ReplayFast.packedGroup 6 0x9b44af824912a20eac8329005058e5ac2165c9f30596290c918826d04d60bbc110945285970ce4123932b073e0b2a3cac36106910e7e137826d070f420c1c09064859727cc19c82cb04de09ac1369231246a0bbc3d995f914710e163ab826b04da48d453e42cb848e4cac3ab83a9073e28ac4e6826d070a4f2c16582d11fe90e1613682c9059e3fd219cc74f13e61d5c53c8785154219c42d7826f04d609b4398923105de25c425987b70f561ecc06482270442508c1d38a19146a0ce4a2b8a4c86730f6c137826b04da1f4c122908320ca41241c28387066e0ce496e478584d609b491a44b781a25c2a259c74f13e61d5c25b84b312e112de3a789f30eae12fc25b8a78896712cc4b247838b364c621cfc26f04da0e7c1d082270f665bca3abc0e90d165bca3aac26b0e8e0a723a7c26d04d627cc177923104421eac91a94070e62507a39dc26d2e463dc2399c59926311bcebbe833a8ddf057419440b383aa02ca342c26f04da0f2495546358f9e5c2a319c251040517b63c287930f0517a6155867326061a5a2f1c7b10f520f04ab283a28bb75e7ca5d45d38e0e05a4412886f123a0654a81872b02762dda2dfc68b2c3116d629882808b0f0e8c1cf85678cb23b32294c6710049121e06f9468890b1cbc7a28ca288471ccc39d87be881f02649ab41a59b42041c0d2805b00b2482a206ccf90b462e82205d7a726911026286850722250ffe496803723e50e0e7bd833da292433422d90ba860345ec35c90f483cf079c95d41bd847a08ec11c8acc816709bc1368769074d00ae79b90b508fe4342012c7d31265004e05980250812004c847840f212e00ac38f873d213e3aa40de8ffa837f1ac49f892008317180c20940b386ea00aa012c01300561c7c204840b2136423c8488d491ff500863ea932680371c341c14013831602cc1a980250036008400989912db600ac5c58a470aa6298c124855114ae102420792bd136a06fc53597f126560ee453881590dda496a0dfc08304a600ac00d85e30fbe1914152815923be4b24149418b816626440c5802b0aa6298c2a88a57118a258c123896d26560ea40108013257a0eac4da8a2902b2092c0e480c10401062e19e802a8167062c1ff80b314d61bbc01540b3831600ac5c58a4706aa0ffc05987e10b620c041a9802500360084009868f1452283c0df95c913ea5cac3a5820d2db50ffe0c58301005610341ff842304865fc45c58a4706aa281424389ca87ff10341a9818b00560ffc388830114c65fc424281c32b525baa242c18b081a0d4c18085d3148e090453186312fe254f447489090fa600842f482bf27d62314995869b075619cc4f8440d881a0d4c01581850816103ca5385570de61c4453587df0c8a1d22206c30106a600ac2428a4706aa2874206864509af1f7c3a487b70d9112160c583530ba5108e0c5802b14360d545c58a46881b0614015840b081e1b3cb4986f30aae149ca5385671436288c50983af2b8d0ffe0c2818b06a600acb838a4706aa0c0401085e9057e0ffc21184850532231453594bb13ea00acb838a47081a103c26b8a37143608343a7874b0eae0894bee44d7848228a4bf8848787564caa242c0210026006c0128487090a5b6c26b8a6a890b00ac2a180210bd20afcb838a47090a5e943db932289af00842f482bf00565c1c5238a0f27d618cc51b89ff2daa2a9a243c40b081e155ca538a0e890b00ac2a18e952f4a1c4450289cb13de286c9908a168847062c204840d084610a6083927488475da401543ff83160ffc08385be87ff096c015837b8fc217221aed7250aad0b06339881683871f5cb37419385563c920c5c30106a600ac010818b258a0d540c98a0e837f00ac0108193850e1d3c11686848317006c0098185010a0c04205840f130a108ca53818b1452258c4fa8a59037e08fc06785ad02d61fec41a8823101a235c0c981c314c625b407d41c3827600ac204840f0a9a295c75081410dda26d453888930b4e296a0dec6b12fa9064646a9369127d062e4fa81bd04f6062c0c8840b081e108ca538301130a28a44b18a59019e16b40df821b10c2009400d802100260dec17041bf838606e431a41bd8316064401584230816103ca53832f00420c042f482c1130a006c0098185010a0d4c012896300de01c451489f514b216b415286310c8a1cf40de8a6b15e6298c2a68a5706f61024205840f20ee41cc2829078837b033c4a3802b0e3e0ffc31886450e7a29ac3398af314c6153424296630c3a214442788a510ea10a41ae84b72fbe243410d81bd037e1fe2242ca57004a1024009840f05ce3e7443081650436224c0e18a5a8847258c4fa83010b0e291c507802b0036178c14980250bda0c3c01085e90582004c514970d136a02f44ea82ab01563c9c1988f1e86f70aacb6d43018b6a0d54507837b00561c4418085b507ae103c206935f06a6102c87d83032c06059c112822d2fa60a1c24384d72fde108c25484850a51108e01590fb044a0c0c01085e9084514a653b8a7b2be626da26bc02b06a60c0cbe982870a5200ac18197d304f643ec11687112c06102c206897d12aa259c3e48a2f094625dc25584d68a5300ac1a987110fc20c0cbe9828704f643ec10f960301662a044fb85c90f9202cc25584c714fe135e3318698890f0c0c1a9802b0e22580c87d85b50602) (ReplayFast.packedGroup 6 0x1fb4420826b07160fa413b85cd05fe41c4198904287d302cc00c897b12a20b2c342895b055623121c5c26b04da0b4c7f789a30662393c14243379e0e3c9c0f48037023e1fb479483339082464a17ec2cb0326034c06a821901660ce400c897b079e25441e9894d0d0a256c0dc82ab12be08ec00f8011017a25141d4826104da0d4c18f836107d2255c44486f310ae0bec17e83331e0e07bc0f48f2b05b200dc3fa920e866702cc00c897b067225441e980b51299064e0598339003225ec1e7895107a62534342895b03720b2c155895f04760ea41ee89a503260d4c1b9836107d225244ab888702d2491c10d87a305c9064e0598339003225ec1e9894d0d0a256c0dc83cf12a2269416582ab12be08ec1ee826f04d609b40c98957066640fc6e4906f066a086a199c2cb07ba09ac136838b04360cdc1999040871709ac1368dbb0662372a0c9c0b3067200644bd83d3129a1a144ad81b9079e25444d2895f04760b2c1ee826f04d602241a4896b02ce16b410d40b386721cec1e989b300320ce439d83cf0d0a0f4c00f8011017a02cc4d582cb019e0ea42f785dd0bd617940c989cd03721e54430887f111e21641f487930f2e1f3c1c582e713d20cc42e089c88f2b1a144e681b906720f3c1e989ab003e004405e8a4d0f2a29c44f2479586720ea42f785dd0bd617943ca89e30faa49023cac7d9098202b440a88310596033c19c83a907ba07a4079896d043617240c382571301064e39d8685144e02ac19c873b07a6007c00880bd059609b40c940b393560b2c06783dd04de09ac13680b3102e26c451280ab055626946a88f271e3e086c19b81670f2a281a4d5c245047226c239dc0190e7627b24d2c2cb05560ce41d4886110fe2586172879d26ed02ce19c89ab13a100664b080190eda5c8c4d28a79016629b425e8a6281670ce42ee801f0bd600444338f4d08ae02cc9f383d4934b29344d287e723d9269619c82cb14da4e6425e83cd134900662558a4d14b626b42609723003229e619c83a90bde17742f585e504da3dc44f18a5713a1006600c826b00220de41b68085053926b65368339135a26941e68a63859619cc19c83a90e76298c4e849a5867229c41e089a4935b4e6416549a58596269499889ac94e31cec4e88a71134929de055942e94eb120485f4a73848a594252bc4bb14ad29c63e9833907520b2c25e80ad26b129b639d89e494d7091c07c4a638cc65bba52dc73b12a12966415971a94af165c98c4a53815a3ce2526c5eb003e1154b9185dd0022291e43392749487019c93b4a3f815a48e251ec1d50ed2317c27b83a2947702ac96c49c7938e080a51cca01040528de051865b057928d61d596709467115c32b878c8403092c94d8200916316144584a3181ce009a517c3d303964e82516c3b7263128ae123966894531f2433583b926fd00060008007028d288e09084e29443010c50d4a1f96f22bbc5c98a09172d287663a96511a09286e04a960494331d442c088f111c61d3250bc7b70f561d2250ac5f11282191a138c26304e1189e31396f88027004cbd1463b802618ea509c0132ecd126e009849a8427004c1094a1180265dda3b0c0130ec11c4e0098712941f004c9fc41cf8026073a502c0132e1d280e00993c09403004c9de49ff80265b2a4fec0132e290536009814c93f7004c8f349f9802658224fbc013169d27d60098b4c93e7004ca8849f180264f0a4f7c0132c4927ae009962e93cf004caf249df8026590a4edc0132b9d2766009902893af004c7e749d58026316a19fc013067d273e009937a856f004c15b49cb802649ea4e3c01327c9271600992a89387004c91149c18026453a4dfc013249526f6009923e9377004c8dd49b9802646da4dbc013237126d600991bc935f004c8d940278026009a2f8c0130be11bce445888710de21dc37949ab879e27b24d4c26f04d60d8c95349a784824c124d1c26d1fe526863d986a6845708a41154955847a25524cfc23d1705267612283f0933719ccbef499987765dfa4cbc6092c8124e6a6b8938932b1a04bc7439182660e424c9c5fb2855264628e8c2684930924559498f8b625d224c5c1792e7526261e496ba930f025ca10498580a636324c1c0531be525fe0298e3092fb014c732497780a6398a4bac0531c2125c60298e2092df014c6d4496d80a635924b4c0531ccd259e0298e6092cb014c721496380260b6c16592c092b3319463e49558f8e4f8a3d2c7c70f49253eae6975492970f9c5754947878e530a49cc655241124ce1ad94fc92471f24acb491f86b65432483c59f254123be11b926c8c5318a496548d786aa4b8a469c7cf2a992346b4d90048ffb058410143398ffa0ce2462c26d1fe122ce06f91dc914b13049e3444188825b3a449cf2505863c2243ac4bd015e199c959486da9de213e1ac85d311cd1e164c38785143d20de2c688b0906b095c2e448238fb648da40bca25037226c23fec26d20bd1e161aa8357133d1d3e017949a8b8309bc135836b2fa5133e25d942d0b81000e35c800328dd12ce12c9704873f087c1fc4385849e4ee219cc5ef0bba17ac2f295ea859727cc135826d29760b2c4f987570e9e1e1426742cb93e60ce4165873109660e1425a878512e90b2e19c89f3059609bc135826d0e6248c491a82ef0cde1eac3d98975044e08841d3945712b6)))) (q (q (ReplayFast.packedGroup 6 0x399632b87089cc71d142ae4e61856a17c25c0cb81027139765018fe51ca7179c38e42cb85b60b2c1f282b5072a17c411993b10305393e38e87089c8700740c14e3f8466156c4b581830ff2149271ec53b0ab91d1616d82cb07ca0afc4da87449c630e5c3844745872a08ca39cc7390e8a1c22717d2030ab938864ff878c9c230d6459a4dfd8d3e04040848709018a1c744da88169be719644af4ded844608c408a4dcbad26157c5c081550a4937268d8855c9b7708944f9895a98572e541d88c8c963b30ac1aa8b1c969f1efc5a780849b531ebc3de86a09b275ea42ae43a5867227cc1d24d8d806217e447e4d8b97025a126bfca030ab935be05a80af156935960558b8e9ac705444ea4d5da96a52ba69bcd370f62070a6a8c0970b0e0ae26a7c09908aa03142ef924d1a75352638d818112920cfa69dc27b16fa08cc4dd891e9a6f1bb43eb87889a47171c3df4d05844e08841024cc18f621e9c3a44c5b997a316c5c74cbd87720edc5d34baf818252e40624b9197220ee41db8bae9437042450d4b9199820ef45c847bb812e1eec9ab4ca197460edc65b4a1b808626b450d8a149903141c6a247bb812e1eec0fc8065056d31f60c1823291ff17ec70d974111fd31d602280c098cb0a4c48f81c9289d31760168eda98b70ef465d4c278a7210e25f2c5d505252efe1b094949777013c30c8e3e976b52dc5c1c1a1035e08ca186cecd012e177c18682b8962f30d458b835b18952dde536891e96b71e8c1494b4f83422d364a480c0861b0ce40138293039a0c342c34b4b8016010cb738292964728041194af38256009a575c7730ef242c2563cac71e3617d478c4ac78bf618047c54ab3937a1e1a555c3792ef64e54a5b8918943b287465e4aa9958e2b641ab8aca954f2af455d835715852a96801900908d63c22551d0e721a211ac7a04aa1ab864362527c1cf0aed281e8028f39059e429a4c6cc7f0f2d044e111823102251e163c28a4f131a0d645034a9f8f521edc3524a9d802e04e40b8964e953704bc0c14a1f86a6252c50f40fd99022c8c07e4a99a0c6431a54bd00920ce0b1c8734a958a8614fc3d487b10f6e1ee4352894c9527444c0f18f4e95231814a154a8fa8ee4272545ccb506ae31b24efc26f13be26bc097823295135f8457f47fd8ffa0f522b7c56f04552a16b338aca95071d842bc4a819e1640540f18f9283a307440e6802694ff21fca274a7d8d464b4ca3f811094f7116c85f4a79898a47b2538c22126c929b61f181750465298e339967894b753bc9179702829b0f940bb824b029a47440da8081140129360a7815b12c5290e1b1965283270c0c1e08192944f0acc0e8938f05e528962d086f2942b019403082328d07089c92691a90d06129a4f6c51527bd27ae2888d4493d3180c96648ed8a2223b4935818a912f062c44b87f324fe173c7d149e583ea08ca4f1c7cd2a6247bc81249cd813e08ca3d0c753076a1e824e3c9c129ca30124e0c667203d26ce1b089ea9363115422986570aed26b608482b68d7b1bf44d586bb0d7a1a7434f870893575b7c37e43e987d2290a313c3e90c4d26961f489c693470fa450a41a587d20692211c3e9084503ae1f480ea92f70fa4bd8497987d25eba4b6c3e92a0925ae1f4953292bf0fa48ec41b187d206c24adc3e92c19255e1f4978a83370fa40cd495187d22f924a6c3e92ded05361f4814c92930fa4b0946c387d21b0a4a2c3e92e3925061f49626923f0fa48cb48c587d25caa43fc3e9248921a61f4938290a30fa469146c587d21b1240bc3e928890ade1f482b68ff30fa4a3247f587d24eaa3dfc3e925bd1eee1f4920a8f5b0fa44a047a387d24a5239bc3e90e6d1e5e1f489c08f2b0fa4914473b87d2478a386c3e923a91c261f487be84670fa411946f38f865652378c23b075a4f3c95b46e187d21b0ca6345eb87d2290c21d45e3871e0c0c76e45b7946e4cba26dc4db0e1214b2244c36b06d215721f4c3e91bf90e060178d0e80070e040014459891211622d9c03527e514ae302852a85f70bec5d345b1806e353a27cc8e9102629aa1f4c4f90b6616dc1f4845089f313e42d885b7099217aa27cc4f90b6e16cc2f184511bd913e62db85b30bc6114423484630dc213e49698e3c8dc31eec3d686a08d0b002c7ad45ef988e165c62645e38f5a0fa427c85e30bde39742318e3c8bdf11ec2348e2e8bd717ac23a84691ca517ae72e845d1cd1178e2eb85eb0bce4b4c50744f989f235bc2358e5c89f312042348d6287d3175c2d985b7249e114c8ff83e91c7a12046ae43e988f611f46b7439f89f21afc3ac878a8717106420b800b24210cde06893a685fb090446b965102d209ec318955d123d0beeb1d8b8e83a70c7c0e942838e1a5582130c3af2995064e1af85e32c020d343d3839e81ab12bcb7d40b38de21b842f840b184821f3c8f840898506512a00fc51525e9006619c83a905960064059897b079e1a141e9895f12b625344a8823b0372007c43f888f26164dda00fc0b3003225ec342895b04de09ac41888cd0162007c17d812512ae02244d485c112d625245bf8978816302cc00c897b12a20b2c342895b055609bc136905a803f0984059801912f60ce44a883d3129a09b413783a9128a007c00880bd079e257c11d82cb0d0a256c15581b90326035406982fd066e02c43fc886910a2) (ReplayFast.packedGroup 6 0x5634638958e859700ac7b8416d80723e4207ad621167500ae07a837302da4ae407a82970d460f94015828901ba042404b828b2e5209b46bf89950d022a1c188831f07ca1a843ec8e950466329c4c3826d27fe5e5c15a80450c1e17c4274885081eb05b495c802b01ea0a9c0b692b9005603d44c38289051603744ca86812e520f9432082cb04a64b1c15b92d70d3e572c8a28708859705b495c8641005603d44c38097051609b4165921729721f647e182b5071e17c4340972907ca2ebc02183290dce2142165c02b130e025c0b692b905120a2c06e89950d020f9413681090d3e1c2416583c71cb90b2e34f816d07ca00ac95c828901ba26b40848641132a261c04b828b0d025ca473a82cb1c223f0cb49832881eb0a648d7402b82da4ae414480dd0d025ca4136935d00560a5c14a86a3194e1a84a6694b5291e157c8f587d927fe0c7418882b3192a2e047a2402baef205b406e935d25720a2414589950d025ca407a8111291e131435482a709561904547855f204e287c01580b51e82119479940f582da03749ae92b92e5209b403f82990d46042c07a82b50566398a07ac6a3021603d42af8fc302c23fd20b6cedd02da11041b99455071e3b342ef946704a6020c1a38ca7054a4d6c6324347a8aa0f1c1e483951d9a175c2ef946704a6020c14e8f470f520d1a220c16d06e62dda0b6c4410d4605b47669455235e04242ef83951f8d05b622086a3098e157c27e855d194e36a449c8353146e559c7e683a901ea0c7c188853b06fe0e541e3857902da0a84a669721192a49d20b6c52700da040c085823302ce14d445f8d11176e05b452893612cc22e4a29dd46b063e46b42fb831106c20c7451b82bb27fe36f42eb81d922820a849aa85350c363c3c7a9811f02424212220ca371f9a1104adf945504fe15741e3853b1439314e3009278917f421c87488bf21b9287653e83828a77025ca33869f0212040473a853a888324e414d863106a628dcab38fcd05520ea408894cd296a3f14b6184ab098e1a7c38486ff0aba14cc38d857b063e450457a90550d8e314c6888bb71d1228742208cc2927324e46dd91af054d36ee49c86a3098e36a451b826d054e0a7c081810b1b7608cc2ae8181123e17549aa9274948f041483c49399f9a291c71e8f1f1fa6096c13f822d12713c7e51b956728fe38f4a6082990aba157c8d890251e9a1a7c34e8f1e9c7b01fc13694672b7e025ca2a810501fe09fc7f7855c948f18f43208a371f9a0a746e78e3d02225b0c263869f0e12157438d82930016291a71ec29d0c7a1904adf945504fe0e541e38e3d0ab90d1e6e7826d2b7e51541ca86a51e4a04247c983471f51450612691409de32524778482782d2209ca3e515186e60ca2779c5f127623bcc2ac41ab835206aa8a7c09f29a9452e269943ca28f4a6cb7390708bc70ca42f183d4a28b151438e8ef3928a3bca8a0c3c712b5446e32e85f0835706ac14e51138c8218f43d889ff1e4a0f5287ec223045e06d27a3cf4706e643ee838829ca03f407c1ea50f5808a149283cc0ff0e1a26ba76ec7e72a6d1d8e1d387631db91cee2eb873aa0ef02642545073833a3f3a838c625123d2dde041825326ba036406d95e326ce279e0ad89e6969704041b9829d04f62d2c5be94e116ed41be1b995e3053a247c5a5833e98530d5c614414b831e052a063c90b018e257a832d7571d99418e76688d0a0b70c0c1ea504d85d60a72821cd410ff1410638d89b2a07f1d8c3b38a129e4b0f843848e618f2a3c9229dc53b0e1138f613d8b7d289e38f4991829303023e4c35287d92ad23f0a71ec55f04f62df4a27968b130e025c06280431cc21f6435287091c7a3e4a730cfc3071e55a419482930dce398281dc2972f2a515496986412d163f0c18f89ff0fb235ac6a08a790e1240ce927865d0e2540a6389871b05260ad498d4eb982aa009a45fceb9117e4fea813c867083600340078e110a3a0ca278fc10b02063c7a812c7b907c208bc29f85192902145c1944f1f84da36ec78f4db5853e480c6da501f86220e9a78fcf1f0465126e24d85569f473e8c3c34ff593e2080a7f9c0b914053f3632c8fcc9fdf27cc4da82329fc71da4a804e6783fa399a7e7c949018907360e68233025e0e9a721c0151c853f361cb82ba9f971b0c9454fc9874e0f527e3c2a1054e09ec1b08b7d123d03d63ec80f49f8b088c118810c9f870f549ff977893431e9c4d0439387260e9a7e0c5391f25314e5db8b730b46314a7d8c3e908793ea64c383951f39075e7c9894903ad3e9e1b082a69f471d74a1c92749f3b1e8c48f4f998e0e5dc27aecdcf04423d727c9c109020208ca718c7eb1c613dee6e794b5291e09347aed5910bbe247a7adc5fb2dc929361108a4d23bd0e4e3d8839306993d3e1b280b30e913d1e1ea838f2b393d1602480269e571c441b281c29e5309ec46b4f278e361572792c7630be11c5e9d887170be138462f182be998f091c515879b03bd318e6318e11198d3c7e71e87089e17318465c947b1665349e1b98d26955f090c55744e98d9a1fe427481829e0f171c2a08e3e9de71b0c2924edd8ece17c276dc5df1ca53b663618ea18ff24a2a74ac39503ee0f5238cc627087515ce38c87150be114ee299853b04660e540eb92830ae539a60e78578857f0afc2f3830e9ccf47a406081831291)) (q (ReplayFast.packedGroup 6 0x1a8c25584c5098e041c081837513c21ecc3de8c7f00fe01ec036802b06a60db41f683531302251c4e8811d1bb627224f0c4c709560d4c4f0806d005649746038beb0f9e3d1a4f0c103020e131c26284ab00fe01ec0368353005636a499486a1150e1f044c083ed13a30d4c50089470466059c08e89d117ea2f8c61083af26c104765818b09160204724e8d4592b0e30921f6caf507da065e0cb816917ae2f44aeb8bda87db2c0c5848ae70239065e0cb882511160fb44e4cbd117f22cbc5fa43ed9bb654b45b383ec930327244c089e12aaa27427bdc1e51ea53d1e5828bd329d2300a5b3cb6717e9353e6a78c0297ab30246018bd50b362d827a2c0b90176009a78fc10d046602ec5004edd82fe3fca74ad44f022134461f38dd71afd2c1e19c8d11065919f614c867c823b3844583811c9d1308ec1f84e8796d60eec6124e63875a49ba72ec021183d2f3e0b38169102e2f3c5ed4e3d8f661e32583c4ad160d38462cb8b0e96032c3c1d78b0096cf2d9c6104e03875e2f8a6fec15102be009a6edc7cf0f923092573cb0f07762b9a6ebcc0907762d826ddce8707dd36d63e783ea9b5b157438d95829273280449c4d8d97d659c460147a396fa1e8a6bfcbeb299e300a3cac5df0bce1c743ca4d4f80422faa5eacbeb1d46300a4d3cbd5134d3526683855c977717dc5dd4d1182be358a087c25b021d330e2938dac992b073c2ba4c8f8606161a1a8c3e31376009c119813306a131f60e7975098e3035ca394c278f8e4bc25dbc0572dfd2ebe386816497271efc63e4b77860656725adc7cf2bcd2d2e1ad970894a3251437e4a1f9e86403c162906c943b3ccc7ff82c520c126fe0ff89be93af0f5418183a6937f0c5c7e4493983a20f5247fc5d50bc21bf247ec3d506223f8a45fc0990705224e32c82ba90a319643844749a11a3fec168909c81671f7c31d8ca70d421d2433d80b28f0b1834433471987d2309c11947139aaa380c1698d9a8e1f0aec6ed82b88d93597485f462983021c6cbd646219b8e380c1638d9a868f188438e430d84a6279c95642d5876e0ef41d88c8e859f0b3c65d83b3190d0b3e1dc83ab193909fe0ac89d680570b3c01586452a7100ae13f82cf05420d1c015833901da1a3c35197ab20be04040849721012e54ac35082d5061a4b5c02285d7018a3b347f28289102e46840978026861b0c348058eb1200236347ff430d85a23b2c87588ff218d0b567fe90ad1d86428c2fd802f11f909fe16a829725720d1c167802b278a0ce482f95bf146e515413f93e12ba61a946a887d9061a316c184824d0176275440b430da14e42bc22f90a484ff0b5414b92b90056417c51b83471d9a19642f395bf04fe515404b94670c7a4b4c34f879507f60c341b48f26861b1a7c9e283391bfa02ec3c68c5a85ab0b3c1538641053a0d1c01593c520be025ca9582d50d4a1f6431486c9051a0a1c18680bb18b51b26314905f012e54ac35287d9278a316c33ed3e104f62df412694b920e118a685390af25ae11c485042d5859e0a74015905f068e025ca95827f04f62df4153863d0c820ce408081090d3e286c16a96e7051a0a1c76694550f2a40a42ae42d5859e0d1c15392d3053a1314015905f0d520fec31e864104f62df40808a1b0d3e042404b952b278a0ce41968325128a17c432c87090e3a0b5450180bb002e37f418742d5a89e40a4b5042cf859e0d1c32291ae859f0b5416786a286fb0e3c5a38b1f06ae2cca167c29925720d1c041802b1c7a417a164d43b11260b3c1648ff0868f00ac16542d58056041c165c2d51ffa3cc416990ae805700ac32282cb01060df415342cb80560d1c3ef8645235e1a8c99492c9054e0a84084836b0595126ea4e8f7a88831c3c0c1434780561f7c3228f710d924b2433e960f002a0d1c153952505410d1e01586450d923dc413686a3098e19543ef92c92aee0dd4364867d0fbe191496484d71b6a126a015c347010600acacc42cb84f62df45ad94e71f3900ae1a3808308824b1c06d82cb1bda094cae9894927c218f4015931b0e261ea483744418c7a0d1c0418253059600ac98d8b4a868f1104351834708820a84262972105960424263802b263615742af86290e3209ec5be826b017207dc05d89b51f251c6615393ff06223f8c54b840d976e1032314c7d90d4213a4b0594e70c5113a68b08fe088830d1c2748441059600ac1c688d127c229f438987e50fce1f642ae855f203e093499c8487152e493c8a4471394fa29e4353c6a50cf614ee8a1838289d31104165802b098e15742af836d09d21a7c969869d098a0c7418f83111a8214ec0fb85250a6a3e4a29dc63d0c824ffcb4591131fc640cc79244e98d3a0f4c1e4903a88830d1c22095d327c20a7413d8b7d059629fc1a3829d0c7a00ac98d82930882574c13d8b7d2bc61904165838d09d2157413f87b70cf627da274c63d0c821c6c90184e90a760c0c7e1453b849a02ec6a444e98fb21eb453c87192bd911061a3829d2bc65de431e8641059600ac98d84c5098e0404084869d0d3e15742209113017207dc05d8d3a888309ec5be87090e261c6c32e8b5b0016353a1a3c2cb235e0a6c0158299059603fc083810500fe01ec683895d11a25de42ae91b1068d0ff63ec83fc868f1e141a3867f14f25ce43d789bf01890e563ec8c7f0d4d0e3e6388dd6868f) (q (ReplayFast.packedGroup 6 0x29d66a48f3314ea42ea6a4cd4908f611f47a04d49a1ce11fc79e46538ca63992485d619121527864f08bd29a2312042348f3688c334446a484611e81352623c845f1e6d344679c90c908da4362230c46121a1341e2cc8ba698c71e749c24bf19bae2faa5f4cf052435242e485870897c74be49418ff6867f1c4419f4bdf865a416c1944bd59f6a143c86d4bcf8f6631fc80f4b9980be3d625b6c7b30d9a27625b3ca371ee12d8e84f8fab0a22423a5afc3bb190d102684784091f552cbe2f084fa96430d141944b0791da3fe257ed095211e116c84947bb9b9e1eea573c02f04ed26b608089ac94770edc51d4a298b1628a24f0c24113c1066e049819a940b0ce4502427f86e609fa53ec2e91eb923b601c88ec82371f3c08d49f58e3627d24e1c7311385289e11e927081c303845134a4382ea290a53cc7db2cf9280e01d8afc8e631cc400c47a384f61e8a202c4052735278e284945a93c319cc984419b802a066a4eec01329e9272600994f28eab1d54b4f4981876e392a19fd5c1067d255628b94848f7b3eac8478ffb2d1e427a162cf911f4a0b1477a45b18c3216c23d6ce8717f11c5e7ff90bf05a63cca33ecf911f7a0b4c77a414f802600640a7463b88f64352275c895082511ce2398f41261e3ce2239c473216e11fc86c447388f211cc85f44c7898e4252274ccff16920d6c65d44d7a5a60a9a263d09d08e2423a24dcb2118c5121e2329108826704cc11943fd82fe155a1cac7c927010c362f38659068e1c22130c3ad1939053e4e2911a81631fe44bc402b8b2e16645cc40138056004c130814e805709840589779005627840cbcc0717d60d5c5e940b18026098401589e10162020caf1830d098e1a7434f819713fe0ff41ca8c0287fb020c12983e32dce1c2438d85550a421e1a1cac02b016209844f0830d095618c4bbc8beb180e534c5e9414f84a6020cb73817507c6578c13f815b029e3f3c4ea935c84ff020caf1827e832f00ac009808304c20c3426384ab2bc6065a186c2610026020caf18253054b4b1c06c80db13ce29c2058c02b0026020c129826105ba0a9405884c7090e5de45f58c03095a2ff20cbd77917d609fc68840b18026094c13092c72ba6260406c830c80270984bbc802b00265a241ca801301621f64130819707c60ff4263869d1e4e57044ff870887fb02c43ec8261005629e484a8d072b01065e00982610056065c1fe80b0872b004c05887d904c22d9c1ca84c7194e1a8492b8f590aba13a42af4395872a02c2117c22f0a7d065e25584c716c5004e13080b10c8a0b743ec8da9194e18ec26b87ad002502c605892b904c25de40158717032e0a1c57f419781624ae414380b1032e1c5c95c97290d024c6c130977900560a64144855d093613aa0cbc0b125720a1c38b80b1257209ec06e97290e620984bbc802b0f7a12ac2af828913ba01b44e4819715cd126e06e873107ca093424d933b1405065e1208ddb095601b4085810700fe065c33e8a01183e2f5ca2e83a911ad1ef638b80b12e520984bbc802b12aa1c5c058972904c215742af89a126365de4015956708864ce427547178c8a02c43ef92c8898b4a24a6093528163341c058419983322c22058c02b04c25de44f096890161066660f835b17e902c605881990c622784130977900561c5c25584c5160a29f4b9087bd17ea2fe45fd8bc717da090c3bf8e8d0b2e238c5f888af030232ac6d6911508ca44123dec02b180600ac13080b10e2e1314582824113c2376c0cc8a7d0c820a34312826b13c61a7c34e84ab07c618c4a6785c30752239c48e8c07298a1cb437f86cf1e4a1ef4193824d160e0d1478f4a7d816227841308dc893c70984058819913c20a646e4471793c209840158a7d165e02c40cc82612ef200acac092af0e2e121c1268bd48e2f0a648d8976c81632784130802b160a02c42558b5e8cfb1c5ca6740b1833202c4312867c816300ac130977913c206643188b0515fe278c0368c0701622f4a4f1c261053902c605889e317e919f614c867d1d2a0a4a0ccc19913bb0984153419980560984bbc89e10d4612ac26284c713ba2d9c5828ca704f62df4135805d235e042ca6e807f00da2c144d9819917ea2fec5e38bed04861f1c2e1937511c6059c45791fb2bbd06660cc8c0296cf278435184c7095609840158b63960a2d7e6018c0714122f4a0cccddb299e06641d4813b140a0c9418187bc965f404c881855f160313f49b749c993922c0a573c02b1609278632289e104d609840594a958216040c11949e18c8a2776130829e8e2f2f3c9ba426186e60db413043ed8e2e1c22130c36104c20dd426384ab06a600ac1f649d197a255045fc426184c20a5c351498184f62df402e93e114292556ac083ec84c30dcc1a9802b04c249741b0837512aa0ff2130c36106a600ac1ba836d04c2255625584c707db2554601426187da0dd41b6829b06a600ac13084eb960a301c5e98beb1bae0bf2130cd070056300c088802b049a19046f6863d2cee4f84ae9887f0abe35240b0838d152a4ce4275877b1e8a09842bf89dc92ab2c146038bd31afe090c3e683a910d909866048bdf04c22faa4a3c3b512a91ef6bd987bd16da30345f483ad29d91ef6aa88b6316be0ebca7643ed85420fb412c825b021609341ca835300562f521f6c36107d912b6256802087db) (ReplayFast.packedGroup 6 0xc3a2fac5fb0bee17d481e464d98a640342fa900a800719340014edb9746168c67e4d3dac2e0432566c6731a792abe13b91931e6509261248aaf047e2b32476d0bf21de42244768fbc9c9f42fc6a2900c966b071c8d48edb1a91139e27387611c9d2abe1248aaf1669451e23790bea17b43c47a94be9a09242dc80290c317d25282823d00b1a8a42f20bcc4f7251605e4b2248a3a08e228a708ce1116112abe1238aae872b0ee41ca4f078032009c78380bca137426c85d4eb19d623b128a0c0c300864502583cb071ffe3ebc9039080960f3514583900ea13735148044f4f936215d2681c50b09fe438a583cd45160e3e4255cc5a90b5a16bc6814ab7956e165c55c4c1d8f460a4a56fc245183a03ca56ecadf15ba162c5714d17a1ca402487490dd1f7217dcac24bc3a8362f0c2cc8d1681e303c486a4adf8b2e15fc56f4f0ba1ba14148744b0b9616426a6c1d79b065901d649385fb1b05001e403800700e93c1e5008138989f0a646274c3d8b8230f253fca7f0d09000e16180029baf1f3ca7b49c3a91a270a35bc6a90d6d0cfe1b2833e8f171f6c3c54ae78c0a2b9a6e7c3c3274929f63e497168cab089c53e42ed8caa0bb2579c26f15e5299e00c801314cd34ee2a68f068ba70d642e94cbd86fa3c2a0ebc10903ad1d163a282bc9437373c50d4c6587c2319250cc5ab14310c3632a830c989f43f48a34c3d8e223d3a60fc26b1a752aae0098aaa8d7b182435e4a33813228ca5dcccbd1bad2c7658e8c3c970f19c46274b7397722dcc9988b86928f307c4a38be6a3c3280410351db97565dbc5f151d99606008458451d797a200845eb4f1f9e3e0bda8ead79f146d0bb61769590981b0a1c8d84387870e429a4fbc7a9181915ce0ba857313ed46f68ee84a30d0e10f28ddcf3d201216cc87451b98a9a105a5eacbd521a903c676480f11e7946de86e8fb90a1243a28d9cec7200a430cae890d6a35f58fc25451a7801e547a7b4cf690ab5372629a85331b9116fea0385bea31f141c85b45bfa31e16fa884c09f2211270e00c8e8304250fce1f987ea82af525497c89c281cb055c07280e90871270e4e197210baa545a8cdc541281d054e0fc81528b77466c25e84b915a913e627c85baa32f42e4860850121754646a0397950999463e354924297574be42218ff696a75b4c28196d68857014430b85270855241e5a984b92b4916165d58585120d45c697c80dd1391270e97c972113865b641774b5f850e0a8217dc27b16f9098617d826116be0dfc1da82faa2c732dc67e83bb174528c60718a30a2c304bc4ab45658f5215928adc673269d3e7eaf78ca284c3098465d49079756241a5d8cf9f073d16162c2859f176145368ba91810a0a45328abc00b2e8d455605680f6a293476cb314c0d8f621edc3dc83ec87430c0c5bb87b107412f866068bed075e2f8232bc657228545164e79292a28307e45a6513180260064059457b8ec215ea545ca8b19ed40965ff8caf15a233948128ccea22f11c422f911689971f6400984ca92e7581c94d44cb92e6132a633ccd706ae319a891cb7b06ae2e9253bc24714ed3f266b293191f91446ea0396108bd7125c2f551199d9a417a889cbf5183e0d5c5eb510b84ae5b9a3c4c9bd0f1144261f482330136009a761cf31214e03c476151078fb23882882c5732691273604d89cca20725249ab51019fc628dc9af50b1886e10e42ef94a298b7151c21c4bf198b62fc26b7cd6f2f2542b65e996a1180e59445f54e218026006471050a593fe48524bdc53312f5428e0678a3a890f0df424347df8fbe004c849d5930d41423621785569ccf030c06080151ccd35966b28acaa10b2c3cad88bfa9b771f246dd4ca5984233241d58ca49ba337445825079a16242bc3b990aaa0ef194c919406b82fe01aa644d119224611948984b97812641da5bcd0051583351485b486d848621b2035c0e700d528265568ac31582282455d4851a8ce21447f24b3d8d4655d45434b39ac4632d2577cad906b62ac24a5c94b16f22bbc1ac8b96964b338c59e835b195d029622680a48d6f510c35b943895db0ecc1dc8c88890f2bb483c847b090d054e0a981f507d2009a576d107222a118c88544ef89de4c5237acaed16720ecc59246e38dc61bd42f85079a20a11a4880506f929202fa82dc6c309e540ee4a29764a067002c21e42b1856209d23fad29d0fea4a0a814c46321a1409e12d96b29fdf5c847f7502581a24eca809d3d90951400631184a89ff3004c2654fb18c463ec27fac68b1fee03a4b784dc99b9208ca7f8d27321293fbe8d8843725ce18ac1a74a9b936a2a6a17bc68b05ed3f4e00980c285ef03a417b4fc995aa02ac5d04eb19a8a3ac2598c3c12ef52bb61dc83ab1661189e38486270e392ba6576933115d13f1e097830e9f8b1c34ad546dbaa1e3f9236ac6db0b9a1b5275cc1631d713f0e8b887089f530374ac84f5dad0e0fc4a3a8d129e4b3c9421e4bad8972165c67e4907920e2eb2799c605231d3c9e6108e0317e92e465c88c1517de0eec5b24f258ed6189a78fc44309493a5605a82d89d1b073c2bd4e87867207fcba743518e220d4234ac69521cd39960fe81f70465392e1e3820498570f8c0979416826738e4097c12f02652da65b48c2b2d5d114632984509bb73ebc27f8fb69b9315bc0584da9877659c26a4c65308ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b4ad18ecf0dc20fb47a244ad85424f845df831106da096c8fa8584894b0c441b6837506c20d4c0418013054204449f094b90e8609ec14587eb094a1fd4ad386e12c36568c1dc83b7095a2ea2370d5a70dc243523fad0a7233e235a252c4a525f21a2c9e8860f0fe9235e04180132c364a9457288d712b212b463b47ad9806402c5b047398f3656d2398ccb7174633bc4cc8cfc8dc300aca2f8a5b1785019e03381828c9b0dd46c98d268b6f199c66642eb85d601242db832a89cf139c86b45b785422efcae993e102220d8453f960b05265d542ef91431d9a193407688d12c3e2a64b4e85b72432117c801464d85420d8413d83a906da0dd404187ac8b6f1ce480644e7a00a3b1c90c90c287db020c6c542eb85420a24145804929720444398832b06da0dd473a89d1008a183c17583c918fe500499186a907050bae08883ed0e8652e49f087310106004c1ea901f0fd60ad41758ef2882b0d4c1b082be87170e2c2a08930857f020c00991d701c251d48ec886d057e09045fa42bf81c251d443685d317ea222c7ae42918b6e3f8a070ce5d17f101261b682a100920d840708bbf05220cac084810102ae039415f8fc085232efc1f680690c5e40dc084810104d60394a718ff301061052070c0ed0c9a261c024810902020a44195812f06c20a8402292d704d61764370830f0512038401342918c9a0d8402482a101da0a442738987ad8a2d72273c109130d0a46148804909ce2a8a5aed0471d625aa46a2921921652a968f386c89547004c2648be307925b148f144e78026139c26449d1a9c23d140139797012e2f3a273cbe31fee0f1c9e8429187520dd41b0804902120404150827b06a6020c00984c313a2139c96b96c51c9e1eb406a89c1079231fc3ed9455052214924e8c3a906ea0d8402482a104f6020c009828905160fb44e896c51c9e1eb44e087db0f0d27461d4804529c201144338f930bb24dcc084827b0106004c07685c50a821e1c0c1871d1cea1c2472594710f5a587cb4e8a992432271c80646e18baa1764632830e89cf175430794ff123d0a4636187f904d615043708d6b09ce23f41488f44930f4b5c02285d529c2247a3d6cc0717a62fac46b8b048e733b2c90c90c6882b14e429887391f9e43d42af43ed8f66261c991404980920fb415084c32e4252d4a57878f0b090fb6024837506c20b2c15094b5295e09ec255835301060ace4e8878f160a1eb4ad3954116ba50745e8404985420d841ba8c0f05125af412d80dd291e0c441d49195299a52d413d84ab06a6020c0098d270aba2e0427e89d11ee246b417580492f2214dc29882b31c620f52159c76d154a2a8c68782d31e750126041855d04d6004c8b884c905d62f8c1e482b505660e5c3f5802707da10540244c0f86ea0d84607825b021a0a8432a8c6b9ee20ea40418b05180e30565e982fd17d5303e1508bbf06ea0d84a5a80ed181e0f1c1e48c151ee22d9c7e68579081a402489782d31e7930561d4827b09560d4c4e8c08318062c14a6789d0981f0ea425583531b7a3dc46bf4be58026241a2b8c9c70ae12dae0168bba963f020c2ae4aeba89e59947e749e78a6a3a82438c77715d643ba435d0e70eea43a23dac87117f51b2e6358b3f02de2c7a13fc6532f31020e13f80828b0b004c07689c717e2303c80e457196c230145e4935117d5152eb508bf10ebe1e2a294cbf918462dac605823b0a5103566708caf19220352198cb7d0f6a08a42bb85851c4638547358e7d066221aa152c491014215c4115415da5ea105c5f282a08107020c0ae42538d96480a0aec25313ce05742a581151bda574c1bb82a4975743ec153454b82ba338c31f87410e6a30544f385530a96094c14e827b16fa31a4140825300263394264868b175648945f14ce3854e30561bb815c854b29c40218fce82bb094c1b995e3054a279c080837302ba094c14e827b16fa305497485552b9628848e84c1586e60a7413d8b7d13ce094c60a8c69808641ca60ad59900260dcc14e86250c8e18244f3815d239218c412992ad23be0cb41948177075213dc92d8b9c93cf094c08680db01b253341b981b52bc6279a607ced3227a48648904bef83aa4a0a1cec22b073a21425b2cc1517de303c4cc8b64973b32bc6348b9d2d22338a8f7ccaf18d20d5c671518999fe32ec1ab8c729f332ffc5e98beb180e2d847cc8c0881ab03546674feb9fd647da8afc26b00d2009a897ceeb206a457c90c9188a23f4b44a6c89d89d9f406c8978ecf2432447a8f5ccb72ce233d287eccf92ce232ea672c27b16fa5b9c94d891e8ae315c422b4c9197fe199c6704c4397fe310c6488ce1266233923b1c3190ec53046608967117dd0e661cc8ba0a0eb065c6a74399ace22e3a15fc09f025e0e6415f4f3393ee14fa5d5c0e51755313e5d184b917410576041815c8aa30b0c168907482bb05741b992ad2ba605741b985510a9e151494d90fd04a63ccc62751e7a9be2a62627c01304a61324153829d0c4a313c32392f917c61824a8750658542501c83251e3938e393a8acca3718fe0f2425482bb0bbe53e28a9c40d21a9402e2c18c009f63004c2559253120d3d7e7d88f5f1f1611ec7c24fb19f62456423e91889f63120423f915288b304d422c4d3d802634f40884459814215b422c4f339f620a04151436392da0c4410281c506c6) (ReplayFast.packedGroup 6 0x127cb53894e826704141378e39234a26ba011c473020a037c09980df00f611cc082801d2086084c03f864300460cf4baa976d136a150ca3688b3066227c40a881388663084c3a080df020a410c38f806b05360fb41988de287db01ec082802300fe08cc3298c7c867b1edc4fd8b6c8667557c58442dbac565a02109d47f002601ac14c807b0b0a084c16d940701ba4a3c48390c321b2401482490b7055e00ec8e1833284271614009975728fe5a7c0358083053201ec03f86e10e1a241c06f83ed1ee2417c310810529c208cc2ae817b04260cf21f6ca3707da3d32386d06315411b862c2801328fe5a7c035808300f601fcad1847301fe04146f8855d1fe622fc062464d820e29d2316c013138d01ae2c2806a8b7f0d6c5fd45b78df235aa035c5b72c8e5e84a3f80d900d618fc32187e10e6a044c4858f4c80d716dcbd080d928fe01ac14d92e9053201ec03f80132eae5a7c013898b01b252ec041979915122bf22dbc08305364ba43168099017251fc2df95fd0a9a16da2dfc5bf0e7a18b4041947f01320a6c97485b78b6e5a2457e45bf853618b404c80b928fe4ba412d85c914f21f845ef85be8c5b020c14d80130c5a26bc137969f0a9a1cf474383288c5b096c14d829901fe30ac01192e900f601fc00985c90f4e1ebc3f0870d025e1fe4bab8a4f0652107491985bf8106121a2b3c609135501ae12d829b053209b42df862d01fe004c03583e52f2a1c340978997065101ae316826d0b7e00740098ecd2c1e519c2b3806a8c5b09b42df801d04b64984089862d2c1e37cc15e462d80265a7c2df801d2eae096c93082bc8b7f01fc4ea89af012e5e822dbc25b002601fc14d9757010616dc2df80ff0ab618b44ae8749012e1d12316c2990536020c2df855b23624ba41be45bf80265d5c2c285b701fe0a6c974825b28fe01ecb4f8299010616fc4ae8383042630ac1be45bf8a8203fc12d947f002601ec03f829b2d3e5d5c14c808328ce025c7668fe5004e5e544f98c2b2c5638fa2dbc25b2f424984ac88f708b0b041c2bcd47f14e915c63d58e3c8a97470407b4529802655d2262cf69010908a639e86bc80cf14e4033422387c2088c11483df040e5a846f0441585662e9a1f9cabd15762b0c17e8aac87b70f6c1eb8c6087371f3443642bfa2be14e4884415d8cd616da086d4cd021a03744ad4155936a2c7a024c375009101ae2ef873a809301240358155296a533418e833906c2044400982cb082a096cb5e82332eae036406d97991d72057493a42b38b46162c5cf415580d60444024831d00d652d40aa8163849a081a0aac049054209ec035831d059612ac1b6836106a605543c782cb1f31055619c808302aa058c4ea810d04b60aca035c4c500920e6c035833900860fcc12680c5012e417c1b6836106a60afa262c049073601ac19c825b07e7010cae981151ac63f3a1cdc39b00d6131414b836d07e513161cd804902020424386836100d60ce402180130542288450d8f93142a009c04c84c902ae4be4b1a84a8873701241b0806b14423e4c19c8043010614a4262839a8a5302e40b089b50ab513169698a2102020424386804301060594a278d3a8737288408081090e1a0ce40218083054228540138f4512d61504afd406b863a012602487470736044403582cb098a1056255836d08291316024806b07360444b5f84ab1aba0d4c1b0801305964994318852901062c142a58c1487db037ca0383ec87e7004c255858487370db403580490ae24f845ab8e7507e6004cbab878f294a0a5c1b0832b061e1314832839b120e450c2bc9152898b4f845ab8e7507e60d4c82f82be87e7574c9f080132eae5294969808304b60354b3e84c522861ea43d3857907e6466ca78457180d601240098297095615c42c2c4c920ca417c20a45718092004cbab80d522860424080806b0f1e52949698361065604bc187877b265e5b148cd8b9107f50fce8cd855a872f2a94b4e406b80920e5c14b836106ea0db403583f318fe5e541e483d30c62020c009975705763dc42b88af5215915c63ed96bf1f450fce63f979507921c3c6354397872e012414b837500d64b4c63f8083002629e42ae85270c9a5d544838be8872f12ac024829706ea0db403592d318fe5e541e4945507a60d841d4808301da3aa41cb90750abe1b24b4e84fd1146020c32643978202513c73a863101061f6cb6287870eba075c1128d3b1739035612d80df09860452035c01300920dd41b68361052e020c03581110956035406f84c3280e523c1f9907507aa3dc45b3855f072e13f4997894d081a182c84d40d5822212aca5a80132eae0ea426489c901ba56447b886330ae101ae009804906ea5d5c188836d052e4b4c754806b0b0a035476697950b7e0e0a2c2c1d92d8a2c1a06ad2d311fa48cc1c1406b802612ac080810901aa1324009837500920a5c832969f06da0d84041855d00d63fcc47e840d152e41d206ac04925a6004c1ba9757294a0c441b683530b0a130c1d480132d8a03522c2c4fd0986450c08481011d52150429287f909f64cbc1ea81d9160d12b60418013168a12e45a144a5aec2219a1f6c09727b50bae65a83b717410126175804906221e3a15fc0132b460afa024c2eb00921294009831104de0db41ba8361010603b4150811127c2574c5df8a7f0526177c3168ecd20be)) (q (ReplayFast.packedGroup 6 0xa9a46bc26d18be34d464a48bf849628e2458c02f006e3a9a452cb43156212fc5a248a391461f343e78cb4914733dc3ea8cb88493091c9b682488d0f175434388b326aa477407194b11e9921c6194950f290113b62768a1090db123c0df486b80262afa426c03d2a111fd63fa85a30b2e2e823facd0719f101d630c80748fd7089c8d491bc8883082422045818ea2160461347dd84122d823dcd56905020d2a3d7c2691b491e46adb90010c8d1e3683c887110d505f60be83488f132c645aa8b2b26622c223a2c47b205113163bc877721dd0bee8e78e391bc60bec6cd803b1c0e37746fc850b1a9a211c23189031bd614acb9787771bc10bee5be827b05f60c843a282fb0e7a1484190860916fa09ec3dc8043053a06a40b284c50abe02c4a42474580460a7217dc32105f505960218165234e008c3a2477da0123cf416990e68e8b041407f8fc505f70bec14f47438a3e4f7a39dc28f22091cde02e829e8e4706a48d3964f0abe56ac02d805904a22792387cf6f20fd1c36b1586090d7e2712251c08300262d645824163a96a058a176c09b05da5b2439b44a189420bb425146e98fba0fe234bc049054d0b0e0978fc705860d144a443f984b20fe22f4c23704762c0a029d33100a619943e5867307661d4c34b87230bd11a5e3a987cb263a241449586970e4e1df2370c6b11dc11b765688ccf0962409231bcad10976337a310c083034e067483743e397161e6497496ad25020f041f145eb8a2227a203bc993031e01da2b8c6091ba915460228e0e890b1ac4090881d12065a940a386d70f86063c2424077925201da28dc02d1a1d122e31c8e1b1e1a512c2458d76893f00fc0d48eae885f069c63440a181422ed21fdc1fd0bd639921e5c753076a4bba1cec0b10abd0c3e19c87d70c7e190c3c4424981f229ac12442c3804e0a3418740f3848a03ca0a1c321053902c63ed80b1002600640a197270e7a1ba436e8a0e8287050cb93415f960a269c5f5414382861be49e3815f016226441ce83cb114a12ac3ed83d30dbe0824519945507f60b0c6098c0b18322f9c4588bca8287050c1cfc3d313b5050e05886f9278e171c0af8013002e2644367839d0796006434787db0eda07642ad842f0d0a51546a0964f07a61bdc4fc86df149608143c68a331c420e7c5a682270eb626f401489f5093e18447749161053a0d4c7d9884d07f609dc1618849108e210c40f88830fe6050c1df82410c6e4eb2217c15f085d050e0a28143023e0484878850d21ed0e760588681278e057c2e387db07a6082410293b5044e0e7497d44879c9e474c85a847b21990ac630082b0802f0064007801723d228e2058c15f016210be1e98208845f105c20c85d5206502c69e380b10986057c1e986df0fb61e342b88a330b8e081411384a92e4e006437b89bd085e276c11744359fca146a161c84d0aa21e4416182d108c641ea058d3c701621332117c6f9090d02c60af93c70b8e0f4c10281c50fb61e343c78a4b04120ce40838f45086a5c849e3815f0106171c10282270ae251443c786df0fb61be411780b10c4110d60418339166e1bb437c86f70ab610d44de45858b8e00f40838b4e8a37453c101420793ce08ca0afc7db2e4e057c28d83d3246d057e0af87db236a081c0ff8a32840f46d40af93c70b8e1f6c1e9820728a24ed40e38d488993465c6818f0a893f156c4fb853f1eb23f0a093c1271f25057e0ac83d302c2057c3c784878dda156a117c55b0dda5c9a0afc4c90a8e52b41e993c70b8e5ee424f833902be05648e7934b090e130c4ea857b0b0a1b843dc822e8dc3176c1198a2106fa3d2a2edc3390bb5188619c93c70b8e4ed4a28853f0bb73b748d5458587a64f1c2e397b9067227543ed85390f1e1e34a2886f7046626f421a8a00890f0f4c24385710672057c9e385c72f72133451884a90a7210c48f094512281121ea5683d3278e171cbdc849f114a13242bd934b090d15ee7f794a6890f13242a38159239e121a264c3212e4d127e3ed85190a362ec2077c21701de07ba227c22d2025110616481e716c10f8e1f18b6087db080c18e820687c7251c61243518b461664610433f8c121c244ff8a50867b47b4a194331898247b2137c1bb2601084e4628440837f3fe4264415186d20a1c4ca898b149a02044b14133a07e30f2095c4c124f9044e120870506b65042063d5e9133901ae67a8ea3196d008e03f82130c86219c0114067ab3e266a011c0830532004c03580230992501c08380c716ce124403d80670216040c1098b8b00fe0a6c6e883e30b825f4c1a8844f14261d0436240c78852008a033c0230536041c7a840238532084c01180670c8618fc7a680130226176c063406784261cf4033810501fe029c01182130c862e2c31f806b00fe0a6c5f281331a820ca4095826f025e025404c809702a215ec6a08735131a1034468914d0a4a2d920a8c32904de020c39a8aeb131a2f7a099cbe5010601fc757808301fe04146f88fc509fa1c7c75490db200a42dc0df90d28257041407f8d4113be0ca2033c2130536019c05c810501fe01ec03f8083067e04ac67381f71a820ca4119826f153504ae19c832d064e04ac4d740678e7a084a011c2130e7a3504041829b0532084c31f8473004604ccbe9810501be01ec03f91a5004e0ce439a968b29c239945c980670a6a) (q (ReplayFast.packedGroup 6 0x36e25d5d1b70a06143c87149fb8d9e1e3a069c0d313f5113e069844e9753034c7e34b9f81a6554a5cec0d3175d2e4e0698bb48587034c161472381a61c8a34bc0d30d2d1886069862087f7034c1fd40a181a602824e6c0d313990cfe069833e8b0b034c2c245db81a6176a114c0d304510436069810c857f034c15f404981a601224f3c0d313cd2e460698baa966b034c59a4b8381a6399a5c0c0d31b912df6069906e82a7034c0a94b6d81a645824bdc0d312f52d96069905a96b3034c83b4b5581a640ea5a7c0d31e49189e0698626969b034c7e54b3781a63522097c0d3025d26ae06989aa9663034c7504b2b81a63992485c0d31215194e069865288a3034c228430d81a60c3254ac0d3152929460698a509647034c5c9471981a61c620ebc0d303ad2c7e0698fce9613034c8384b0781a63e4a581c0d317052bb60698f9c942b034c50a46bd81a61af21f4c0d307d1269606989a49347034c4d1442381a6108a075c0d301d525e6069897892d7034c4b541b181a606c24adc0d312b5255e069895695d7034c8f2495181a625424a4c0d31291251606989449283034c4a0491f81a6247a572c0d31fb121fe069887e90d3034c43446c581a61b123fcc0d30ff11efe06987be8f2f034c3cb470981a61c22119c0d304652b460698ed8958712fcb38420781a6081a55dceef15a2338425e90d8955b1cf428b8566954b034c3ec875d10d10eae5768c9f075632fa551c2a70e7a4944bb2856700263f9418580c295370d5c5bd4a99a156428423d90ae8d87034caed86c292bf257c6024a49845a59524afc0ab1745251e0578ac48943034c1258949094124a612093ba8f6b398c3da49259d96063c7de49078bae4464165490581a6257a477c7b11cc1213e4948906824f034c09346f78dca1bdc2f847dd81a6092c59147af84ae477a3b1c84f11dd1c4e3ec909283cf0b2c0f387dc8457034c887848f0caa06fc32b87190a6e17141154655891e42c22a8cd35235d14a60698b4c8943092c50244858ec60f52237d43d146e1282202c02302210f96069894687c301f40da42fd85f25772176c84b15210abe86b86172185036606980ff01ba004c1578fa905fa036414e82ed2ead036600982af1f520bf41168655052e0364b9f975681b3037415780d90caa0c0c15c43df8c0217ec87542fd855e03fc1508fa70ca90abe08088d1055e1b242378a96855f4b4c069905f01fe0a9c18f8696855b14a4269427d9326211c48187270a1e1dcc36a4265908e240c3704223a7ba47120e0c605000d034e0698e071a8210740e08b7d04f60a820e0ca991bbe034c7038d410aa20c7c11140d39b362a6c6bc80370c0a034c6ff8927108e240c0e08df529063774359826504fa1b5a132ca9b1af2099413ec50f1bf1099638f8a9b1af22df46cd80d31bfe00dc493884110ca07046fa94831bba3dbca5486b3023e350428a88471206212c30c860504ca0f941ef852b1ea651043b683b505fa292461b883d04fa0ab46e341c19b36034c6ff8a9b1af200dc4938849103e210445b86b10a12343c51191fd0b1e37e2069cd9b153635e430280371532377c5be863105362a446968841108e470c45b890301a63774a418df50d6204842848d0f0dc21384a2087c3090a2414b3140d39b362a6c6bc8a91108e240c424881f108222dc43291c316fa2a646ef829b1a5a013c3188605006e346c08f86b31ede0f846fa85091a1e1ebc51193fb23fa1b84a2087c30382121411b892501a60aba1f0cb7d1532377c14d8d2d009e366c54d8d79152221046a0860b0c0a00dc1f083e50a2a47248e38d550e26002c202940d1bd6379c69a84031cb2371a54dd1cf1a812a666a08353153237fc5be827b28fe0a7254ccb7d0c620d4cac54a8980fa02040134a7f8d7e4a42535c5311c25293e3e98e88949b035405f4a4782423faa492d783124a54c2519c23b26491dde3bb8fe6943710fcb76485b9a42216c16c4a1998de064c64c444f946e256c44995f1089e1c22508c55f0ab64ba4901837c93f7450c91993df0a2a010408384932e8a46a498a8b832652021469184d2825327dc23c8481025245f46b4915c93ef3c644fb8f7908ea3e124f4c601118222dc425891113d209d2001c601000527de4fd89f693ff001413a49fb825235a47b289fb27be3a4c02889910012106420b8f8d1f02003400785d70bb211549458f850906149c5488841108e1fbc48185cf885a173c90749fba8f214747c6892d13f614547c049fb908e240c358920f1f0927de8e78f00800f00dc5489441000e2122093c1272b5527a633596a48253433c23490e4824f04a40938e8292b317f435885092956334a17dc2fb148d17062e089588f5f101c3d7442f85f610ba2b9c5f91c3509fe4d4857284df162413741cd87c20732118c23104fd1c5617d9140860f1c5418349ad85f626b20d2c2fb0349066e17d819a856f0bec15b474d8b261d32198c7e506612796020939e889f1edc22749df86da2cc205ec043017a27460fc82fb13c926ce9168f5c82a7010c0a9497b92f63f2a4d5c24d1fe5269e0808a1a933b1f1c50c482786b2209a4cdc2fb2205263617d8ef0930f452474c4963897a12c466a49598e2226ca4a6d5c5190d1d36121874c928f273415e493186724782495c0c31ee124a60099432920b4084a8148fdadc2) (ReplayFast.packedGroup 6 0x80e21b8d5b1c1238ec71a8773031616ac2d48203045739fc2d242039c1238ec71a84691c5a10dc6ad80390316237c46e884b122a080c20781ff0455080e70488b72e7a38cc3f789831c7638d42348e2d0072360410184271c55080e2d785ad00a2173a01cc18b086e00e46ad8e3b1c6a34cc234884d1c5900e60c58e090aa200e42858505040634fc7368d99093e069602d805913a100e62a880391a7e39e40c58465109a395a01cc551034a11ec6a38e0908f6062c01c8e810532371401e813b0c060d8c7288499114e212ca158db686c7260c0c580190b5616a49fa920500be5db42928c95010a15246844039807a382401c847b13060d8c728805f010a06cc7128d1f1ce610e415e41a58aa2260c23d8d97034a351a15ec4631cb5062e0c584f50ace260a0c5c18b1bc908ae7138d9e8317382470282bd0062260c704855108ca0424080847b1cae08ac72480a12426062a2f0c0a1242617aa2c2ce57087239222b3c1071a5d154621b8d6d08f6359a280cd3f08f6351a219c099012e10ca27ac4371aad13ce27e9372886f10dc4b4848112ed12662d785ad2a5110de21b8dfa890f1fbc6b4944b1c8910de2408e09086e38ec2438e790a1e473c6cb4487886e38ec2438e511ad2396c2358e78890f121c74084371c7638242d78e79239e365c6db803303c61164739851527be351c7868f051a39121e21b8e3b10aa365c0198e7903c621546cb8e09003e39cc22cc8192e7910e6298848f08722ae422c85c707d110de23e8e78886b0b4c74744339b9a024471644278a6219521b1c18b061b484c21242bd8a1637ea101c50b0a2236420e3c769267902862d785ad084d027604e80a08347045cb38815c81b32884196406381b2044200bc24b010602c42a7854902b2018c21984ab0b8a005c1b181c70982068c4c88419082e5b4400685d70392115c7fb85011885068e219824b0a92171400b81590aa6068c10182bd166a49d215ec1590346092c101822725861f743d741a38866092c0d18175129252cc52141a3838e10cc15e8499034606843ee41a38866071c04185530a92018c2e28017061a0af4342960b053a10cc0e384c10106154c2a480630b8a005c186824b0a9e0d8c0ac82bd2cd63ecc5a98499016212ac0d1896d18850af621981c70106154c2a480630b8a005c18686850496056400c8b97296610d42ea85df0bc2115c15e843710d21974150443781621dec3b54435810610cc2a985490b8a005c12581590a9e0d8c21a8fb316a6121a21ad2331ca62d62186c0e91fee110c9198b590d12394a0e3c083086613340e38437049615242e281590aa600644ca92fb061a276c3bd8434861b175c2f3830d141d071e27981590866092c0e38209002e020c2a785490b8a0d8c0588551063e140436e44f382b2071c961824b040610dc3ee929a838f13cc0fb81c708660564a598373253113ce21b8433002e056412585c501622c0c0d88a6d04660a740b9877b0fd110de0ac84330496089c101822d0b0a0dcc949436392a22d9424c84cd0d020d8a00bc4330b8a05642a4854f0496020c0e5959b086e13cc0d181b1129213d400b8b4c89eb15d42498f4e89e710cc0ac959b086e153c12581cb0b8a15242a980b1010616148f496e7169a15dc2ba8c5f0cae255c26083290ace0a9a21bc7b3221e4cf2219d3e702b215242a780b104960764041843303964cfcacd96d10f4e15dc27b89c723d2384c47644338aa6153c0588433132249441c1923308e510ce2a4854f086613d4279800f003a179c20c8457070510ce9f381590a9e02c40418433138e3ef48708509157510ce87190ef0012496c7774363ad1a55bc27a41b599ca0a72031c5490496018c0da8227092e2f920dac54900c619542e281590a9e02c412581b504661c641f48171092a2d342ba877b169d06d603185c50a9202c40e481cb036a10dc3b58940836b0564112824b00c617142a480b10392072c5a7805f036a153c32a85530866179c928854f00161064125815924ea0d8c3f5443380c617142a480b10392072c5a78433092a08942a7800b083219542a980830032189c2f88a510d8a49d43f5c15916560caa313c063092a17142a480b10392072c5a7805f0aa617649348a430c4d018e2a4854f04961fac031838b2da2106420b8227038e072c00585d708ae46f23f5c1590a92092c041891f0342017ca4388530bbe1fac101803d0a51018e23981a3049617243d581590aa6153c0588bfb07d2018c0fb8c0f23ba46a42f392511815303e2a78bfb00c6152412583e903ee068c0ac8553016210dc2f088ff18170d8c1954bfb8a9210e421e85df0fd6152421c81a3049608cc24e8382923f092c2e487a702b215242a781b514e24a6c0b994f925864b9c2ef85e1237a279c2bb92328fd3247c3b58c1c8c370914b7445518fd23f42222cff70aa10ffe30d8f0f07fe11125f4c7e50d411f760418019010201f43ee4be78106006424b805f0fb92f961f4843881b3036408a49cb994600b44e544518e121d7422848738cca0ee4b5847c58f8a21ca5e7c02300912efe33296749757037414383612a965e5417780232099272e78680511d7d1e8e4ab83248cbb1e8c60e85f113961972280d1b717563edc2808fbe955f249c55746898d120bca5dacb61047608e455e4bb186ea070a5d7cd1d005e)))) (q (q (ReplayFast.packedGroup 6 0x22dc10184368113063c090850328810076044801d12de02444c28d450a1a25da048c32100710076048803906421cfc09a800f1bee10cc6c884ff0455003e15e80390b5e16b428b853114d633442aa855b001e00742618017017d04d6216813502ca14020cfc0011bd105960008de913060af40838413035a067c4a48424826b10b428082bd007a11642168001007206944b2896f00be05944c28993108222dc21389670a2e52242988a6b10a604c409a8687093a2bac581808482cb0af401c852103523664743816501720bea0d2c001057a00e423e84871b0a14846d081a9034a455a243c459000210b423e8da3057a041c01889931092207c243850d1c91121e15e8107007a02fc0ec8145030a55fa23ec439057911662168001057a39344be8d431b66017c083803d0c0e39dc6d08085003200c46ca8185004e1434ba5442d80020af401c8459083a25fc7158d9f00be10b46d088ad1b02212c4c98e3688b30af401c8d0b1a6510e60838031084910ce2838899080110960838019082600f4212442d92fe0af40838019082600f42198425937250a400b8be7037d108e12b82512c7905fe0968043010658f474381f503f23d144ea817f0465104e02f964e845700e42008895116e080c18a8d7c814300c4060400583b23a0a000c001000a37da044c18b1bc900160c58de513060af4002810700e752cc018c093012a2e4a002c089000a08ac453884b0825001601c8517000a02242119485130616ac2d4803114be157cba98ced0e1a020c299875d09a61a7c38440318072145c00280890846521415e80b10a0200c40508051114e2024a268072884700e439e8e00882752846d94089811210943f788f90c2e001401c85170d7e260c21082bd007a041c00c841281131094453884b01124e346944089884a1fbc44a88a71096100468e80891ae614346d74089884a229c4258d1d006220242fc80390a2e16b418d83211b3a022438f8d77030a2842209c57324fe1a3c38f84d3099a521405889d9172e02fa002c413084a22a4002441380721824048ce8108f639da002c0390bae145c35f8983057a109445387ef109622542098db71406024472d80992466450c002856d092614341038d97021207e49ab4091857a02446ec80971a3a52cc6a3441388ca11ec72b8005884a229c42580390bae145c35f8983057a443c91991431b5e15ac2b684930846081c2e380051a3a1402002cb030abd000615e8001008a1e1401c4001800a00e40008d810a4210e2000c413000a25fc15e85af02425cc446088b91042228424c8dbf08fa000471b81071e1a34ca000c4991b7e16bc2d6847d1c6e116430b8185000210b223ec299052e34cc71d8e1d031e367c300944088b312646df82bd0b5e38dc7868d33052a55fa209c00509fa10e420985031c6910e6002897f057a116410188c1117222ec42588a1115612642198dbf08fa121c21c8d32890f12646df826b057a25fc02180390b5e16b4028944b085a38dc30886090e7a08a4323855f0ab6441c00985c7136a263223ec5af0b5a06a46998d9f00a200bc21685cb04ed116601c831b1c1510de01c84130636148c7054413857a00e477c8d80800b001427f85070826080c46088b91096228421b4413882635ea069c0d30071104e01c831b1c2d034e18d8974800b001444a889d0fde22dc4259731086d00162d585ad01a6137c26e80050b9a104a069c8c11172212c45080d3086f109424c82bd007210dc22c873d0532008c6ba85210e45116615e8d9512fa370c21cc1071c3110de0508d471a5200ec8c940d39172228405088c11096034c6a385ff285634a2069c0d311722284460884b086e36cc303942a886f126414c8dc508f610da15ecd57057a11f46fd44378142126469f82991b81109e283973086c716bc2d585ad0b5234342608d00861b072c31942bd831638d46ab84811c7508ae21280a11a85080e35c812509c9062e4c8803881a70c34a134039886e355c01c84f3130600e496985ad26e61454069818b040639c47398e6d1b5611a468e8e55090e2102101ce092e7a2304425822b0406194473b422b9b6e347474042039c121ac401c89830b5616b411584691b66369c45e8d691b45062e069803913064dcc28a818b25a638242d585ad1b2e36546c78d910d6211a445e8d891ad23612069c03913064dcc28a818b1c1216ac2d480d31a4a365c6c78d91020e5cf43b9846911760af46c440d38072260c9b98203020e034c01c93730a2a38242d585a91b5636dc6d7973d0ee611a445d8da7057b236cba281d90b49034e4c1810700724dcc28a8e09057a39cc0698e6c857b00dc2d58459148e07640c28e8481a7260c01c93730a2a4b5c2eb92d31c1211a411580d31ca908ae2d58958840700e470485ab1a72351c4ac8d288317473c01cc4371c12062c10180391ab638ec71a850f1b02103c2348e2c8073080c01c89831c12142c2828e791cda36bc57388410fde028423285848407062c101855104560d8c23d82bd081f010ca844363840615440c5822b008639e423295091cad08ae10180391c1208ac20785e1116e0d8cb9e842708f63812213c9831cf239b423284271cad103e10180390062382430184ea86c7392423d8e508457364423d8d968407062c21b8e090b5616a46ad8e3b1c6a1dcc10188d90455) (ReplayFast.packedGroup 6 0x1f4322829b02ae5dec1658aff00e621547a44157802601f41a383a900e60a6c32286310612108c0ab8013029e0fca184c07315420c221a3d4b7007a593ca7589190f7d0c2614d8073212a01f4322801315fe24bc1fb8aab1412294c5b0414f97a6301c5398bea80fb51fc039829b034206bc1bc80810c8a004c2948423032e3d22039c013014201cc0d4807d0102004c00c814f117e0c2219fc53f092e29220a7c63d0c821a7c34e8073010201f400181a922a20a6c14c86c5029e0cb41c88b03067e0464a3f81850846004c00c85f106f21914263834703b2194c1ff414f834206bc03e808100260064054815113160c0c3d8895b004e02740a744c78026006431e86410be219143ca834713460f52184c69d0d3e01cc00181a922a21b1414d832d06f201f404082990c82191431e80130c6246c41c88b0308462ed4184833f8026006436285f1004e255c477902286670164595407385320a6c26391b10026469ca5b869d0d3e51fc25580030c8a01cc19f892f07ee5decb4c89df079e0ea415c89571ee20ca45048c0916c204ec0568f512a320cca19fc01300e60a6414d84c7236251fc3228f51067e2bfa263c01328fe0a6c322855d25d201cc7a884232d11121636285f0884751fc14c833d067f3dc48ea9274867b004c0504157802624bc3f3833c824b2c146038bd32a82300a05ec521017901860308156817b191435e8323220d01860928013033a069c4a48019085e02f403089ce824b191414b8125067e2c14603968906b224bcbbd83171c5e2f4a19fc855052e3d440928645052e010c09d827b00262c1455f8c071d7a08fc413855f0ab62f4c198828d0302480c2bd8af3084625220dacebd1d0656aa092c2970026049454787491eae2572092c645052e004c0ab80431d7a049448d905e82af215453a4125862e2842001c1250006148400981e7014300f405041258026000c28b8521024a107453a4125803200f401894eb12321efc01383191539000e39e81570fca04940018b54824b055c14d81b50d76049427a41b58c7a004c00c873d0c121b944d14157867e441c0da831902ad0cfe14c873d0abe06ac1bc807d010215540bb829b0c7a004c30486c112aa49440ab96571b06446c19f444f806250a219fc1af0032140449c83e5117e12120dac63d0026006439e86090fb2268c19f86bf2072595a0abc2990e7a157c0d58379035e01f4040855502ee0a6c8d880130f521edc29b8a9f0a662d5419283c90a0213d40df8be3089e3dc40cb41258e7a4ed418c829b053228449538549068d021eb2b8d27053a2a8c0ab40038c8a1824a4286c10d7a1a0426381b505360c7c190899109fe00ec0438003201a11c47ff4087a1a63ed49e4918f2d8d000e043850300063b12043d0e108e242e2001c4070a0642fc84090450c020b44092800328de1d3c830837f010e58b2281cd450a0e11c47de44ff9ffa42847d68c81215106d6263829d28fe06d2263c6450c120a5c340925104fe06d4b05800b1c1d09fe4fa827f0ab506d611484c70e7a13fc19197650d761824a4286c1045218f40098a11036a01f40408473034214060188f06836b1a0433f829d036a5c8412b965689ff1cf430486c10452360c2638a1102b2056c310847289eb004c00c89f90fb2441c009873d0c1229441e9899101863d42184c309215913ce3ee96528493033c12444eba1ba11a486544e5a012437487390672156000c84344df853e0a9c02e8c1c89bb4a645258d050fb9000600092dc893f00049674499800256ea247c001276d121e00088f288fb00044004463800220e210dc0010435116600087fa886f000449b4433800223da218c00111e910b600088f082db5c9c37c816c884f3ef428690e682db5c9c376839f073900ee01d816d1ffd00ee01d80371f5d109621290d9228e439a212c425216e11d485d442588e218ea209c9f50ab1103e129855887f70a7c70c82a686c7467484a42bd8fb2485a115d00521063ed45ea8c53240d080e5a98ddb2da506f67748b5c835b0dd469b419f8972299a0c5c1bd1f9228b465d8acb128629dc472821727ad05fe67c8ad5174232d460187c902cb28ec10b8980826b4e7467c8ba10b42337a069c5171c25024659583d480ef1ac44f484e0807345bc8b48d611fa9007630489450be1003e0fb83fa800b1dcc6044001930600040cf80390c12188c39e86470026006415e800f000a1d8498a80c2800b00040cf80390c12188c39e86470d3a1a7c00980190b5616a41b185372e9a0cfa000c001057a00e4002801d1a1638aa00ec001000a00e400e80770642361203bc001000a368c724850d1a89007600080051c9200040028e1f1c9a04d46d1801d1b0a143463c401d8002001401c801d0a2e0af46b8817f08c6103c720401d800200146d1822b1c890016048897d026a062c4bf896f0bf600744b882bd0072034c4b38a7f034a261408c818f00ee5b94076800481a710cc4c280d3294235641014091835a05940488dfb1bee08ae27f8d44835b05940488135057a00e42d785ab0b5a36cc6d58daf086613fc6b980430a42333c52a8cdb19ba10c42478c9482cb04d4036801d02c9069628b8a6a8123007409a806d031638d40488e3302cb16d41514091831638dc09a8d9f0bf6007470e80890072062c6c085211c6e04d46cf8d1d1082)) (q (ReplayFast.packedGroup 6 0x74e198835307ee0df20bcc35307ee0cc41be817902c20d4c18d83312ee505e600281790662094c0e98be90ab9094e0028353054e004cabf820882f319fc198800500260d4c19981790ab60d9c7f781d304a60fec36f43338026006437386fb138905e633d868106621ecc3d587b7000a0d4c1a383672b8a0ccc1a882bb267a4c5435182a7221e05e40e9844086cf1a043d987ab06a6001426f435186a6001419886a3054e2e6420743478636575426f43338bb21b9c2094331800a004c00c835301650c9e0b5955682fb0a340be4309963a2c4458a430783720aac4b042b1800a0a8a13fd449078e323a114c0050d4506ae056861a833342fc8e990b4829717dc00341098c0a1ac4bac85631222245c45b884b13fe138a05ed0951d8e3ed485b814b21a5021e04380bd0046012414e40878112200c08481ab0922021c93a41098f5654dc01180bd009231fc3d9810903322c1c584834506520c9cadf89be833331fc0cc87ab2a6e008c05e8049289e28845ef960a835702240df4199804602f402480890c3e06640df824d01be523c05d80d98172307ca7080d883331a2c0a1c0dd13b904b64ae87bc810f004c4cb8089010e182c01180490c3e4b4ca5a95e3150602240df860b002658a401180491fc24b4c42a94b52dfe578c38f808913b24bd420686ab0efa13f48dd40bd8026265a044c0130986265c7f08089138e29d487390bf2bfe1d12044d6290c1646e2043c491037d01ce2a5957280c3224421b405ba91a016c199403b8f9e186a015c059095100763848761166d00160158a75011200140308087003a00ac0398b01007501ce3d5869d0cfe1a9a030d00d000a11ec804401d811201cc0308087000a1904322863d0026006434780bd0c0e52444228901025a3b248738fb92132052c86e89550e1a1db43ec801d0c9219b2096c061000a11ec213936e817b06648044061810e01cc0308142811300ac2128087000a18f400980190d3e1a7400e80890332001404380bd0c7a004c00c869d0d3e00740448d4508f6109a044ca9721ce196c23290cc810f001401580130112021c3be8a972012439c16890ab1eae5b146a24087800a00ac32086450c7a04b4114869d1a8a5b1426480610356021a114c02b0849087687782c720d904b60cc800481130014044812d033311ec806412d81124022078d16f10da4602044c00526de022401596c481130224002847b21d200ac03081ab000a022423286410c8a18f4238847f26de13f4282855f0fca0cc40788f7706ce1a7404340f1805601840d586410c8a18f400980430d4e1a74a84808722d10226873800521de142c9b740878026006428c812d010e157a002c02b000a29d2043c7e501e100ee01d831f220d00ee320864512aa01cc1148b5524a22a7c3f2827f010d00160cc8005005601cc32086450d1e42ec7ff90bf1d8a180401d82b112aa087485c8089211d0ac6009816d0185087685d821d03ca0c7c850403b9ffe180409d803b04ea211c48190c10ee6483c2e882b0843b3ffc09d8955062a080c85e4199800a04ec01580730c82191400987170d92030c85d8fff217e3b140ec816d0c02066414b908f031e50ac04488492172207c4aa96c50289066685d91d508d242d2002c02b0026066400287170d923ebc021891a833300ac7ff4005805601cc009801903320cc410e8061053a0c8485290bf053a0c1c85d8481000a3d8a183c68f063a42ec762878d005e11a41588d5f216908760158fae833300ac039864521763ebc85f8ec500c206ac300802f053a15742af82750642149c27e85191082211c86090b9116e240c9fd975921020c5c8504157a25a44cc895901b015300dc054414f8ab620d42aa40f192f62d344bc8a830a6615ba03ed02d01523f5a015c07d00561a7434f92f509fa4b4c42a8073232a2644320863d01e23efc33e8f91029e12047de414f8c0a09d44238903002600643478f030ee60ac42958649090a3bda078c07d13224bd427e92d310aa01cc8ca801f01e2403c7a181e318a6561487140f181e2401c78481e3201a1dcc2fe8d4a81e302a479d848121c102a65488849103e210445b8d0f19a6163c8fe407d80fa0cc400f899123964b4c006885521d23ee486e90e720121b1c4ac856108a501f600f899125ea13f4969877d10aa19148748fb920122a4442088b721ba0484358893b09c20614a8a402b80264b4c039807d10aa4b4c97a801f1322472c005800d00560e3454f801300324294320863d015203c43f2890b08c102a642a92d325ea007c4c891cb00160034015838d153e004c00c90a50c8a18c405487e504ba263c2e493e70d4a0874b0784411ee2275c1d4814e8153004ca198aa108c226c4926835116c100ae1c68a9f0026006485280730c82191431e867f066247b43f380a901e200ac961931502ae06647f88297280e0c1c67c858b182d0c1e5b38460833347b43f38331153e004c00c8353228a157424d920326f20c0cb968f710331055e25d8aa10afe165c60d402b978610349fb844b09da17c411386cd094e50242a2815728be00ac2cc835b1fe20a5ca038b6716c1055e62f8bbd1d860c44183849b1fe103c656e9315156e16642d18ae28153004c03ec0f10efa2afa039c073153e0a6414d801300fa02a492b964f2a0e11ca03ec01301420a6c0ab8003065a) (q (ReplayFast.packedGroup 6 0x10f401a84c30d09018689c83511f5900d61c5800925ae17549b98541087a039c00a845329f2175c02291cf149a2cac12886df0b9248cc2114033809a00e48704009809a00e401a80090065013e20792f480673e0c23b91791ad211ac8b540098012147c27e803500722644030804f1e363e6c019847708d640c46b4807c80c33e3c23b846b230a35a48b9404f81523ef201ac04d007226447c39035231a461c00486b109fa147c7f38121006a149c27082ed118100d60908407206a00d4131828108a6415c775804f1522210445b8e590fda334c83e808b0ac2110c8b6404d8a621454117403980724f7c06a80611ad2264403b845326aa175c2ee85d500be10ec29c8541009a023668886c680c300e49ef80d500be4d542ee899100ee114c2eb85d5087614e42a0804d21aa120479c404d81be017c020843915d626ac63e81cf11663f848a9403980ee00e49b98009082e175420c800b087a14c4078403993220134807804d2012013403b80391ad2401201cc04d00ee401401c804525ae1754030840f021e125c24a800e80c3145401c804d200e4b5c2f9851f08d23acc7ca8c5d2031013601c92d70baa0114207851f0a2a13f403b899100c2043c24b8495009a003ea7094f9001e2c1c119948d0b8e10f42698a870a8a097a026c9910a3e0234026832a811b264428f832c809b264403b84fd0a2a147c207803925ae01846b485f309d6013404680a91f5a0b44bac8109122e3a944258278811b35a496b85f31f7e04842348f7b22510136203835305f2098c27e842102ae3efc776916f1cf6462c89d8121006e192c16894411ea609d40c6818703ba21048e181ef0d6a013422c847d11c621bc2de833b1e22416414083410a822f5a026c04d011a09c20f7c8b7080e20fc27086190a4e0a0482c4157880e098c35881571f5a3b4489291371c52048468e864b0a362104423883f0ee21dbc45b89030c26185427084871192510465186e082af0b4490e8917109609e44968eaa80c307bc7ed917b1cbe3b8c8ba91770ee6347413e8849108e2114886881f1206220c480920f06ce14ac2e887010d5e1c94879831102ae0b440f2951b077e05143488061041d07be45892d70bae17cc053842103de0b4c7df91831dce0484a49911104ee3d4c42081e5116e44cc18883011ece288c8b3856124650b4e21080a725ae17cc0f788b10ee6343a0f7c8b11dca46047ee82770a361ac40908f531082211c3ba9441046e22dc4818cd309c21b840dd8ca32ce607ba094c8cd0861043e1c581be8073145403b803901e303c423484811ed635a47ba40f19efe45d42368d6922d100e64c88421081e04a42fa851f232a13f403b840701e200e42a08281021e11b41ff8263241a2104424884b103e0b4c30c84131ad23b948c08fdd23fa013c0908dd28827098c2038fd51dbe45bc28d86b10cbe20f2169d0531ad24142087c407232a3ddc7488eff1f123c5c7918d691a3a04841318959009e111c7b640f188d21204078810f01523c4c6b48f14821f3df46b48f7281e33bf46b48efa80732644210840f025217d428f919509fa01dc087846d01e20ffc01c8ee51ad23b7a01cc6b109fa0b4c2d9871f04c611b4203851f0a2a10d442088b70072149c1408d0f0cbe20fc2ae8619030a07047d043ffa05e35a48154039807213846b481211fb9043e2fa91951d223bfc7c48f170242146c358866b288227a4042d3f3030a021203bc3ff081e043c03b966d0b7503564f2854508a501de06a841307fe147c27e89910882149c23c84751e2e3bfc7c48121006e01da232c0a91e11117e1268a388883035425584530221043e06a83ff095615041c5844101be043c229d3550baa521a220c3ff0a820a04207854f13ca0a8206ac41307fe147c4c8804525ae1754a7c8475088215041c59487094a0354073948d03b22cac80490e91f721e347cb444189560ffc20786a308ea4b5c2ea85dd0bae01144c8845f0b76213ca7c869700be2bac63e90cc88471eac8ee412b8fca04aa209c3ff0a2a11d486e440f8c16188c8e5838d0016150ca0443ffa6e6105c20c80090baa002c21e853108f23cea1f9c991230a45fc1f984fd0a2a147c8bc80a91fbd0fce20b841900121754005948b22f10e461848aff129603f4566849a871b001432343678bfa1b5436b87730d6245d21a8d01d015244d21a3cfad0eea1dda139d03f120901767f789ee80b7016c20e909e80b71b3c02d909f1f564f7c5478515212e01740c2893b1ff5021666184e080bb0104a3f829f00ba021408593df0a2a4d542ee85f309fa016c84f829f00ba28e40428013151e3eac5b08a8104e6211c4818a9301525a9488a876d138d016e7d5832d020e016c969957f030a4dcc27e92d70bba17cc02080310342153ca148027037e2cac08c8493288240548088469202d0cce31182b88663020c00c85d50bbe1cea15cc0050ae1094ea2a810c83a7500c19541798e8e5f2a014c35307ee0cc4b44800503a60d4c0bc83332a96004c0148ca7058a495c1a89649059a094c15c800d010a00141a34351800a0d4c0e98ca724ae004cb2782a6868f0d4c15342c5a1de1c9c8754029800a074c1a981790666552c009829f054e0a34a0c80852c9e52dc014804105720b1450e9259143e144444b433383a605e41a983c71519094e834872720d9) (ReplayFast.packedGroup 6 0x23c045848e805f00fc76390d7200a347442187f31092201c42087ef0bf600bc131806109aa37bc86182af09ce100c31c8f0d1c3620fc24587210e4a19d4325864f093d0186030808521b6148428e80931f6902160308085200a025428f8a911f69025603084fd16f10216423890321a6401404280931f6a435423983832eb25cbc85340858c0a00fc763802f108e240c424881f108222dc86986b100c213f428f8fb51c1a4352030d0d3007e3b1c03090db0d6240140178605010a3ed40908509012a21044248847116e207c4818a2302925a942c790d4812b02147da900500c22a4486d4085807e3b1c802808521ae347404290d700c2436c869803f1d8e212444d91cf1d6a42da042d0d300c2436c42a90b70a0a21545bc406180c23ed406a8523216d018601f8ec7200a00bc03090950276063c05e92f521ae264c42488071aee0024861406180c2434c01f8ec706423ed40168507024242dc30692f5063e107c18a90d71e7202545039083200a3a3c1348f5b0bf62104424946f10160dfc1c380b721921aa469a8009287901860308fb50a462de2030d0d3024200fc763802d00c242540c78147103620744028847010a435c68e9004810b00fc19980851d8d018686980a9216e018497a90d680c302a485b90050c1a0c5484186b9007e3b1c68e85fb1082561445b809525aa43547b390c8807f01845bc8061216e03ac0d9803f1f6a13f428890db0e7e156c0759005007e3ed401b829b21ae018485b892710821fbc28390d3052a412429385312436430a030c0412e660104a90803f083a0182075c0eb28fe03ac20e90db200a181401f8fb5212a010486b89930e4e211c48186e12a42434a01fc03f01e2436c3a190b701fe142c86a40ff8e862de2078c78501d7035485b40e783360bea06ac4110849021e0438fb48153351480240959e72078418f90a68127434c85b8c812009021e802813b2dc62b02042cd77218501f6231885f05c901de0418013072101d6297842122950196312838c80af001431282b900ea0a5c590862500ae0ae403a8297045a087c03b40578c4a015c15c829700ea3eac38f80651ff6427c01b8c5304ee2104423886512061b8484b85350262060c19783450e1d01d614b86251ff60ae442a909f211e3514285909880af067403a862505320a5c7d58057000a05d40c2822d043e01dc38f8ec11ff6425c84f802d0c0a278a03bc3290c8e52943058ba92a1e04b203ac299052e015c112821f02ea2e44002817701060ca443884f725f2153c268836280af189415c404f8bbe175c1c6401d8ed621a2008c0050c16105c027854d009e18fc2698087037e182c4338011001a002c02b843d2fd21d0439a801c80af5cd4027c0570c164b4c20d841710ce00343a3800513222f3c26984cd00ea13f46b7804e80eb0e342ef830d0c66115c113879080af182c9aa96e0809f013c28e92f4809f3d0c97a88550a2a3bd479d84651e79013679a947f1e7e3c247a082951e4210747a18f3d009a3cb4359804f0e863bd2027cd31152101367a08f0906a60be41898ef5152221048e19663108e240c3f780371aa601d42d886930d221c8490d816f26e221bc2438f3d0d5e483a022ccad09622b2a01cc229008a00e42dd40458072213c00497550f6e020c00a8045002a14540048039109e58dcbaa87b70f561ecc026851d1b610136a3f91cb00ae00342bb8b36808b4fa4ac14039802a00242a0854f0a9a097401c80452cfa29e43e087ab2eaa5b04076804d196e335467d8b4519d63b6c8b1938b06b60fc4089816b0e0a4d844998215110e01b40168bbb248e409c97b8c48809b12bc66c8cd1167632b466b85a3252e0eec0b5870506b6222c9b08933042a23244e540458012011400a846f1ee22afc25e8c04808b258c56784af15ad00e628f8015001218cc3418460806b1e9c2e440158012029c02292d30f0a00543a193df25ae14542eb85dd009a00d401c8013020e58dc03d8c95009e213c12e8a79001e1cc434a90e4809f435427e804e80c34354027d0d321b640140548fb4806b270c9198107006a01ec0e7404d802a00e407f810525ae17744f887430012041c9ef8515006a175c91980b9135e04bc02281d909fa1e14969822b1a2e11d422e90d08073028400ac01509ad00d62bb85750f660264baa89b0802b00540228785009100ce05c89bb1655005602280c1012a024c0d880150066542a00ad2d30066002463a8095012606c400a965f06d636b200ac093012e005429392d30542002496b85d505264bec26985bb11a246ca019c0c300664dcc96982a103fa07dc50a801703fe006402285150a822e0cb2f8b5f06822cac09c8a3101d500ce0618251003201143c292d3239e4b5c1508a4b1a0a176440b82c30655003e007858d0829003e1598cf28013002496b85d529f217749b98045001e017c22980d5020a03fc4d58b1e801f264401c804f006a003c80686a307e61a5c2dd400f806a00cc00492d70baa17cc9b984fd008a013c8e7804d0072264421c810f092e12540078061231a3efc89f81e500ed0186030807d01ce02147cd81e52069039e75681e51dd50216030807d0d6200bc5578d0f10820d1c1de88b702420214a20407d80fa3e6c7568347070101f6ac2903518ba3ada03bd03d2b0a3efa01ac00925ae17549b985410716))))) (q (q (q (ReplayFast.packedGroup 6 0xc304821f2dc1082610f829c803b00744c880c314e9007615c85e50e7a013c1998609066205b452589551e6600744ed855c803b1cf415c816d0c3e013c1988209065a0ccc4c886df04a248cc3bd84a9003a1f9416943318a4205641ce88fe865b08b48d187151a09000e15c862500050cae00995db18fe1bf2193c08300262bfc33380fc862725e42a284fa8007000c14e430f80da442a183c825119224740edc2c1268201440ed43018f8e165c26742fb85561124aa381b907621e4ca1a41db8f920f5c3978ca302261c142fb8e1b0c2e1b4447c87f30fde20fc0ed88fb0cea10da178cc350042311a138c3c704e10bb62ae800929b50ba63ad875914263302100c159049605cc100808114090b6e39f80488137026c05184a883172fc43fa817f2d72062c7f68b8e81d7020c07542d5835e27345444199833215f210fc579043e008c12e42d3899a14ea12ec0c30d0a005cb27411982325b9210fc0230b76097400f41998e8a06620a7d1b1029e4d241a785570ab6087c1bd414f8f521c440a742d18b4202acabe418d8b360632161c7c3046e1d8a160c2411f3e4c920f7c1ef252d0afe4478131102a4ff2159ccb907762e92157d71f0416302467c8243002633f4ad78c4c854b33e41ad8ea3022a296a09cc305027107364f981cd1645075e73a81d6853733ec1ad8cb6852f19ccb5842798106004c58d8c3b06b63152099c3c72f020c0cae2828f23421d9c0994277822a008213ac5a3147d09ce1ad816911a6046c494947d16d64712138d285011e1dea137cc89222e449c22d911c83ff0f34933824f03960e14047820483f304ec1d486de83eb2644ba141f3879e499a0f7c1f3266d059e137879b064d030600b8cb4811f058404781590ab6030439f81ff067202e417d804881830564047804301821c541b28e42811f05840ff833903ea023c0f780b910fe37f2047cd2702b207fc93281f5062607e46a8816d02760d4c38a816720be2c140478bea83f3010c18981ff067207d40fc89fd046626d429c809723b64bec2668015084909a651881be84cb16ec00f421d8232469c0c2944081e3087480740eb802e030a012c0250e8e013c0758ecd059609a40f340eb81d62f3c14b942481d70a5c4cb919106421d1c02780251d9a079a012c2970e8e03ac01282db05e103ae82f8747294a09a40f392d304ca03ac5568315181213f42728a990ef2393a012d05f2a8a0d4c3188747095605b45b08271004a2fe44fd80f0804b293c11d879f004a19cc5e5427182da2d843a3863106a6308caa28bf7047627ec9d640f182da2d84255872d0f961e7c4908a4f12121a6c33980f1178d09a6190878f04cb1e34604425f86e613ca12ec02309a508be16a87b482e705cc1f041ef843e07ba115c3690661085611691588427084c384420f84d60afa0fec3e7136507de18187b881df08e407741ef845a176a0f2c653054907865c08ad083bb0eac5f041ad86060d220cfc727143d04562dc81dd002607840ee819f03ca16e442780df035a12ac0e5824d03de11340fe97550f6613bc0fb807b022907f60d685b9109e12ac0ee80df03de11340e58b9f049a07941f481fd0eba46d427780790bca07da0fec1dd00262eb20f7d1dd0f664cf20f2c1dd035a16e442784ab03ca072c0b681ef2eaa22cc22681fd14de167452a41fd849a0fa404181fd0aad07de7a281f683fb2e7c06f817b135607da0f7c5b9035a07740f281cb01061ecc98a81ef09e2155a0fbc24d134a5d7a0f7c24d109e037c4f38b9e83cb077400985b903c3166462741dd835a16e442784ab0b7607740f085910c6d07863ae867f27ee485422580190dc62a9435141dd8976165c56d41b1a90e0a0414e41ad897612e42bf8ad3002633ba0cecf8b13ee3d7a0cdcc632d61063653b8943042e296447241878b2e58e20c1c3bd047a166c3328bbf0f3a4bba0abc3b7158500e600f803927bd052e00892f50072007a0a4c4ab109e5d542dd41478cc61f1209ec03d2622113c00a813d028e29ec083801e828f434409ec107002a5a8c00f4131819e09143e9885900ce221c318924705820a8a096c4d1025904be0df884f003d04b68ce801e8253134c00f410f800a0a9a084c34305d208ca082c7110c861e5a07fd24710ee0c1a078d2650966134a075c73d2ec903565fb8013157902f67378bb0816f1d04139873510a102a63e98f46812b1bb418781ac81271f3c3e58bf6811f088c3e48c0881171aa4221849d15c9021e2558038810b153c030c7372a0d017e00a91cf03cd00fe1328a90805f18241c6402b80be00aa016c673019e1ffc9b482e4803f00fc00f90db005a0a9c002873d0c125b82016c08f010e007c86d80610a2e023c7da90d5062a0c7c84190a7023e079497a90051f6a018401f90d7054217ec2da80851ea5007e045808f1f6a401454888430fe621043f7860521aa143c01f8ec7005a018426a8def0126430c00f90d7005e052ca9a944b1e1a386c35786ad0e4a2dfc3388128803f007c03040938012022a047c08f00c200fc15382a106420c4c2da90db21061acc017408f807e001404790db0e7a182419096e0811f2154045d0b721aa142c5bc40859f6a435c80285fb04c600fc76390c300a2100c016806109aa37bc68e84e7175e21044248843047e04f40c387ef100e1fcc3f6848b0196) (ReplayFast.packedGroup 6 0x47540cc40db81b613f42838b3121c1036e0a2881d108e528480640c580ba031485783c72506066206cc0bb02024a04126805d004e41ac06290bf215e53848738745221e578c9918033172103160b6800b0956004c0d140bd822e128c0ae8a5b06aa0ee468c85c10cce320a05bc00b0956004c0b69281213a045c010815d297902a60138048814b093400580271a79028e041800b15ea12ac0098bf1138e0e6487e91eb0fea48f40cd8cb4812f009c04b82a118fe24143a386ed004e004c3aa82e8812f31fc376826b012e1d1c1748904812f017401380ed012e13f42a182810379025e00580830179024e486890f11d62244a9e932d196902360ee86711d363c9a044c079011209043c44089852e2e1cb58407997ea332461c93311915017602e80271322012202ec0110111015e3e9809317f1002e02b805d004e130c0058079009e2724bcc927480bb0174044c027054d01e6013801100ba0a9a02bc71f00ba002c26180271392036c62d80571ea22a3c7fd8ec12122004458540578016130c01389c90fc25c7c02b805d00f249d400882a680f3020c5b382310e22374202ec00b004e01244c88a7480af002c12d80272d79002e080825b004e004c04680a30112002c8c893230c4a0a2415b8057009e00bc36d4057abc602da005c08d004e0a740518089004e0234af1971f0c4a015c005804301760a4c02e87e10c860414462903f0ec2075c1ea8ed680bb028c312805700160a4c021802f2a9e028c312802f00ae002c14980bb0086022404681012e3e178cba18b210792075a02bc0a30c4a130cb908027011a135c12d971f010603b402e85f30bae190c3048ecd00f2513c58f829300ae0d14194812709fa0e5c041968880f3017405186090c4a0234080825b01b1017605186250112009c04695e30202096cb8f84c30956004cb7087e100f202e460f8a2129c228040e281c900ba1e8a03cc6250c62029c04180131cea513c58f80c50426025c4de903f0ec209841ea905f180a2d842f4807900ce2f340a38bc48147009c153808d8202096cb8f84c3004e020c07680490006342c150826b2e42023419080a305120c7c54c81bd09fa080c2ad86bf040e549c4d596a08147009c02483210b8a0234261800305425c84685810104b6004c07681bd09fa080c0f0868d0655023601382da80cb182c032407f9b6a222c48e811a80f710bc0da405f89624f32013c103004e08bc011808d06ea285c1798cc100be3cac3eb84de80bf08bc046802306ea330416e8b8b004e01ec03f81070206042c255808300be0ea449c8a9501460f544eb81cd1ee2151c2a1853518224f7c26440a380fe008c046837505ba2e2c03d805f1272041c08583c70ffa041c9ef8a7480bf01ec03f8107021624c4011808d06ea08bc083802719820e945c58261215e3cc402f847f2141027e041801319f632dc52d8b44811b02340138107020612ac0418013013e0db414a83611ee20bbc6028b0517d627845e4409f8026027c0468027045e041c2558023010642747b882c5180a309458683e317b22fe49f5824117960a5c26290e6813f009c0838f71004e5f3c92e816d011a12ac0418013180a028c4e9809f17925a24b50915a811b009c117810700da020c316925d011a0d4c1b08f71014a02a43c785410752057a054c107004e3dc4316816d045e01fc081810b010610645ce96c517fd02960838027011a3dc40418013180a0d841a984ab00da02a40bd408d804e041cb5a862d18fe08bc08380a5037e1f6c82a845101190296316816d24ba041cb2380a50f5a29d4041855f05da0c9c84c40a5820e591c01182dd004e01ec03f8103039e2a54052802305ba01fc0aa417b8c5a028e92e8bea813f009c4f995a080f32f1c5f98bed106e2f72013c027013e01e48e784c30d5210a204fc10b020601fc01384c30d521714136807b0106004c3fc89af139a14d4a5f809f09f6548c361409f84da4cbc73487b30cb2095415d4079804e130c354807f04da01ec64a826d00fe01ec013810708be130c354820f001e1b1a013c26d00f601fc03c80a30886196c63e810304da01fc03d802702162b940bd87f911ae15dc3d3826e80f306fc13681070206042c03c822513e61114004927480f3004c04f97eb037e09b4011911f00f6004c04f97eb04da01fc03c87b31d1a083c08380830abe085420686c6842b09b403d807f020e042c0b08a38813f2a5403c81bf045e01ec081810b0046020c00494f90a7218bc846852512d6122414f407984da08bc03d807f0206042c011808300261fe44d7809f139a14d4591855d0912285c66097eb1cd201e429e8b2e841f08bc085878f07924a0c107895b1f9a08543c387db037d083e117878f079231fc13681030216008c00991912a960a2c14a820f0fb62acc5b6860f239e0ca2107c023045e41545d88c7f00fe042c04180132fd615740048dcb041d09be11781030046020c3d887b305ea0a5474b422f883a19320a4c7391449026655480ad22462e3a01acc25161e0e6c5ed402595fa02647a4401d844e088401a857680071cf44c883330572013c30f801d0026008c00182d306420db418a80252eaa10149f0914316ae007c0a496c114f259f43d383a3045e09ba012c01d00260b4c001802485a7007415c80232de9000e39e8002803b1cf400e8003863e)) (q (ReplayFast.packedGroup 6 0x53465680751961006e1be8353003605641e984dc8037000461a837d01062aa400d84ab097a0af465b401b86fa020c04c8b8f155202340008c3518c22904522838f07b601cc65a82570fb6153c2a491ef1962167c0b780b7091e03240688077195a45543458811101e2b440cb88c910564c4c00d8c8719661d7c0ea8576816f06ec0dc8cb3190e0f2451e4077842e032c06691cd03da04fc26c81eb2ce60a0a039cc6119722904522837d01062aa41c787cd0b3255cc03984f911ce085c06580cd239a232491081ed027e04848f7828300ed028e00288ca813f0df4041809f155100061be80831552033c00080c102da027e1239189060202bc5f54001813e32dc002837d01062aa40678cb9171e00043ec81970126028c4518a8b015213e42c18595196616dc8f740a9895649f454240a386fa020c65c8aa9013e32dc0cb8093011a001409580a3196602966568045275e4bf402f40a3813e32dc002812b195a00041be8083032e208c0fa80c30792011493a8a1b00b900065c7837d01062aa4046809f196e00140678cb918c21c1c1ed91890f86028c65a812b195a19e40008cb30a9e47bc36985a1008a026424c80f9190e20343b481d5248e22bc1728cab055210fc1d3935f0a9213da051cb8f23120df40418aa9019e50c204fc37d0ce6027c06080a302da32cc1be80831552091c65c8c610e0e0f6c4ce918881470df40418aa9048e19cc51787f1231100063a881bb0001027e1be8083155202343398cb90f96033c43a81968003033c21b800110c60cd449f409786ae025c0cb83b707722dec0b69188812f0d5c5058a0d0f9e020c5548245030a0fbc96c888f042e032c06688eb1062205407b91cd03da025c9c38a8a812f005c2a78b7b23de04fc0f440939aca02ac54d408d847209145c74089acb2410418281390aaa145c3774079819e0344620403f8c0a00fa03bc545196101a69ef82a680bb321c64d835718b10126005801e806b045494f4027811e0fd2005c049006a002c255801300d2009c65091ea804f01740348089006a020c005804915ea009c63f84ab00ee33dc1758cb51742024c03c808d05e101e60418b4301ba2eac17a8f2918d901de02e8069011200d4041800b00922bd40138c7f095654f401088e710de56bc17880dd17560bd413d8cbc80bb01a40448049006a002c255801300f2017403b8b692ce2332c6468b9528ea112203cc069011200d4041800b00922bd41be8b39175656bc58b4077804e01e463f807701ba0bd414582b504da1bdc1e4878e80ef022402480350016020c2ae957b00ed01a60348089812e009a03cc027012e009c63f9323006a020c005804915ea12ac03480790112027cad782f0813f009c63f93230092002c65a800b009212ac1788013001600d4041804915ea07f444689090956023633997848113002c0098cf5009212ac04f407980d2009c63f9323009200d400584ab0106004c03c827901fa26245b4805d2ce22e5417d8c8c80bb004c02e8cc480f301a40138c7f2646012401a800b010601e41848989011a022461c8b1906b63142046cb13185a0d6c618408989561f4451a844916dd01e603480350106002c0248af52b5e2ce2034c049001612ac04196891a9d017604180131a260d6c5a84049aa8a009e01a801300920db43cc83a900ba009c6028b61247a020c1578b0e804f0174024836d0f320ea401382592eea082c1298935006a020c0348079011a2bec5ba8b8d04860222046c03504b2082cbba807906da48ec3e08449159a30ca044c6730556009c2558ebb20ba063c7d28f61064618c434b407980262f0462b82fb195101a62558083002601a40448af700f22cb2044c4ab0026090c0448b890ea64d12044c027095602d43359519213a04ec49240798796250c472882b0b36550c166888080d312ac041818315d2090c034879d030d01a62558fe9121a23ac005824329de506c5df405d8092009c12c97750416094c02e8069001633e2034c035001612ac0098b730b462a5a02ec00b1805012605180358016009c255801300ba0294034803502da128c08b83751756012468c831f0736296c0ae8bd0806b05b402e8027011a01741b0837500f20294034824d0016009c25580830026094c044905f022e198c01a40a586da0172034c16d00ba0934138806880f30f1c02e81c9004e058c2c38315015101a602e824d0016009c255808300d2094c1ba804906c2000c18f82a120be09ec092406980f2009c3ab80df291e501c5f180e500d226aa03cc00b004e050c03c4089802602946024079849a009c0098253016e30140448078816f017401380a5a0be023618f8048811301741a9800b004e12ac041837500920d84367831f006a04743d28597011901e600584ab0106004c03c8089194a0ee4701407980f2331202ec083016e05b4005928100ba029405d80b9017a031470890e6818b02dc940808300ba029405d80b9017a009caf18dd1017202ec01389bb160e288449240bd80263014041816d094602f42e094630cc616fa05ec66321090176126802700ba058c1e3810d1ee1017694080b702da002c2558013017602e406c80c5017a03649408083016e002c013805d124a058451089ad07fa2c1a02ec05d217e031413680b901760404041816d049a076437a830b102e26d406d8fbd134e) (q (ReplayFast.packedGroup 6 0x23a404f881300da03dc4a38bc8817b00149f692c8816f025c03b8055000205446234097812601dc451800100aa05d40098353019e025c00d80b7048a28ec05e806d01021ffc40988e9111a0fbc1d480c1049614a410040c1a70e2e8205ec09300ee228c04b801b019e0d4c009807500aa00040ba80b71476594c5d0809f2ce102de4518cb5048e170c474881301f603e403696531ac9025e00d8093019e01dc451800100aa05d41a980b7196a091c2e188e9102603ec07c806d2ca6025a05bc09300ee000402a807506a6363404f806d11aa204c47493871805027e0ba965312e62fc4aa496a0812701dc009800115962b5402e8abf2ce228d41dc83b715922b6c36c8ab480ef000402a8175000a004c1a980170fca04ac03b80990126027c5658ad9156a2b3c3e7823b076e035c33c83ef110e491c07f82e7159209ec0d6409f802e001404680cf002e004c3518ca717d212ac9a4866f1ade09ec07c936905cd024e0498ac4813300149644093986a312c5b88c41128e01743e783b701a24b6203bc055000221ac03b8151179101de002812b00aa004c5f58bfd180e01743e78beb002e02346b7805f26b220341d48bf1115e208cab64055800a004c000832f06a6024c58b809915962ccc11f8077025632b4022805517d501de04c8cb900262b2c000809300ee2c5a04cc00101262c5c009805d15de02644518b39013e092204cc01315de091402e800101262c5c002832f06a604ac07a968900ab19e4067800500261a3c0579393101a491c457893f05ca123413d80550c3a0a1415491c311f20a8c12e8ac71c364962049c0052a9501d603a8005013204ac59c88a300020d4c6068b170026024c577805d049201d4009809315de027e0579688813301d4009809315de01740008353181a2c5c8d8827b000a03d497b931710c210fc4758815270e505459c80a70a8201a493a4093800201d41a98c0d162e46c413d801319722ccc04c857b0126135459c8541164a32b497b8861102a21744618acb047e011402f9317250e11ac233818f0a2502660098acb197200041a98c0d00ea2c5c002812b00ef2ce41ec8bea80eb00041a980050a92228c03b966d00262b2c6068c35019e152465a868f14ce01d45c780970b3213e204bcb8f002602b45654093959646c413d8a85195a4bdc43088eb2ae501de00286a300ba0d4c000868f14ce01d40028545099601740098bf1026a59c40bf4075a3620a3c0c0871b2406005cb2980810fba007c19f813704d10176007801d0106006c2dd401d801e2ce4255801d06b601741148ae080bb004ca1b401d801e12b400784ab04522292007c00f003a0d6c255805d04522d1202ec00f00ba007403a835b097a2ac203ac35b169200041a9801304b62eac5a28b170ce601d4593956906062cfcb448705077201dc9c581c92ec609fa03bc7cf06b60f5c1f78887085a1d441488b4080eb0d6c0098b4500022eac58b96d52d110076007805d0956000467f801d15b2004c5d58cfb162e12bc66b807519365b54603407581be004c67d866300022eac5a3824106a655a4181817d2d1246f41dc8a37288e3f8c678401d801e2d1c25584bd096201dc14d400f81060174007809315b1003e000805d0f9e005c04184ab001e2b6c55a83bb252e08ec2d188891226007403a8ad70cc61e042f6879d0e4e585200ec08309562b3c257822915ad003e00b83530132025c00b825702ea12ac00788352712153c0a787a90f56258c2a48281069a129c27b801c813312ac25e84b1174601d45cd4097802e2fc412287cf002e020c1a983ef111e20c440a80ef1ade07c4079813b061d024e67f8017174a12ac38584b119f601de66b80758fca47b202ec4ab00ba01d453c8aee80eb1f6c41a405d8fb612ac00d883500b901ce67782351809017625e9632803712ac114400186fa020c554800100360174255807315161f6c25e84b12d2e47b46334073895612fc25a96972dfa319a02ec073003600041be808315520e7c891807507520f2498c819700ba2a2c0b2882f0fb6587463384c1106901d6039837d00360e7c04180990002448c0cb80c3076e3d52039c01b00020df4039839f224501ce1be85990b3e2a2c2a791ee803700048c480732246168c1be8083155200048c4801b00ee033c03a8a8b04ae01cc8919297111e205441883bb06a6024c25580990e1634540799697036e01b400289a10fca2bb4158409386fa020c554800100e6448c3e48165032d01de6148c4a80eb0004039912307760df40418a57155101ce039837c80370df400d80738002020c55480171516065c1dc8a568037000400d969706fa020c55484bd0002006cb4b837d01062aa4039870b174901ce000837d0106026404b401b8002001434086a317d212ac545801b00e60d5c6d48b7a80e70acc3c18ba4803700143408be90d460df41a981bf01d2097c1128b03021d00061be8083155200641a98001186a006c8c48073196e00143408be9151601d45c781590496027c0b980c901a2097c0a692fb195a05c4072809b1512043a03accb7000a1a8c255818d17d501ce1be80831552006c8c48073171e01d465a8cb9032e024c33280eb1e8101d625f818317d501ce347801b000230d465c8c610e0e0df40418aa900320d4c060801702b2092c04f8247097e05cc064821901a2) (ReplayFast.packedGroup 6 0xcf41fb800d0026006414c86a3016612ac10083a9009d014e071812e809f01546bf404180560104017837900a9010600980a1005e06bc006812f0cfe00bc00980190082013c040895308de026c02d89b900a6124c7a54053895208cc4a98bef0885013e0d4802e808300bc4a980410362177c0278225045a2c0a027c0e507c901060178013003205dc2a282d527be022c7a5402f800a00bc0278013000a55fc0308040809f004c002800d1679010602a8f508057001401740098e864f7c043801f001a004c15681bf26aa17540048041005e0064027802b09523fdca838227045a038c5188041001a004c00c8088809f4f7c043801f001a06fc9aa85d70026006404e849308ae013c0d081af15ca2a22027c01300c100be00687de805b2d8c7098408801b08a4260802d005e1f942a98053001a00f4027927480a700bc260802d03421f942a980170b8e004c5be9275013a013e22a9619009e1a82017c013000a52dc01684c10fca1a84abf961924e900b60098011010a4f7a011c7cf0c6a12dc0678c40803b076408c400f8106003c67a85bb003a1cca007c00f003b0edc602400f801e58740418ad7015a4d6496c8c4901a2007466a400fac3a33ec1f3800f04764c94445891d01062b5c056854f0a923384675859f0e0a2d6c49e872b193233f4367875f07921e2a00ec3e700ee020c56b961d003a085c011401d81062b5c00e883b280d008e2a78ce10b3e2604602401da87a12ac0d5400180ee0154000835300ca020c0ba89a9003a008c5e48c05157e2fac02b822b00ba00b41d4954f064a00bc1818305053e0a9cb4a8a89051a0204250402d848a033c15f83ee80470194041807700aa008c0ec802d197230d465b8acb0f9619cc067808d10e900b6011802d000201940ba801d010601dc02a835300ba58741158053185e428c5644053ac3a08ec1db83ef111a2424181832506520f2401782a700da4d0c56b8ac5243e2b6a011c02d000201940ba801d0106008c03b805506a601d4029805d2c3a01645d18ab5170a0c0c0d6832504f60f246c38665174d0166029801702da571464b82cf2ce1014e4a68b8e805b00040328175003a01dc02a837f00b2019c03a802d197232dc5c7805302da32ea016c07700ca0154041800102ea00741bf805900ce01d4155805d2ce201f43d7801700da2e8c55a8245005901f602e805506a62b5467a8131048a01b4016407596e2005c03a8c4680cf020c02a800106a6019c6248c35158a0174b0e934302ae01b48858c4680cf020c02a8067196e2b5c02e961d2145019e0418067159612f49b540678ce60aac1a9805d04764e4403388870c62491c14f827b05c5019603b800106a62c5cb4480970ce6019404884e902da027c02c807d00ba0d6c5938af126d659c45778b39001629e203ec32f16662e3c11b8c87055606e403e82f9071221ec43e88c910be0b8c690827b130e46c46518cb080fb0aac901817d196205ac05b8cad00fa033c565800b18fe5d54140843d0c560d2a03ec3dd00f902de1ee80d72332217c231409f812213a4000835307924ed4b014091812e01dcb4480650f962c5c33983dd004600041a9876d00a619940488b33190e55a418195c519622e3c5f8870502d6027c65987510b1e4bac219409fad12019438291011fc61354154852d118e215c74a4091812e199403b8065162e014c000805d06b60ee49a88b272b8a2bc2032cb17012e19cc65c8b4700ba0904032887309d1019665c805d012e2c5c0b68ba5076e199c9a8402380ee00041a987b10e961ecc0118b172d120194ab483030ebe07dc1a6834b09d208b413d80970cca024465c8b4700ba09041dc8296812f0154b1940918f861994048805d07721a641088296812319cc1ee8cb10e0a31c424f8cad0956129a032cb1707ba5a243a5805500020d4c04b8059016e0a6c1ad86730f96321c155805309d21d74659934d10fa21e442f843314c61c1413d91b11961008e3d8807700aa00041a9808302ea4d245bb801d04f601945e48c05157e2fac339805d032201b4011406580ee1ec40008b7711260d4c9ad80650632417a032c05500ee1d2c3d8800116ee02dc0ba801d1126027c1a9935b060a4d2474f81850f661e9cb558f7101e21c9cb0f829900ca29c4b4e8ea90d920244288904f0eba07041899006816f32e467d8c4b041a326a04fcf911f4a0b1c7de409796662d141068b2680b35a840b682ce80472fac88596532d2a363200ec07700aa00041a980972d120164005801d11fa241c031831704b638ba00ec0590016025cb448023013e09b4073801f28d60b2c00e832319721c9c8d6409f8046002c1a982dd003e039c00e82c924b232e4191819e80b3025cb44800106a6027ca0c94b7051a05f402c81ad062e4e5c82f409f80ee015404b968906a60a9c14e88fd009e0194483809f07ca26347b8409fad1208840fd892b146e1eec93a4097834e01dc02a808302b2056c0008353133606a4153829d0c62013c14683e51ee2025c5e48c0517d62ed4b50805d00cd025e4d48303074207441c9407786a6000414380550412552c000407580ea000414385b900aa2eac03b4093878e5e0203bd407025901d658b8c3500ba59c41d489db186a2dc41db8bc880ab00041a9807500aa01dc0498097016e02f461a805d017a30d400993872ce2)))) (q (q (ReplayFast.packedGroup 6 0x33ec0198cb70f9e00045d18027001a33845a2809702822d2c1118fab19d605a4637956924063264b3d831706360eb4378804721f2142c87f400f80022e8c019800f196d00ceb8f803300022e8c67d800d19c233d402b8b4502820d646378193193206e495883b11809015e0068ce119f600045d18cf5004e227c67e86d30f42062464c4033801a00cc67e8057113e157a02bc03319fa014e01381f28067009c9748cfb001a33843698001174633d411e81df0f4253ec37f855f19322ddc637400199f600cc00b800100ae014c027c04f19e9015e0068ce1002e33d40418ad70752331c03740018066005c013805719fa4d2c65b805d23d60ea40004057801a338467d8033002e33d40418ad70b2600041d48a2b253e1d4c65b83c319310006019800100a7009c642403399f6009c0068ce1168a05b467e86d30066025c1ac8c6f079a064c9338c051932504c67a403399f600346708027168a05b467e86d30ab6157c0299267196e0904a0880330e0e0ebc63795691931014e00680270abe05b467e8cfb075200cc01ad2e9196d00ce0068ce10da62d146da8241282222243cd89130b3a1bca013c03517460d4c0198cf506da32dc916888f11d600346708027168a1d34037403586a600cc67a836d001a33842ca806a80670dd467d8033001a338418f8035196e587402983d307925d0c5d18cef15f230142c48dd713022d140418ad680a700cc18f831119f600346708cfd0da6422c18e8fbf023e0d4c1d48035196e36d4445891d14ca29a46028053078e005c64c8b450ea60904ada8dbb00fe1c0c38086610cd24e8c17f4053806633ec0068ce119fa0d4c1d48035196e36d44448913111624740a48ba2806b00cc0068ce106de0f3c1e68b4500a633f2019c0350066499465b4033801a009c5a2837519f600cc67e803501622e8c4118cef19c2375c6024035806633f404a8034809f32dc13b806a806b0034013855e80670d4c0068ce1006633d42c9836d00d500ce019836d196d00ce0068ce10b3a009c5a2835304821f241f8888b110e22249238913009e09440198cfb1696174c4918ceb18de32641818181039218a4be8881704f60aa408480c905c23122019c027168a0d4c12087c907e2222c4378825004e2d141b28c6f02d20d4c39f8547238a33ac09d81d2804f0d4c1b78377196e33ec02b808315ae0914992888f11d60034670801719ea5564037400d80c600cc01a93d5180a009c5d18cfd077a016467a87c70066003401a8cef1652257c3cc8ad680c700cc0138ba3006a016467a837106de0d7cbe08cfb168a31bc1618cfc80670ea40068cef004e2e8c0dd8059176600d467a8065001600ac02482591f62029c78e803319f61bac031402780b2009c039c08300cd009e01a824f00e601d464c8dcf004e15a203ac16d00e60034677805919ea15fc67e8c0513820ecc89c407380b233d45a28243006a003467783a907a233f44e3858080df05b467e403580b200d4033c5bb025100d60068059196e00d45d18cf50faa01ca01ac0490056002c02c8cf5001a33bc126884f1f62253c05d80b9180a00d40e281c922be326478f9321189100d602c804900560934533800b1f6202e4006884f129e054c5ab83a90069019602c826500b2134a031c02b00c632dc8b2836d18921ba460283c505f63262031c08307ce4a7c75183a9075a0d4ca898c990aca580a02cc05919fa1f6c032967d00c50196005806395ae153467d806317465c7c65b80590a9e025c519888b123a23244128887168a08ec0068cef037658741eb84fd0a8233ac0b5811305824d0426d872f08b201bc06887f680b35c7c65b806317460034677858f00b1018eb8f8cb7002e2d14120800d19de02c467e854d012e28a46024059847626640f783bb08da19da006c059001a33f43ed85b6801b019c02c854119d60034032854d00c607fc65b4063968a33ec3e1816b07ce0d6c03181f9044501960338b4500ca013c65b40678a9e0162032d71f00b1018e67d87c3168a08fc5328a69196e025c42c888b11220c1a02cc00d19ea12ec076812880af003c5d1400d95ae002c02c8cb7001a33f453c805680b30964015800b00c63012006cad701062d14024802b0016299c120802f049a072c0b08bb7040a46fc60283a9136e29f401a800d11161534637882510de24741398cfa80af012467a875d24ba32dc02b83a911c2017408a806a80af497465b8035809200d467a4053974630143e186d31065013e5d1802f04821f243b683e722c60fbc447804904ea2b5a017c2410f921db41f3916307de223c41888eb174600bc0298ce1009e289c67a40538b4255f2027c3e70eda09043e4916307de222c48e88c9104a22445328a690a8233ac2a68cfb0536076a017c0a709562e8c056802f15ad00ce67a8ba3133e33f2017c111005700940058038804b002c212400d817600ca004c00d00560094a3f8008805700ac1fb8054801b0104015804f07ee0034009801900ae00bc02c80532225016601781590026016c0508f5080af00bc00980410056015c34783f701aa12ac027800d00320084553805382ea262c3ee80531511015e255802b07ee0154006802b005e0104123804f07ee01b4070802120ea1f34ab9840b01263a744748bed10263fd407d80cf178d0096009802529623d22027c02f0082) (ReplayFast.packedGroup 6 0x2154002401780320662002c033000a3b2c018801714e900ce7de90e7002a3d040f181e7029600d4019850f063e43ba019d00d07be00d40198fbc806b001484e900d054e00147658fbd031e000c8778c7b03821424025805121c2503486340058002087c7de90eb201a00dc69590eb1f7a001485f8427284d001680683df000a3ef420e802b002a43bc87381e71e82143c0f18033a40e0c448444005800200cc0d9821f000a29d2019cfbd28fe40340d9909d083a43bc162803f21c2145403440179092226c7de90bf002e00cc87580030bd643ba019c849113621043f78fbd08023b5428390e1034a034c21590c680633ef480690bf1a3a43ac00189eb21dd00660218018805f3b0401c8ec1239e016a016c0711e1a1d94453400d83420032013c08f004d002e00580668057002c030400d801a0b52014c00d1511009e005807a804b002c10e402380160fea010c00b2a0d006e005809c8033002ca844017801647a2009c00b0999003e00580c2801b0064005c02b0016044400a8024801300ac1fd4005805600f401880bf2afe002400b80668003006c010876d001a003c1f380550026000455f8c07048a4c94447800500462ee413a8b608047005c6a74005801a301c00783e700aa004c55f8245264a221c923888f11d61f240028b0529de300c3f2812b01322ff45e4802d0046031c97b80a72ae201b4600827b04a2072c1f682b0800300843b6800d001e0f9c02a800500261a3c1dc80270256062c00080291562295c5a1402986e6010408740278042003400783e700aa1f241dc83eb110e491c44788b5002604bc3f28099004e01e49d94027959e2b1465593af233210fc569932f15910086006800f07ce0154002801300421f940958099004e00a400d8d6f005a00bc56c8acf158a2ad43e780d7076e28cc11a888715a603fc41183c9159100be12280790c3603e43e78813174a2234b3f402d957e301c03c803a8053008401387e501320014095800d001e0f9c02a83d700262ee456d8c0919fe2e9c6268cd91b6a091405580790f9e19e4445888f110e4d6456f924910de491c07f84ab00da09ec19b8c9d13420a8c154836106e631cc5a481692a060bf410d40278fca0264002812b001a003c1f38055002602c456d8c0919fe336403c87cf015e12c430d4021801a003c1f38055000a1a8c25580271fa605b40108cf8804f0014007800d002600a41b98713004e33fa014c00d001e0f9c02a800500262a3c1538f2f157e0024ab84027854a2d22007c00f004e00a45c78013159602b465d85a317d6030c3358f868053003c0138beb005232d465d85970cd6439a014c00f004e004c5658029197600143f2812b013232b403c8c35008a2fac057866b01f202944068cb3248e00b442d91990552391c643402d87520b3c35b81c68053091c11f808d196a005c5994027aaf2004c0028b3c801f551400680131596028c61a87d9000a2fac0078029196a228c0548027049100a60098acb001e2ccc11f80a3000a04ac5f58013016235946568acb186a029402f8cb3101a208cba19247063246641488c86801f2fac009800f0162153c5c78d65195e030c2cf8f3c804f05b46b2400f814630d40068013159632d41ec8cb8801b0dd40029130800300340008a67000a0dd4059400d800200141208a7d111e20541dc8013001a2b640578a5700be33dc0958cd6801b0ee41208a7d1112215c006866b005200041f38055000a244c443924711162474464882511221f243b68185002654bc00787e50256094404c86dd0a821b2c111813b0ef6009c0ed840716fd003e1208a7d111e23ac3bf8c6d0e0e003a014c26304ce0b5a013ccd119264664622400f848229f444788eb0efe2224489866b077254bc00083e700aa28a442b888b123a21bc46488251122221c3e4876d07ae004c0978a5d14c22b5466f8ced18da076c057947d19d20b6413d933905521d2c17b842d072a0b7c2f7400d8cd600041f38185001a01541b0909c801b00041b5866b00524272000ca67001a3384013800100662d140238cfd180a00b40078ba32e1a32dca898241077204cc64c8753138e16749c2400f801e009c0ec802f006900b60238cfd00662d140078001004e0034670802d1746050411b85a1005e32dc93383c119321ca44168825009d00be0238cfd001a33845d185a1180a00cc5a287c9005e01240b28ad6805b014c09d8033168a0004b868cb70482011c67e87c907e2223c442800f04a2009c0068ce10ef60dec2a38c99001633ac2d38cef061a4dcc8f4802c80a700cc5a280012e1a32dc120804719fa1f241f8888b104a003c027c547032a05ac6754047980a011c00780b1194200cc5a28ba300020034670859f016a55f441688291192233c376854719d65d0c0b38cee808f014c0074033801e154c000400f80e60004013800d1cde00cc0078cfd079e05e40e1400f801e003467a8b450066011c5d18ce10f8e56f461f83b502d22862023d70d000100ce027800f99ea00346708073001e2e8c0198cb7257a3012019ccf500e60004013800d0fc600cc67e83cf0dda05e41ae403380021f8c5a2800d19c2003c5d181410b2a090c013874d11ca20ac3948c9907820fe456b8c05077a0b42007c0012e1a0034670816d19fa164c000802714ce32dca89929f075e04cc64c4001801e)) (q (ReplayFast.packedGroup 3 0x3c347648295036600849ef93550032598c3df85410a9a17542ec832f0e3a0792004c2a70006002400680151dea12047dc400d802a007401382a700da00bc006802b000600a400d86c704fa008a00ec027054e314cb9b8024801b009c153802b030a00246298fbb006251acb0f813d003a0032018c027054e00ac87680091f76061449d89ed21bd009e00a8f092012120400140239e86120487440199e42120482540178002002a002d1cf002e29d2001c01921de001400183210045006680680191d9600143a18031217d006600291cf14ea00640368005004e0a9a00cd00d003242fc00190ef0063439c2858d448033) (q (ReplayFast.packedGroup 2 0x271a002c003000a004400f847908ea005479e4005802a2644000800b1e7a11d400f84691e6e35a479a8ac7033a3c240118009009a3a2c0028ef50026143c0038483005a4862005c481201243944c880230012002c0028fb88017120423c801f0246210400091c30fde1b1c6b490c50016004c2e285c70906) (ReplayFast.packedGroup 0 0x2e0004058800f000900060008002800b001453a40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34197 : (runProg 6 (evenMask 217) (s34197,get4 s34197 0) p34197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h82 h84 h86 h88 h90 h100 h102 h108 h110 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3345,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨Z718,Z4360,Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3596,(R (R Z7491 u24 24) u88 88),(R u84 Z181 84)⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨(R u38 Z1944 38),Z5650,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2841 127),(R Z6703 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z383,Z3813,Z7644,Z383⟩,⟨(R Z1260 u26 26),(R Z4940 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R u63 Z3019 63),Z6898,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4058 u86 86),(R Z7829 u110 110),(R u79 Z557 79)⟩,⟨Z1452,Z5125,Z1452,Z1452⟩,⟨Z2351,Z6131,Z2351,Z2351⟩,⟨Z3201,Z7024,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R (R Z7253 u82 82) u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),Z4464,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5414 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z6467,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,(R (R Z7512 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4710,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2024,Z5699,Z2024,Z2024⟩,⟨(R (R Z2907 u88 88) u118 118),Z6738,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R Z7703 u118 118),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),Z4987,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2178 108),Z5957,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3073,(R (R Z6918 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z600 108),Z4116,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1495,(R (R Z5153 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2367,(R Z6198 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R Z7064 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7295,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),(R (R Z4513 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1873 38),(R (R Z5465 u36 36) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u84 Z2686 84),Z6571,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3706,(R (R Z7530 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1075,(R Z4795 u86 86),Z1075,Z1075⟩,⟨Z2064,Z5737,Z2064,Z2064⟩,⟨(R u113 Z2947 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,Z3885,Z7733,Z472⟩,⟨Z1369,(R (R Z5016 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u108 Z2269 108),Z6018,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3114 108),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4180,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u90 Z1527 90),Z5191,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2478,(R Z6279 u110 110),Z2478,Z2478⟩,⟨Z3264,(R Z7103 u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R (R Z7401 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z811,(R (R Z4575 u36 36) u100 100),Z811,Z811⟩,⟨(R u38 Z1928 38),(R (R Z5598 u36 36) u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2762,Z6631,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z340 79),Z3756,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u79 Z340 79)⟩,⟨(R Z1150 u24 24),Z4899,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,(R (R Z5771 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u90 Z2995 90),(R Z6861 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4010 u36 36) u100 100),(R Z7794 u118 118),(R u90 Z504 90)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6999 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,(R Z4298 u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5355 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7157,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u1 Z18 1)⟩,⟨(R Z722 u110 110),Z4428,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u1 Z200 1)⟩,⟨(R u84 Z949 84),Z4660,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1990,Z5655,Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6714 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z394,Z3829,(R Z7663 u110 110),Z394⟩,⟨(R u90 Z1267 90),(R Z4948 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2146,Z5843,Z2146,Z2146⟩,⟨(R u63 Z3030 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z568,Z4072,(R (R Z7849 u110 110) u118 118),Z568⟩,⟨Z1468,Z5135,Z1468,Z1468⟩,⟨Z2355,Z6139,Z2355,Z2355⟩,⟨(R Z3225 u118 118),(R Z7033 u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R (R Z7263 u82 82) u118 118),Z35⟩,⟨(R u79 Z749 79),(R (R Z4476 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z5433 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6517 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3663,(R (R Z7516 u24 24) u88 88),(R u38 Z256 38)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z2029,Z5706,Z2029,Z2029⟩,⟨(R (R Z2911 u88 88) u118 118),Z6742,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,Z7711,(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4997,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2203,(R Z5963 u82 82),Z2203,Z2203⟩,⟨(R Z3092 u44 44),(R Z6944 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4132,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6207 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7078 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3495,(R (R Z7313 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R u15 Z768 15),Z4527,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R (R Z5470 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2700,(R Z6587 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3719,(R (R Z7539 u24 24) u88 88),Z300⟩,⟨Z1084,(R (R Z4839 u36 36) u100 100),Z1084,Z1084⟩,⟨(R (R Z2077 u100 100) u102 102),Z5749,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3974,(R Z7746 u118 118),(R Z484 u26 26)⟩,⟨Z1388,(R (R Z5020 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u108 Z2275 108),Z6026,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3119,Z6972,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4262 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2504 u110 110),Z6299,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3268 63),(R Z7124 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R (R Z7408 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4579 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),(R (R Z5610 u36 36) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2771,(R Z6648 u118 118),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z346 79),Z3761,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u79 Z346 79)⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨Z2112,(R (R Z5775 u36 36) u100 100),Z2112,Z2112⟩,⟨Z3002,Z6873,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),Z4024,(R Z7804 u110 110),(R u15 Z518 15)⟩,⟨(R u84 Z1428 84),(R Z5085 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2319,Z6090,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z7009,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,(R Z4306 u86 86),Z692,Z692⟩,⟨(R Z1627 u24 24),(R Z5362 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3300 127),(R Z7170 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,(R Z7230 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z728 15),Z4440,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R Z5399 u86 86),Z1712,Z1712⟩,⟨Z2594,Z6423,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3619,(R (R Z7503 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R u84 Z953 84),Z4676,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2006,(R (R Z5665 u36 36) u100 100),Z2006,Z2006⟩,⟨Z2860,(R Z6727 u110 110),Z2860,Z2860⟩⟩,⟨⟨(R Z402 u88 88),Z3842,Z7672,(R Z402 u88 88)⟩,⟨(R u90 Z1315 90),Z4953,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2156,Z5868,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z6908 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z582,(R (R Z4084 u36 36) u100 100),Z582,Z582⟩,⟨Z1479,Z5141,Z1479,Z1479⟩,⟨(R u38 Z2359 38),(R Z6155 u110 110),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R (R Z7276 u82 82) u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),Z4492,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,Z5452,Z1809,Z1809⟩,⟨Z2647,Z6543,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3682,(R (R Z7521 u24 24) u88 88),Z264⟩,⟨Z1048,(R (R Z4741 u36 36) u100 100),Z1048,Z1048⟩,⟨(R u38 Z2034 38),(R (R Z5711 u36 36) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7716 u118 118),(R u65 Z447 65)⟩,⟨Z1343,Z5001,Z1343,Z1343⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),(R (R Z6948 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),Z4146,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7373 u110 110),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4548,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),Z5504,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6595 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u15 Z309 15)⟩,⟨Z1094,(R (R Z4861 u36 36) u100 100),Z1094,Z1094⟩,⟨(R Z2081 u100 100),(R (R Z5762 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2966,(R Z6835 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u90 Z491 90),(R Z3986 u86 86),(R Z7755 u110 110),(R u90 Z491 90)⟩,⟨Z1393,Z5051,Z1393,Z1393⟩,⟨(R u108 Z2284 108),Z6043,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3127 63),(R Z6980 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4270 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,(R Z5341 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2518 49),Z6318,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7143 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z152,Z3578,(R Z7432 u118 118),Z152⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4588 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1936 38),(R (R Z5615 u36 36) u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2814 63),Z6663,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3765,Z7591,Z366⟩,⟨(R Z1177 u88 88),(R (R Z4911 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,(R (R Z5781 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R Z6883 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4034,(R Z7815 u118 118),(R u79 Z539 79)⟩,⟨(R u90 Z1433 90),(R (R Z5092 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2341,(R Z6102 u82 82),Z2341,Z2341⟩,⟨Z3188,(R Z7014 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z696,Z4324,Z696,Z696⟩,⟨(R Z1631 u24 24),(R Z5367 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7240 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z735 15),Z4454,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5410 u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z6438,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u65 Z227 65)⟩,⟨(R u84 Z1006 84),Z4696,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2013,(R (R Z5669 u36 36) u100 100),Z2013,Z2013⟩,⟨(R Z2883 u24 24),Z6733,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z406,Z3854,Z7690,Z406⟩,⟨(R u90 Z1321 90),Z4962,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2166 108),Z5872,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3062 127),(R Z6914 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4100,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1490,Z5147,Z1490,Z1490⟩,⟨(R u38 Z2363 38),(R Z6174 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),(R Z7050 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R (R Z7290 u82 82) u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z4502,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),Z5460,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6562 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z275,Z3699,(R (R Z7525 u24 24) u88 88),Z275⟩,⟨(R Z1070 u86 86),Z4767,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2044 38),(R (R Z5715 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2932 49),(R Z6763 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z3881,(R (R Z7728 u110 110) u118 118),Z455⟩,⟨Z1356,Z5011,Z1356,Z1356⟩,⟨(R u108 Z2224 108),Z6007,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R (R Z6952 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4164,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,Z5187,Z1515,Z1515⟩,⟨Z2454,(R Z6230 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R Z7394 u110 110),(R u65 Z115 65)⟩,⟨(R u79 Z792 79),(R (R Z4568 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R (R Z5588 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6622 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3742,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u79 Z328 79)⟩,⟨(R Z1100 u24 24),(R (R Z4866 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2087,(R (R Z5767 u36 36) u100 100),Z2087,Z2087⟩,⟨(R Z2990 u26 26),Z6848,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4000,(R Z7766 u118 118),(R u90 Z497 90)⟩,⟨Z1404,Z5055,Z1404,Z1404⟩,⟨(R u108 Z2291 108),Z6050,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3151 127),Z6993,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R Z4288 u86 86),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6343 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7151,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3591,Z7460,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z889 u26 26),Z4634,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1940 38),Z5643,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2826 63),(R (R Z6695 u110 110) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3793,Z7633,(R Z377 u24 24)⟩,⟨Z1235,Z4919,Z1235,Z1235⟩,⟨Z2134,(R (R Z5785 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u90 Z3010 90),Z6892,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4042,(R Z7821 u118 118),(R u79 Z550 79)⟩,⟨(R u84 Z1437 84),Z5116,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2345 u110 110),(R (R Z6114 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,Z7019,Z3197,Z3197⟩⟩,⟨⟨Z708,Z4344,Z708,Z708⟩,⟨Z1655,(R Z5371 u86 86),Z1655,Z1655⟩,⟨(R u49 Z2544 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R Z719 u110 110),Z4368,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3602,(R (R Z7494 u24 24) u88 88),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),Z4652,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5651,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6706,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z386,Z3823,Z7645,Z386⟩,⟨(R u90 Z1262 90),(R Z4941 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨(R u63 Z3023 63),(R Z6899 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z562,(R Z4060 u86 86),Z7831,Z562⟩,⟨Z1456,Z5126,Z1456,Z1456⟩,⟨Z2352,Z6134,Z2352,Z2352⟩,⟨Z3202,(R Z7025 u118 118),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R Z7254 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4468,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R Z5415 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2623 113),(R Z6478 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R (R Z7513 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4712,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2025,Z5703,Z2025,Z2025⟩,⟨(R (R Z2908 u88 88) u118 118),Z6739,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3863,Z7705,(R u1 Z424 1)⟩,⟨(R u90 Z1333 90),Z4988,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2182,Z5958,Z2182,Z2182⟩,⟨Z3080,(R Z6928 u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u108 Z601 108),Z4120,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1496,(R (R Z5154 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u38 Z2368 38),(R Z6199 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3244 63),Z7067,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R Z7305 u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R (R Z4514 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1874 38),(R (R Z5466 u36 36) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u84 Z2688 84),Z6575,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3710,(R (R Z7532 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1081,(R Z4797 u86 86),Z1081,Z1081⟩,⟨Z2065,Z5743,Z2065,Z2065⟩,⟨(R u113 Z2952 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3886,Z7741,(R Z480 u26 26)⟩,⟨Z1375,(R (R Z5017 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u108 Z2271 108),Z6019,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3115,(R (R Z6958 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1529,Z5192,Z1529,Z1529⟩,⟨(R Z2479 u44 44),Z6283,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z7119,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R (R Z7402 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4576 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),Z5604,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),(R Z6639 u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3758,(R (R Z7556 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1151 u24 24),Z4900,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2108,(R (R Z5772 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2997,Z6863,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4012 u36 36) u100 100),(R Z7799 u110 110),(R u90 Z505 90)⟩,⟨(R u90 Z1423 90),(R Z5080 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2300,Z6072,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7000,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,(R Z4300 u86 86),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5359 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),(R Z7159 u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R Z723 u110 110),(R (R Z4429 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6411,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,(R (R Z7500 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R u84 Z950 84),Z4664,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2001,Z5659,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R Z6717 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z397,Z3830,(R Z7665 u118 118),Z397⟩,⟨(R u90 Z1268 90),(R Z4949 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2153,Z5852,Z2153,Z2153⟩,⟨(R u63 Z3035 63),(R Z6905 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z573,Z4076,(R Z7850 u110 110),Z573⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨(R u38 Z2356 38),Z6142,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3226 u110 110),(R Z7034 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z7268 u82 82) u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),Z4482,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),Z5441,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3665,(R (R (R Z7518 u24 24) u88 88) u110 110),Z261⟩,⟨Z1025,Z4732,Z1025,Z1025⟩,⟨Z2030,Z5707,Z2030,Z2030⟩,⟨Z2912,(R Z6744 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7712,(R u65 Z440 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4998,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨(R Z3094 u44 44),Z6945,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4140,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R (R (R Z7316 u24 24) u88 88) u110 110),Z88⟩,⟨(R u79 Z785 79),Z4528,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,(R (R Z5471 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6590,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3721,(R (R Z7540 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1085,(R (R Z4849 u36 36) u100 100),Z1085,Z1085⟩,⟨(R (R Z2078 u100 100) u102 102),Z5750,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3976,Z7747,(R Z485 u26 26)⟩,⟨Z1389,Z5033,Z1389,Z1389⟩,⟨(R u108 Z2278 108),Z6030,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3124,Z6974,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4264 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R Z5325 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6303,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7133 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3561,(R (R (R Z7409 u24 24) u88 88) u118 118),Z139⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4580 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),(R (R Z5611 u36 36) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2773 38),(R Z6658 u110 110),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z349,Z3762,(R (R (R Z7564 u24 24) u88 88) u118 118),Z349⟩,⟨Z1168,Z4908,Z1168,Z1168⟩,⟨Z2113,(R (R Z5776 u36 36) u100 100),Z2113,Z2113⟩,⟨Z3003,(R (R Z6879 u110 110) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z519 15),Z4026,(R Z7806 u118 118),(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),(R Z5086 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2338,Z6091,Z2338,Z2338⟩,⟨Z3175,Z7010,Z3175,Z3175⟩⟩,⟨⟨Z693,(R Z4308 u86 86),Z693,Z693⟩,⟨(R Z1628 u24 24),(R (R (R Z5363 u36 36) u86 86) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2536 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3316,Z7171,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R Z7231 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z730 15),Z4444,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u36 36),(R Z5401 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),Z6426,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R (R Z7504 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z2007,(R (R Z5666 u36 36) u100 100),Z2007,Z2007⟩,⟨Z2870,Z6728,Z2870,Z2870⟩⟩,⟨⟨(R Z403 u88 88),Z3847,(R Z7674 u110 110),(R Z403 u88 88)⟩,⟨(R u90 Z1317 90),Z4954,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2158 u44 44),Z5869,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6909 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4092,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1480,Z5144,Z1480,Z1480⟩,⟨Z2360,Z6158,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z7041 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R (R Z7287 u82 82) u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),Z4496,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,Z5453,Z1810,Z1810⟩,⟨Z2652,Z6547,Z2652,Z2652⟩⟩,⟨⟨(R u38 Z265 38),Z3684,(R (R Z7522 u24 24) u88 88),(R u38 Z265 38)⟩,⟨Z1063,Z4747,Z1063,Z1063⟩,⟨Z2038,(R (R Z5712 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R Z6756 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7717,(R u65 Z449 65)⟩,⟨Z1344,(R (R Z5002 u36 36) u100 100),Z1344,Z1344⟩,⟨(R u108 Z2218 108),Z5991,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),(R (R Z6949 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4150 u36 36) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1509,Z5184,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R Z7379 u110 110),(R u1 Z101 1)⟩,⟨(R u79 Z789 79),(R (R Z4560 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),Z5505,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6604,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3738,(R (R Z7546 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1095,(R (R Z4863 u36 36) u100 100),Z1095,Z1095⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5764 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2977,(R Z6837 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z492,(R Z3988 u86 86),(R Z7763 u110 110),Z492⟩,⟨Z1394,Z5052,Z1394,Z1394⟩,⟨(R u108 Z2287 108),(R (R Z6045 u24 24) u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),Z6981,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2524 49),(R Z6334 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7144,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3579,Z7444,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z886 u20 20) u26 26),Z4624,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1937 38),(R (R Z5616 u36 36) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2815 63),(R Z6667 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3767,Z7612,(R Z374 u24 24)⟩,⟨(R Z1179 u88 88),Z4916,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,(R (R Z5782 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u90 Z3007 90),(R Z6884 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4036,(R Z7817 u118 118),(R u79 Z543 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5098,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2342 u110 110),(R Z6103 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,Z7015,Z3194,Z3194⟩⟩,⟨⟨Z697,(R (R Z4330 u36 36) u100 100),Z697,Z697⟩,⟨Z1645,(R Z5368 u86 86),Z1645,Z1645⟩,⟨Z2541,(R (R Z6375 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3320,(R Z7190 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7241 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),Z4456,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5411 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2607 49),Z6446,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R (R Z7509 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R u84 Z1016 84),Z4700,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2015,(R (R Z5670 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2884 u24 24),(R (R Z6734 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3858,(R Z7693 u110 110),(R u1 Z408 1)⟩,⟨(R u90 Z1324 90),Z4963,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2172,(R (R Z5899 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u127 Z3063 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,⟨Z1491,(R (R Z5149 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2364,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R Z7291 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z761 15),Z4504,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),Z5461,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,(R Z6563 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z284,Z3701,(R (R (R Z7527 u24 24) u88 88) u110 110),Z284⟩,⟨(R Z1071 u86 86),(R Z4786 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2045 38),(R (R Z5716 u36 36) u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2940 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z3882,(R Z7729 u110 110),Z459⟩,⟨Z1364,(R (R Z5013 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u108 Z2225 108),(R Z6013 u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3109 108),(R (R Z6953 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4168,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z5188,Z1516,Z1516⟩,⟨(R Z2475 u44 44),Z6235,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R (R Z7398 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z793 79),(R (R Z4572 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1925 38),Z5593,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R Z6623 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,(R (R Z7551 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1129,(R (R Z4867 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2095,(R (R Z5768 u36 36) u100 100),Z2095,Z2095⟩,⟨(R Z2991 u26 26),(R Z6852 u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),Z4002,(R Z7768 u118 118),(R u90 Z499 90)⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6063,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3152 127),Z6994,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,(R Z4292 u86 86),Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5351 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6346,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7152,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3593,(R Z7466 u118 118),(R u84 Z173 84)⟩,⟨Z917,Z4636,Z917,Z917⟩,⟨(R u38 Z1941 38),Z5646,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2834 127),(R Z6697 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3794,Z7635,(R Z378 u24 24)⟩,⟨Z1247,Z4920,Z1247,Z1247⟩,⟨Z2135,(R (R Z5786 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u90 Z3011 90),Z6893,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4046,Z7822,(R u79 Z551 79)⟩,⟨Z1439,(R (R Z5117 u36 36) u100 100),Z1439,Z1439⟩,⟨Z2347,(R (R Z6115 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3198,(R Z7020 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z709,Z4348,Z709,Z709⟩,⟨(R Z1656 u88 88),(R Z5372 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R Z720 u110 110),Z4424,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3613,(R (R Z7495 u24 24) u88 88),(R Z189 u100 100)⟩,⟨(R Z941 u20 20),Z4656,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1983,Z5652,Z1983,Z1983⟩,⟨(R u127 Z2847 127),(R Z6710 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3826,(R Z7648 u110 110),Z390⟩,⟨(R u90 Z1264 90),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2144,Z5833,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6900,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,Z4064,(R Z7832 u118 118),Z565⟩,⟨Z1464,(R (R Z5128 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u38 Z2353 38),Z6135,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3203,(R Z7031 u110 110),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R (R Z7255 u82 82) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),Z4470,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R Z5417 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6487 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z244,Z3649,(R (R Z7514 u24 24) u88 88),Z244⟩,⟨(R (R u84 Z1021 84) u88 88),Z4716,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2027,Z5704,Z2027,Z2027⟩,⟨(R (R Z2909 u88 88) u118 118),Z6740,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3864,(R Z7708 u110 110),(R u1 Z426 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4991,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2187 u110 110),Z5959,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3082,(R (R Z6932 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z602,(R Z4126 u86 86),Z602,Z602⟩,⟨Z1497,(R (R Z5155 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2371,(R Z6202 u82 82),Z2371,Z2371⟩,⟨(R u63 Z3247 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R (R Z7310 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R (R Z4515 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1879 38),(R (R Z5467 u36 36) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u84 Z2691 84),Z6579,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3716,(R (R (R Z7535 u24 24) u88 88) u110 110),(R (R Z298 u86 86) u102 102)⟩,⟨Z1082,(R (R Z4803 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2066,Z5747,Z2066,Z2066⟩,⟨(R u113 Z2953 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3895,Z7742,(R Z482 u26 26)⟩,⟨Z1381,(R (R Z5018 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u108 Z2272 108),(R Z6022 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3116 108),Z6970,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4188,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,(R Z5315 u86 86),Z1530,Z1530⟩,⟨(R u108 Z2497 108),(R Z6287 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3266 63),Z7120,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R (R Z7404 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4577 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),Z5605,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2768,Z6643,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3759,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),Z4901,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,(R (R Z5773 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u90 Z2998 90),(R Z6865 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z507,Z4018,(R Z7801 u118 118),Z507⟩,⟨(R u90 Z1424 90),(R Z5081 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2315,Z6075,Z2315,Z2315⟩,⟨(R u127 Z3164 127),Z7006,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,(R Z4302 u86 86),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5360 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R Z7167 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R (R Z4431 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6414,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3617,(R (R Z7501 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R u84 Z951 84),Z4668,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2002,Z5660,Z2002,Z2002⟩,⟨Z2855,Z6720,Z2855,Z2855⟩⟩,⟨⟨(R Z400 u88 88),Z3831,Z7667,(R Z400 u88 88)⟩,⟨Z1273,(R Z4950 u86 86),Z1273,Z1273⟩,⟨Z2154,Z5853,Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z6906 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,Z4078,(R (R Z7851 u110 110) u118 118),Z576⟩,⟨Z1471,Z5137,Z1471,Z1471⟩,⟨(R u38 Z2357 38),Z6143,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7035,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R (R Z7270 u82 82) u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),Z4484,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5443,Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3670,(R (R Z7519 u24 24) u88 88),(R u38 Z262 38)⟩,⟨Z1038,(R Z4735 u86 86),Z1038,Z1038⟩,⟨(R u38 Z2032 38),(R (R Z5709 u36 36) u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2914 49),(R Z6746 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7714 u110 110),(R u65 Z441 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4999,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2212 u44 44),(R (R Z5974 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),(R (R Z6946 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z608,Z4142,Z608,Z608⟩,⟨Z1503,Z5174,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6218 u82 82) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7356,(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z4538,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R (R Z5472 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6591,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3722,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u15 Z305 15)⟩,⟨Z1086,Z4855,Z1086,Z1086⟩,⟨(R (R Z2079 u100 100) u102 102),Z5751,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2961,(R Z6814 u110 110),Z2961,Z2961⟩⟩,⟨⟨Z486,Z3978,(R Z7750 u110 110),Z486⟩,⟨Z1390,Z5047,Z1390,Z1390⟩,⟨(R u108 Z2280 108),(R Z6034 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3125 63),Z6975,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4266 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),(R Z5326 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7135 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R (R Z7410 u24 24) u88 88),Z141⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4584 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),(R (R Z5613 u36 36) u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2775,(R Z6659 u110 110),Z2775,Z2775⟩⟩,⟨⟨Z353,Z3763,(R (R Z7565 u24 24) u88 88),Z353⟩,⟨Z1171,Z4909,Z1171,Z1171⟩,⟨Z2115,(R (R Z5779 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u90 Z3004 90),(R Z6880 u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z530 15),Z4028,(R (R Z7813 u110 110) u118 118),(R u15 Z530 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5087 u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2339,(R Z6095 u118 118),Z2339,Z2339⟩,⟨Z3177,(R Z7012 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z694,(R Z4310 u86 86),Z694,Z694⟩,⟨Z1629,(R Z5365 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2537 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7172 u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R Z7234 u82 82) u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z731 15),Z4448,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1758,(R Z5402 u86 86),Z1758,Z1758⟩,⟨(R u49 Z2596 49),(R Z6434 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R (R Z7505 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R u84 Z1004 84),Z4684,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2009,(R (R Z5667 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2871,Z6730,Z2871,Z2871⟩⟩,⟨⟨(R Z404 u88 88),Z3848,(R (R Z7683 u110 110) u118 118),(R Z404 u88 88)⟩,⟨(R u90 Z1318 90),Z4955,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2164 108),Z5870,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3057 127),(R Z6910 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4096,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1481,Z5145,Z1481,Z1481⟩,⟨Z2361,Z6159,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z7045 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u1 Z41 1)⟩,⟨Z758,Z4498,Z758,Z758⟩,⟨Z1811,(R (R Z5454 u36 36) u100 100),Z1811,Z1811⟩,⟨Z2658,(R Z6555 u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u38 Z267 38),Z3686,(R (R Z7523 u24 24) u88 88),(R u38 Z267 38)⟩,⟨Z1064,(R (R Z4758 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2039,(R (R Z5713 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u49 Z2926 49),(R (R Z6760 u82 82) u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7721 u118 118),(R u65 Z450 65)⟩,⟨Z1349,Z5008,Z1349,Z1349⟩,⟨(R u108 Z2219 108),Z5994,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3105 108),(R (R Z6950 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z612,(R (R Z4152 u36 36) u100 100),Z612,Z612⟩,⟨Z1510,Z5185,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6226 u82 82) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,Z7387,(R u1 Z104 1)⟩,⟨(R u79 Z790 79),(R (R Z4562 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u102 102),Z5506,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6607,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3739,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u15 Z317 15)⟩,⟨Z1096,(R (R Z4864 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2083,(R (R Z5765 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2988 u26 26),Z6842,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z3992,(R (R Z7764 u110 110) u118 118),(R u90 Z495 90)⟩,⟨Z1400,Z5053,Z1400,Z1400⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6046 u24 24) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3137 63),(R Z6988 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),(R Z5346 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2525 113),Z6338,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z7148 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3585,(R Z7451 u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z887 u20 20),Z4628,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1938 38),Z5628,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2820 63),Z6670,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z375,Z3773,Z7617,Z375⟩,⟨(R Z1180 u88 88),Z4917,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,(R (R Z5783 u36 36) u100 100),Z2131,Z2131⟩,⟨Z3008,(R (R Z6887 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z544 79),Z4038,(R Z7819 u110 110),(R u79 Z544 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5101,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2343 u110 110),Z6107,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,Z7016,Z3195,Z3195⟩⟩,⟨⟨Z702,(R (R Z4332 u36 36) u100 100),Z702,Z702⟩,⟨(R Z1653 u88 88),(R Z5369 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2542 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z7195 u82 82),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7246 u82 82) u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4460,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R Z5412 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2610 49),Z6455,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R (R (R Z7510 u24 24) u88 88) u118 118),(R u65 Z233 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4704,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2016,(R (R Z5671 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2891,Z6735,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R Z7695 u118 118),(R u1 Z411 1)⟩,⟨(R u90 Z1326 90),Z4964,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2176 108),Z5954,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3068,(R Z6916 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z595 108),Z4112,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1493,(R (R Z5150 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u38 Z2365 38),(R Z6187 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),Z7058,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R Z7292 u82 82) u118 118),(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4508,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),Z5462,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2680 84),(R Z6564 u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R Z294 u86 86),Z3703,(R (R Z7528 u24 24) u88 88),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),(R Z4788 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2046 38),Z5728,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2943 113),(R Z6789 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z463,Z3883,(R Z7730 u118 118),Z463⟩,⟨Z1366,(R (R Z5014 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2230,(R Z6014 u110 110),Z2230,Z2230⟩,⟨(R u108 Z3111 108),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4172,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1520,Z5189,Z1520,Z1520⟩,⟨(R Z2476 u44 44),(R (R Z6238 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R (R Z7399 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u79 Z794 79),(R (R Z4573 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1926 38),Z5596,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2750 u118 118),(R Z6624 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3747,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u79 Z334 79)⟩,⟨Z1141,Z4894,Z1141,Z1141⟩,⟨Z2104,(R (R Z5769 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2992,(R Z6854 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z501 90),Z4004,(R Z7791 u110 110),(R u90 Z501 90)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5075 u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6064,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3153 127),(R Z6997 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z677,(R Z4294 u86 86),Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7154 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3594,(R (R Z7484 u110 110) u118 118),(R u84 Z175 84)⟩,⟨Z934,Z4638,Z934,Z934⟩,⟨(R u38 Z1942 38),Z5647,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2837 127),(R Z6698 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3799,Z7637,(R Z379 u24 24)⟩,⟨Z1248,(R Z4937 u86 86),Z1248,Z1248⟩,⟨Z2136,(R (R Z5787 u36 36) u100 100),Z2136,Z2136⟩,⟨Z3012,Z6894,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z555 79),Z4048,(R Z7827 u110 110),(R u79 Z555 79)⟩,⟨(R u84 Z1440 84),Z5122,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2349,Z6119,Z2349,Z2349⟩,⟨Z3199,Z7021,Z3199,Z3199⟩⟩,⟨⟨Z711,Z4352,Z711,Z711⟩,⟨(R Z1657 u88 88),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3335,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R Z721 u110 110),Z4426,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z194,Z3614,(R (R (R Z7497 u24 24) u88 88) u110 110),Z194⟩,⟨(R u84 Z948 84),Z4658,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1989,(R (R Z5653 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z6713,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z392,Z3827,(R Z7650 u118 118),Z392⟩,⟨(R u90 Z1265 90),(R Z4944 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2145,Z5835,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R Z6902 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,Z4070,(R (R Z7838 u110 110) u118 118),Z567⟩,⟨Z1465,Z5134,Z1465,Z1465⟩,⟨Z2354,Z6138,Z2354,Z2354⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7032 u110 110) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z7257 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R (R Z4474 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z5432,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z6495,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3651,(R (R Z7515 u24 24) u88 88),Z247⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4720,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2028,Z5705,Z2028,Z2028⟩,⟨(R Z2910 u88 88),Z6741,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R Z7710 u118 118),(R u65 Z434 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z4992 u36 36) u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2189,(R Z5962 u82 82),Z2189,Z2189⟩,⟨Z3086,Z6933,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z604 108),(R Z4128 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1499,(R (R Z5156 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2401,(R Z6203 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7071,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R (R Z7311 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),(R (R Z4516 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1880 38),(R (R Z5469 u36 36) u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2694 u100 100),(R Z6586 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3718,(R (R (R Z7537 u24 24) u88 88) u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨Z1083,(R (R Z4828 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2076,Z5748,Z2076,Z2076⟩,⟨(R u113 Z2955 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z3934 u36 36) u100 100),(R Z7744 u110 110),(R Z483 u26 26)⟩,⟨Z1387,(R (R Z5019 u36 36) u100 100),Z1387,Z1387⟩,⟨(R u108 Z2274 108),(R Z6023 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3117 108),Z6971,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4256 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R Z5316 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u108 Z2498 108),(R (R Z6294 u24 24) u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3267 63),Z7122,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4578 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),(R (R Z5609 u36 36) u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2769 38),(R Z6647 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3760,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),(R u79 Z344 79)⟩,⟨(R Z1154 u24 24),(R Z4905 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2110,(R (R Z5774 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u90 Z3001 90),Z6868,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z512,Z4020,Z7802,Z512⟩,⟨(R u84 Z1425 84),(R Z5084 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2318,(R Z6087 u110 110),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7008,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,(R Z4304 u86 86),Z691,Z691⟩,⟨Z1606,(R Z5361 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R (R Z7168 u110 110) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z727 15),(R (R Z4432 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5398 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6418,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3618,(R (R Z7502 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R u84 Z952 84),Z4672,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2004,Z5662,Z2004,Z2004⟩,⟨Z2859,Z6723,Z2859,Z2859⟩⟩,⟨⟨Z401,Z3832,(R Z7671 u118 118),Z401⟩,⟨Z1287,(R Z4951 u86 86),Z1287,Z1287⟩,⟨Z2155,Z5864,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6907 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z579,Z4080,(R Z7852 u118 118),Z579⟩,⟨Z1478,(R (R Z5138 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2358,Z6147,Z2358,Z2358⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7036 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R (R Z7274 u82 82) u110 110),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),Z4488,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R (R Z5444 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6540,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3680,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u38 Z263 38)⟩,⟨Z1046,Z4740,Z1046,Z1046⟩,⟨(R u38 Z2033 38),(R (R Z5710 u36 36) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2917 49),Z6747,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7715,(R u65 Z446 65)⟩,⟨Z1341,Z5000,Z1341,Z1341⟩,⟨(R Z2214 u44 44),(R (R Z5975 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z6947 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4144,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6219 u82 82) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7361,(R u1 Z91 1)⟩,⟨(R u79 Z787 79),Z4546,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,Z5484,Z1913,Z1913⟩,⟨(R u49 Z2717 49),(R Z6594 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R (R Z7543 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1093,(R (R Z4860 u36 36) u100 100),Z1093,Z1093⟩,⟨(R Z2080 u102 102),(R (R Z5761 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2965,Z6832,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z488 90),Z3980,(R Z7752 u118 118),(R u90 Z488 90)⟩,⟨Z1392,Z5050,Z1392,Z1392⟩,⟨(R u108 Z2281 108),Z6042,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3126 63),Z6976,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4268 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),(R Z5340 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2515 49),Z6314,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7141 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z146,Z3575,Z7411,Z146⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4586 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1935 38),(R (R Z5614 u36 36) u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2806,Z6662,Z2806,Z2806⟩⟩,⟨⟨Z357,Z3764,(R (R (R Z7566 u24 24) u88 88) u118 118),Z357⟩,⟨(R Z1176 u88 88),Z4910,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R (R Z5780 u36 36) u100 100),Z2116,Z2116⟩,⟨Z3005,(R Z6881 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R Z7814 u110 110),(R u15 Z531 15)⟩,⟨(R u90 Z1432 90),Z5091,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2340,(R Z6096 u118 118),Z2340,Z2340⟩,⟨Z3182,Z7013,Z3182,Z3182⟩⟩,⟨⟨Z695,Z4320,Z695,Z695⟩,⟨(R Z1630 u24 24),(R Z5366 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7173 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z7236 u82 82) u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z732 15),Z4452,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5408 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z6435 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R (R Z7506 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R u84 Z1005 84),Z4692,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2010,(R (R Z5668 u36 36) u100 100),Z2010,Z2010⟩,⟨(R Z2881 u24 24),(R Z6731 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z405 u88 88),Z3849,Z7689,(R Z405 u88 88)⟩,⟨(R u90 Z1320 90),(R (R Z4956 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2165 108),Z5871,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3061 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4098,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,Z5146,Z1482,Z1482⟩,⟨(R u38 Z2362 38),(R Z6163 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R (R Z7289 u82 82) u110 110),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),Z4500,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),Z5457,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6559,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z268,Z3697,(R (R Z7524 u24 24) u88 88),Z268⟩,⟨Z1065,Z4764,Z1065,Z1065⟩,⟨Z2040,(R (R Z5714 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u49 Z2930 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R Z7727 u110 110),(R u65 Z452 65)⟩,⟨Z1355,Z5009,Z1355,Z1355⟩,⟨(R u108 Z2223 108),Z5998,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,(R (R Z6951 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨Z1514,Z5186,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6227 u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z113,Z3528,(R (R Z7393 u110 110) u118 118),Z113⟩,⟨(R u79 Z791 79),(R (R Z4564 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),Z5507,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6615 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3741,(R (R Z7549 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1098 u24 24),(R (R Z4865 u36 36) u100 100),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2084,(R (R Z5766 u36 36) u100 100),Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z6847,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z496,Z3998,(R Z7765 u110 110),Z496⟩,⟨Z1401,Z5054,Z1401,Z1401⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6047 u24 24) u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u63 Z3140 63),Z6991,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R Z4284 u86 86),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5348 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6342 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7150 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3589,Z7455,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z888 u20 20) u26 26),Z4632,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1939 38),Z5629,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2824 63),(R Z6691 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3774,(R Z7619 u110 110),(R Z376 u24 24)⟩,⟨Z1181,Z4918,Z1181,Z1181⟩,⟨Z2133,(R (R Z5784 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u90 Z3009 90),Z6888,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4040,Z7820,(R u79 Z545 79)⟩,⟨(R u90 Z1436 90),Z5115,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2344 u110 110),Z6110,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R Z7018 u110 110),Z3196,Z3196⟩⟩,⟨⟨Z705,Z4340,Z705,Z705⟩,⟨(R Z1654 u88 88),(R Z5370 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7198 u82 82) u110 110),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3418,(R Z7249 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4462,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),(R Z5413 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z6459,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R (R Z7511 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4708,(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2019,Z5686,Z2019,Z2019⟩,⟨Z2902,Z6737,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7698,(R u1 Z414 1)⟩,⟨(R u90 Z1327 90),(R (R Z4981 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2177 108),Z5955,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z6917,Z3071,Z3071⟩⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,⟨Z1494,(R (R Z5152 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u38 Z2366 38),(R Z6195 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3241 63),Z7062,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7294,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4512,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u84 Z2682 84),Z6570,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z295 u102 102),Z3704,(R (R (R Z7529 u24 24) u88 88) u118 118),(R Z295 u102 102)⟩,⟨(R Z1074 u86 86),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,Z5731,Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R Z6791 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z466,Z3884,(R Z7732 u118 118),Z466⟩,⟨Z1367,(R (R Z5015 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2241,(R Z6015 u110 110),Z2241,Z2241⟩,⟨(R u108 Z3113 108),(R (R Z6956 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1526 u26 26),Z5190,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2477 u44 44),Z6255,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R (R Z7400 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z810,(R (R Z4574 u36 36) u100 100),Z810,Z810⟩,⟨(R u38 Z1927 38),Z5597,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2761 38),Z6629,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3749,(R (R Z7554 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1142,Z4897,Z1142,Z1142⟩,⟨Z2105,(R (R Z5770 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2994,(R Z6859 u110 110),Z2994,Z2994⟩⟩,⟨⟨(R u90 Z502 90),Z4006,(R (R Z7792 u110 110) u118 118),(R u90 Z502 90)⟩,⟨(R u90 Z1421 90),(R Z5076 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6066,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u127 Z3154 127),Z6998,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,(R Z4296 u86 86),Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7156 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3595,(R (R Z7489 u24 24) u88 88),(R u84 Z179 84)⟩,⟨Z935,Z4640,Z935,Z935⟩,⟨(R u38 Z1943 38),Z5648,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2840 127),(R Z6702 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z380,Z3800,Z7642,Z380⟩,⟨(R Z1259 u26 26),(R Z4939 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2141,(R (R Z5788 u36 36) u100 100),Z2141,Z2141⟩,⟨Z3018,(R Z6897 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4052,(R (R Z7828 u110 110) u118 118),(R u79 Z556 79)⟩,⟨Z1447,Z5124,Z1447,Z1447⟩,⟨(R u38 Z2350 38),Z6125,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,(R Z7023 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z714,Z4356,Z714,Z714⟩,⟨Z1659,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3341,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34197 ok34197)
