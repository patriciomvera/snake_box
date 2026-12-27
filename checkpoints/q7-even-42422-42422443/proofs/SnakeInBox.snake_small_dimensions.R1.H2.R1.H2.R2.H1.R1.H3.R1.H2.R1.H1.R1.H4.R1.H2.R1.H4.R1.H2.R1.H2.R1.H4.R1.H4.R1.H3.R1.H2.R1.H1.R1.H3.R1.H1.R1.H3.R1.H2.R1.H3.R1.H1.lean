import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 1098953083654569992) (lf 90117)) (node (lf 1564827) (lf 1134986279256490000) (lf 7748569360841078079544) (lf 1564827)) (node (lf 1613893) (lf 14227767348) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 122606955855914) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3260781) (lf 6789203541226405904404) (lf 2885787659)) (node (lf 11342766217) (lf 8855274910680699322396) (lf 990907373722501202) (lf 11342766217)) (node (lf 7583965263) (lf 14630518874) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 101162318291000) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114909770817673) (lf 107213658783784) (lf 9002956955159259398182) (lf 114909770817673)) (node (lf 3288702993) (lf 131952670539816) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206597) (lf 1004418174752014344) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 111063493050442) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 113262784675918) (lf 1098986069003108400) (lf 1269787)) (node (lf 136351858475176) (lf 8855392013067104190508) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 747672312182259720) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3375433) (lf 882782497342357516) (lf 1597579)) (node (lf 10805813393) (lf 138548129792016) (lf 882808888305942588) (lf 10805813393)) (node (lf 1035941177349128326) (lf 138546787385396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 122609103093808) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 7305793440084505690132) (lf 9887652990688889487364)) (node (lf 1053944579064430763) (lf 9298113862040845713436) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16107839632) (lf 963886874932985940) (lf 16107839632) (lf 16107839632)) (node (lf 1135043461982863572) (lf 103361073111100) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013756563) (lf 13087653934) (lf 7231970447087142141994) (lf 12013756563)) (node (lf 133602945163411) (lf 9150666016837537234984) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040023) (lf 747674510333100044) (lf 2040023) (lf 2040023)) (node (lf 139104664395965) (lf 115455701016658) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477269) (lf 1135039060579942512) (lf 1098993765584617520) (lf 33537319477269)) (node (lf 9224227824150620029098) (lf 837765192095268910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 945830694041813000) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 846753702739410956) (lf 13221601413)) (node (lf 56628003282983) (lf 6862945485923151052828) (lf 7453376426261984362564) (lf 56628003282983)) (node (lf 50033081278475) (lf 1116992771199860790) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695729) (lf 134153237332016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774704907479523460) (lf 878296495001272336) (lf 9002956945263654748180) (lf 774704907479523460)) (node (lf 11611234445) (lf 774711501327269928) (lf 11611234445) (lf 11611234445)) (node (lf 133605092909203) (lf 105014501302310) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 945863680263340100) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 131954482479156) (lf 846774590507466800) (lf 954848892909928580)) (node (lf 64325524299797) (lf 11543150636) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407790235) (lf 1004410478438940684) (lf 138003407790235) (lf 138003407790235)) (node (lf 14093889000144529899614) (lf 134155384815720) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 88521223348365) (lf 8855193839290336739344) (lf 882803390479368242) (lf 88521223348365)) (node (lf 8389107757) (lf 131953073193006) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 909818390569893926) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 828737105475076104) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 747678908983590932) (lf 13355901063)) (node (lf 1035923583082487942) (lf 819740897712701468) (lf 1098986069003403332) (lf 1035923583082487942)) (node (lf 114912858300615) (lf 9298276008120105762874) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679219) (lf 1099000916571226162) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 10469269532) (lf 9002812839971183280166) (lf 1187857)) (node (lf 1071961176664260774) (lf 981877083783725096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 122604673695752) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 945864779774967878) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416376981) (lf 14228676692) (lf 882808885621522480) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 8855274919476792344620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 1099000914021089292) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 7231790284410349322248) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 783705503489703952) (lf 846777892263657528) (lf 270363)) (node (lf 4094107697) (lf 9150666020136072118318) (lf 4094107697) (lf 4094107697)) (node (lf 15503777959) (lf 122606955397162) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 9002893888271801679880) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 7748299120674179547148) (lf 90119)) (node (lf 1826967) (lf 9150404794865009737744) (lf 9002947957855609290808) (lf 1826967)) (node (lf 125357547602052) (lf 16107044916) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 105015306240048) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3375473) (lf 801722104512135188) (lf 10403029131)) (node (lf 1400875) (lf 116558702215196) (lf 134148204101736) (lf 1400875)) (node (lf 62127843434513) (lf 16107044960) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389300) (lf 882810542942093372) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 936836693155233928) (lf 107213926858796) (lf 1098969576329019430) (lf 936836693155233928)) (node (lf 7583703081) (lf 927833888658145320) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 74773770788872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366109) (lf 122609103372362) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 1080980466318344227) (lf 1098987168514752560) (lf 10537361555)) (node (lf 11584825526706189451290) (lf 8855401020266358947884) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1827031) (lf 1004417076045676564) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 7231889363602151653384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3244363) (lf 76972793659404) (lf 872488965)) (node (lf 417827) (lf 8855401004873196158992) (lf 8117459208518689669180) (lf 417827)) (node (lf 7047012421) (lf 113261912113206) (lf 7047012421) (lf 7047012421)) (node (lf 16175194347) (lf 115461539381296) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3219847) (lf 882786897804951572) (lf 86321394720907)) (node (lf 1417261) (lf 1116978477548699676) (lf 1417261) (lf 1417261)) (node (lf 63228026200147) (lf 9298140914424935563348) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147479) (lf 122608163848252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 981891932828155950) (lf 7305793452179133595690) (lf 1220629)) (node (lf 133053122240658) (lf 6715398563727063498796) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398278219) (lf 1004396184787566604) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 1099000918718709842) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 85771570872336) (lf 7248609328) (lf 51131384569877)) (node (lf 1548349) (lf 1135002771930906670) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 801731999512805414) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 1098953083654111240) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3408215) (lf 882782499758440460) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 9150341751067296202780) (lf 891820485338775620) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 12483035194) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129454063665) (lf 1004406082942500914) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154239495) (lf 878304191582781456) (lf 1098959680724336660) (lf 3154239495)) (node (lf 1433647) (lf 783718697629237288) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 860264503768612872) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 107764958167108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 927848737836482614) (lf 97863514603568) (lf 5838921751)) (node (lf 31339772796967) (lf 1135001672419278892) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 936825694683004940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 630578717843881992) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 774698304234946576) (lf 9002902918560800620594) (lf 121506840682637)) (node (lf 103916399599773) (lf 8855364992568851546158) (lf 103916399599773) (lf 103916399599773)) (node (lf 2007269) (lf 1004418176765280294) (lf 2007269) (lf 2007269)) (node (lf 3162411) (lf 7453331357280361742344) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 7231889370199221420052) (lf 2751602697)) (node (lf 31339370061863) (lf 963856087936040988) (lf 9002947965552190685254) (lf 31339370061863)) (node (lf 114912858267791) (lf 131955220676686) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 882806688410271800) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 963877533110681628) (lf 828753597881057318) (lf 44533509398537)) (node (lf 26941189365801) (lf 100066832859176) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 1004406080123928584) (lf 14295916693) (lf 14295916693)) (node (lf 8255332443) (lf 108864469794886) (lf 8255332443) (lf 8255332443))) (node (node (lf 1515671) (lf 14631329882) (lf 945859281344233520) (lf 1515671)) (node (lf 66524279136309) (lf 119858310889516) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441811996) (lf 1004396185324437524) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067553) (lf 666607518889443336) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 7822203192758487072784) (lf 7748515317645549535288) (lf 221207)) (node (lf 1441222253529727024) (lf 954863182198259764) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 8121098345) (lf 882810541734133802) (lf 8121098345) (lf 8121098345)) (node (lf 3424565) (lf 891787499989942280) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 747674510937079820) (lf 1106053)) (node (lf 1318945) (lf 9297996761853464100880) (lf 101162318364728) (lf 1318945)) (node (lf 5839118407) (lf 1135020364117164084) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314408036) (lf 105015977410608) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3539313) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 102816082665643) (lf 131951865233436) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192721) (lf 138554572243056) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641320661) (lf 909830485197799484) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570207763) (lf 1080958476085461027) (lf 936842186350526506) (lf 5570207763)) (node (lf 1466419) (lf 954855486422417448) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 122604674187272) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 990906273606893648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 945870276460675120) (lf 12550627475)) (node (lf 103916399648923) (lf 9298140892434703007788) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 1004423673115541524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 9002776794681489833992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 6936804511016068513804) (lf 4630618117)) (node (lf 15369347205) (lf 1116971880478933008) (lf 936852083566051388) (lf 15369347205)) (node (lf 7047012361) (lf 136351656640566) (lf 7047012361) (lf 7047012361)) (node (lf 16040943823) (lf 120952655151152) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743109) (lf 3359103) (lf 891794097059708948) (lf 95117487743109)) (node (lf 33538124898317) (lf 9298275991627431346204) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 9298239993616737894484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645083369476) (lf 1135014320159031342) (lf 9002893906963499352106) (lf 10182981059645083369476)) (node (lf 31339638579221) (lf 7822203208151649861676) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 801717705861644300) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 122610311331932) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 6346436645261274316816) (lf 7231952437086679138354) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 8043618181331607306286) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 860290894061338662) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 6936804508817045258248) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 891789699281633292) (lf 4765048839)) (node (lf 96218610196615) (lf 8855211860285916020764) (lf 936856481880997956) (lf 96218610196615)) (node (lf 981897982089117834) (lf 927843784262795322) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541456) (lf 1004411580500721714) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 828753594659766310) (lf 11745239183)) (node (lf 11142328842871013457934) (lf 7822203205952626606120) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327672045651) (lf 1004384089891045384) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466164280) (lf 107759388057668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1499287) (lf 1135014320695902262) (lf 882806686598234160) (lf 1499287)) (node (lf 101717107957927) (lf 7896026213243641315372) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 7305541231908302716936) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 7600833256674315042832) (lf 97863783481394) (lf 121508719730837)) (node (lf 103916332482716) (lf 963865984212058158) (lf 103916332482716) (lf 103916332482716)) (node (lf 7986815079) (lf 105014501376038) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 846751503716155400) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11342520455) (lf 3228003) (lf 882786895388868628) (lf 11342520455)) (node (lf 57728185999399) (lf 1134992876326256668) (lf 1098987168515031110) (lf 57728185999399)) (node (lf 131405532717199) (lf 14227865684) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1004413779926663224) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 1135014318951071772) (lf 846767996390572070) (lf 82209907429036952849072136)) (node (lf 3288719401) (lf 9150404808059149271080) (lf 3288719401) (lf 3288719401)) (node (lf 117112149942421) (lf 891817738707189768) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 122608834936902) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416360585) (lf 16107044931) (lf 1098981670956531760) (lf 12416360585)) (node (lf 8120639541) (lf 138550008840236) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 1004400583371014164) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056889) (lf 6567788562548890320904) (lf 1056889) (lf 1056889))) (node (node (lf 10551960966120767406094) (lf 9150368766067990708240) (lf 9002893914660080746552) (lf 10551960966120767406094)) (node (lf 565315) (lf 1080963973643681844) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 1004411579963850794) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 936823496263729160) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 765688909715030028) (lf 1138823)) (node (lf 270353) (lf 119856431841296) (lf 7674728343549600366652) (lf 270353)) (node (lf 118211393151111) (lf 117654187327540) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 122608700391472) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7231970434992514236436) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 9298086840443081441308) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027440272) (lf 8855392031758801862734) (lf 14027440272) (lf 14027440272)) (node (lf 136905641205973) (lf 1004418178241675324) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 1098971775351783466) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 981877084186689576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 860268902083624972) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 114356457824336) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 131954482479200) (lf 1098992666072973360) (lf 14698373275)) (node (lf 102816351084699) (lf 9150666019036560490540) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 81371108990996) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 882780298319101960) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122437) (lf 3211601) (lf 828739304229896204) (lf 1122437)) (node (lf 15302197380) (lf 6346436651858344083484) (lf 990895279094595644) (lf 15302197380)) (node (lf 7047094281) (lf 9150539923744552026166) (lf 7047094281) (lf 7047094281)) (node (lf 16040714415) (lf 14966128688) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3473791) (lf 936830093601931284) (lf 702640716170477700)) (node (lf 59927477755949) (lf 6862963506918730334248) (lf 59927477755949) (lf 59927477755949)) (node (lf 120410819158163) (lf 9298239996915272777818) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 113262784528436) (lf 93465736970282) (lf 117108525670547)) (node (lf 64324987412501) (lf 9150368781461153497132) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 846753702135431180) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 7248609375) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 92368640737296) (lf 7231970451485188653106) (lf 121506572230805)) (node (lf 4094074925) (lf 113261375242286) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 882796792805621798) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 7674674271766769500168) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 76973062553612) (lf 13355786375)) (node (lf 100617059360903) (lf 6862972507520915324956) (lf 9002956971651933814852) (lf 100617059360903)) (node (lf 1695823) (lf 1080966172667281466) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 105015306682418) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222791) (lf 1116999919636250640) (lf 945847186716229670) (lf 11745222791)) (node (lf 131403384971431) (lf 819747494782468136) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 765686709819359240) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 1099000917779185732) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 990893079265738800) (lf 12282159239)) (node (lf 135801968418983) (lf 9297978762848117375020) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 105012756578316) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 6272559592575707807752) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 774698307187736592) (lf 7305757431078695960632) (lf 8117414157133615939732)) (node (lf 138551150084252) (lf 9298140893534214635566) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040911047) (lf 122606687453222) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 7748515291257270468616) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11342585993) (lf 3260777) (lf 990873288056373268) (lf 11342585993)) (node (lf 57727649128457) (lf 819740900531290140) (lf 9003002014245277368400) (lf 57727649128457)) (node (lf 8781650092566125265038) (lf 119861129461846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1004423675531460664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 927848736896958504) (lf 891803992664358950) (lf 114908697059465)) (node (lf 7583703087) (lf 113260972589096) (lf 7583703087) (lf 7583703087)) (node (lf 14832803989) (lf 1004413776705437704) (lf 14832803989) (lf 14832803989)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319049) (lf 16644595832) (lf 945863679390810160) (lf 1319049)) (node (lf 12416639145) (lf 9150512896649229615148) (lf 12416639145) (lf 12416639145)) (node (lf 138553297944732) (lf 882810540257738772) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 7453232278088559411208) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 9664102416) (lf 891813888269008952) (lf 1564833)) (node (lf 1614019) (lf 963872580610506804) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 945860936517435434) (lf 7315742795) (lf 7315742795)) (node (lf 3309881) (lf 9002956938666584981512) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1098953083654602760) (lf 155653)) (node (lf 1826971) (lf 100065222246416) (lf 8117504242315940200504) (lf 1826971)) (node (lf 11953940565910645915652) (lf 14362001460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 93465736896554) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3309933) (lf 6936777493816350752788) (lf 5033271307)) (node (lf 101716168335497) (lf 9150422815860589019164) (lf 9003002015344788996178) (lf 101716168335497)) (node (lf 5436465169) (lf 131956025983066) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 122607895412792) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 1116999921246863400) (lf 990883184466690086) (lf 720655664502898824)) (node (lf 7583703085) (lf 136350717116456) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 990866691188293640) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732084829) (lf 111057654505546) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959660571) (lf 1080977173353726030) (lf 936857579513495600) (lf 3959660571)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 909808494965243924) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 9002758780282980319240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3457353) (lf 891789696731316236) (lf 1597587)) (node (lf 1319057) (lf 8855364976076177129488) (lf 9002893916859104002108) (lf 1319057)) (node (lf 1035945575395639430) (lf 1135039055815114804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 114362027737136) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605194) (lf 3506553) (lf 7674728321559367811092) (lf 9887652997286160605194)) (node (lf 1053937981860438154) (lf 963856088607408156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498644) (lf 122608163815484) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161240211) (lf 927848737299611694) (lf 7674692304856976687146) (lf 14161240211)) (node (lf 133603213598867) (lf 9298239969427482083368) (lf 133603213598867) (lf 133603213598867)) (node (lf 2040021) (lf 1004393985764278284) (lf 2040021) (lf 2040021)) (node (lf 1153060609606975708) (lf 122609640210514) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537319477261) (lf 1135043458626453624) (lf 120953259130928) (lf 33537319477261)) (node (lf 9224227824150620029082) (lf 11677368366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 765703202493775910) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 990866690986606600) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1220741) (lf 3293523) (lf 846753703007846412) (lf 1220741)) (node (lf 56628540203047) (lf 92369446043676) (lf 7674737355146901635140) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 9150666024534118629430) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926084186161) (lf 134148203995184) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171471) (lf 878297594512916496) (lf 990873288862040084) (lf 1171471)) (node (lf 103915460059277) (lf 8855211866882985787432) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056162730178) (lf 107764958093380) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 1004418178778546244) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 138546787147828) (lf 882803388063301680) (lf 1237015)) (node (lf 11363716799950966136882) (lf 954857684640104492) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675210) (lf 891789698409218060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 134153237332076) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 9150341744470226436112) (lf 882803390747803698) (lf 103914654638229)) (node (lf 8389107741) (lf 136351119769646) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 1004413778718703654) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 9002839845076273135624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 747678909252026388) (lf 13356032135)) (node (lf 1035927981128999046) (lf 10469408796) (lf 1098986069003436100) (lf 1035927981128999046)) (node (lf 131405666967755) (lf 116562057658446) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896947) (lf 860290895269298232) (lf 7986896947) (lf 7986896947))) (node (node (lf 26939175837705) (lf 10469531676) (lf 6936804525309719674918) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 92365419610152) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832804051) (lf 1004400582565707784) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 1237141) (lf 14362001443) (lf 891816085010481200) (lf 1237141)) (node (lf 9076653868811560468630) (lf 9150422824656682041388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 860278798225293332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 7305577260705321746440) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 6715398548333900709904) (lf 9002857885863061717048) (lf 270359)) (node (lf 3825606689) (lf 9298239972726016966702) (lf 3825606689) (lf 3825606689)) (node (lf 1108016365720617126) (lf 1004403883382341674) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326259) (lf 7453376393276635529224) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 9002677717688710758412) (lf 155659)) (node (lf 1564815) (lf 102264245534736) (lf 945857083797553208) (lf 1564815)) (node (lf 1026937276495052932) (lf 16643981364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1126030764498567338) (lf 122607492284464) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476770955) (lf 3457393) (lf 6936804515414115024916) (lf 11476770955)) (node (lf 32438747504683) (lf 117658213859356) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 16643981408) (lf 7584096337) (lf 7584096337)) (node (lf 112434528969722038816768052) (lf 882808887433527356) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155217544) (lf 878301994438541356) (lf 828755793683021866) (lf 936836693155217544)) (node (lf 62125695639569) (lf 8855364989270316662824) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248672326) (lf 122604674154504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366077) (lf 1099000918181838922) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 1080980471888609364) (lf 936859778536783920) (lf 10537361547)) (node (lf 11585104750433446281242) (lf 9150548925446248644652) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827023) (lf 945837291984273428) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 7305676339897124077576) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 76973062094860) (lf 1409359877)) (node (lf 11611218053) (lf 8855419019271705673744) (lf 891816087292264508) (lf 11611218053)) (node (lf 4765294601) (lf 116560447045686) (lf 4765294601) (lf 4765294601)) (node (lf 16175194343) (lf 115455096930352) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743115) (lf 3391869) (lf 882786898073387028) (lf 95117487743115)) (node (lf 33538393350187) (lf 1134992876326617116) (lf 33538393350187) (lf 33538393350187)) (node (lf 63228026216531) (lf 1080980466318442580) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 1098983325056270396) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 107214061436974) (lf 8117450191423830261802) (lf 46732801187861)) (node (lf 133053390676114) (lf 6862972516317008347180) (lf 133053390676114) (lf 133053390676114)) (node (lf 67626206978123) (lf 105012756086796) (lf 67626206978123) (lf 67626206978123)) (node (lf 1139548161054572732) (lf 120953259155548) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569869) (lf 702640713149677584) (lf 134148204068912) (lf 51131384569869)) (node (lf 4094124085) (lf 819750796135940142) (lf 4094124085) (lf 4094124085)) (node (lf 1925351) (lf 1004400584578973734) (lf 1925351) (lf 1925351)) (node (lf 3326231) (lf 801715507442368520) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 882782500026875916) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 9297915703657241051164) (lf 891820485607211076) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 131953878499386) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 882810542271004722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301985295) (lf 13087408144) (lf 6936741474914936373286) (lf 5301985295)) (node (lf 26941189349415) (lf 6715398561528040243240) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 630578720997998600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 107759119622212) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10256777044238822162438) (lf 107214598307894) (lf 97863783039024) (lf 10256777044238822162438)) (node (lf 11437512781245968695334) (lf 100067101294636) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956382669815962) (lf 1004417075508805644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 6789032397843495747592) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 6715389541134645952528) (lf 936846586007912498) (lf 121508719763613)) (node (lf 139100906021037) (lf 9150512897748741242926) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876165) (lf 990896932522786854) (lf 1876165) (lf 1876165)) (node (lf 3195179) (lf 7674692286165279014920) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 765693307493105684) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 981870486713958428) (lf 990900776652734534) (lf 26940786663433)) (node (lf 131405666967695) (lf 138552290541646) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 1004410481391730744) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 107212853477404) (lf 828753598149492774) (lf 82209907356971112272592904)) (node (lf 3288719405) (lf 7822239234749645635624) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206611) (lf 882810539452432392) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 108858631249990) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 786467) (lf 990895278289027120) (lf 10805747849)) (node (lf 3825655849) (lf 11543511084) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 105013292957716) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056893) (lf 9002677715489687502856) (lf 1056893) (lf 1056893))) (node (node (lf 221199) (lf 7895990169053459496976) (lf 8117450199120411656248) (lf 221199)) (node (lf 1441222253529727008) (lf 963870381587218484) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 66528037642281) (lf 882798991828877354) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 891787500258377736) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 765688905688498188) (lf 1138821)) (node (lf 2214830097) (lf 113259361976336) (lf 1098979471933636664) (lf 2214830097)) (node (lf 47834057990151) (lf 116554675683380) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824881924623630630956) (lf 122608163455024) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3178869) (lf 7748461254658811691028) (lf 11476885643)) (node (lf 96218878664843) (lf 136349911810076) (lf 96218878664843) (lf 96218878664843)) (node (lf 12396716473473078771728) (lf 138555109113976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104664576213) (lf 1004413780195098684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570453523) (lf 1080958476085649452) (lf 990885382684278826) (lf 5570453523)) (node (lf 32439284441139) (lf 8855392010868080934952) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650899) (lf 1098983321566609416) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672121417788) (lf 1004423677142073424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 990906273405468720) (lf 14698111123)) (node (lf 138001394393267) (lf 1080958476085887020) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 105013293416468) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 801715503818473480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 11544100996) (lf 1134986279256850448) (lf 936852083834486844) (lf 11544100996)) (node (lf 7047094341) (lf 138550679928886) (lf 7047094341) (lf 7047094341)) (node (lf 16040943791) (lf 122610311200816) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293082253) (lf 3383707) (lf 9002902902068126203924) (lf 95118293082253)) (node (lf 59927477723179) (lf 6420241649148895789096) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 1117010363385905238) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371454885892) (lf 107214597963828) (lf 891806191687614506) (lf 83418980840616371454885892)) (node (lf 64325255864371) (lf 7895990184446622285868) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 1004400582834143244) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 1098999268176199772) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 6420223621556246741008) (lf 7674674294856513683506) (lf 85837127663781805736230924)) (node (lf 33539064504349) (lf 837765194645454894) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 846767995786592294) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 7231952413996934955016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 936825695286984716) (lf 9597689991)) (node (lf 127005338443943) (lf 9150359765465805717532) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 9298122885732774887482) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17181843694) (lf 936846585403932722) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 846767993437683750) (lf 13892722831)) (node (lf 11142328842871013425166) (lf 783718700582027304) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132995624981) (lf 860278797419986952) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 122608700719172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1761431) (lf 13087752250) (lf 891813885987192880) (lf 1761431)) (node (lf 101717107957911) (lf 819749696624312364) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 630578721601978376) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 7822194185559232315408) (lf 1098976173398753330) (lf 121508719730829)) (node (lf 138551150198956) (lf 8855401021365870575662) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274567) (lf 122606687420454) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 846751503984590856) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907717) (lf 3309923) (lf 891794094777827348) (lf 9731907717)) (node (lf 57727112241161) (lf 6863008536317934354460) (lf 9002947967751213940810) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 131955623329876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 936853738202202168) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 107213658423336) (lf 7748515307749944885286) (lf 82209907429036952849055752)) (node (lf 26941189333009) (lf 102265856147496) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319253) (lf 891787499385962504) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980598971) (lf 1099000917913403462) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220745) (lf 16107724912) (lf 891820483057057840) (lf 1220745)) (node (lf 66524279119913) (lf 7896134299634698403884) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553297944788) (lf 1004403881905946644) (lf 138553297944788) (lf 138553297944788)) (node (lf 8657969249) (lf 6789149491433807593480) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 9297942718657935556624) (lf 7674737348549831868472) (lf 1319067)) (node (lf 581699) (lf 1135007169977434164) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 909820589593149482) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 936823496532164616) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 801717702841729036) (lf 1204359)) (node (lf 6509830161) (lf 9664462864) (lf 7748515319844572790844) (lf 6509830161)) (node (lf 127007486173319) (lf 1080981565829988404) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314358828) (lf 108858027065392) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3375481) (lf 846758100785922068) (lf 1155085)) (node (lf 102816082649227) (lf 7896161312436369653788) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 963883576398102606) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104664461525) (lf 990896933999181884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 107214061076526) (lf 9002812842170206535722) (lf 14161191059)) (node (lf 92487031319405306755432466) (lf 1080956277062631464) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 666609717040283660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 122609506025552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 136352529055840) (lf 990907372917112880) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 9298239971626505338924) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 122605479493652) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 891787497708060680) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 828739304498331660) (lf 13221568645)) (node (lf 15302230148) (lf 6420223628153316507676) (lf 103361341620284) (lf 15302230148)) (node (lf 1477237857751449668) (lf 8855401025763917086774) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 8855513644349823500462) (lf 12818677808) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774698310208405636) (lf 3506559) (lf 9002947938064399990804) (lf 774698310208405636)) (node (lf 59926672416781) (lf 94569274638376) (lf 59926672416781) (lf 59926672416781)) (node (lf 133604958691475) (lf 1117024657037197408) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 936856481008582724) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 117660831105076) (lf 1098971775352242218) (lf 10537312389)) (node (lf 33538930286613) (lf 9297942734051098345516) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139035) (lf 1004406080392364044) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007711) (lf 14966161512) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 7600815242275805528080) (lf 846774593728774194) (lf 103914386186381)) (node (lf 4094074909) (lf 116559910174766) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 7748461248061741924360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 747678905225494548) (lf 11208351879)) (node (lf 127005875364007) (lf 95667980976156) (lf 990899677141106756) (lf 127005875364007)) (node (lf 44535523139655) (lf 1116994970223116346) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843664) (lf 122607492726834) (lf 17181843664) (lf 17181843664))) (node (node (lf 13892706439) (lf 878294296783290396) (lf 91266444820518) (lf 13892706439)) (node (lf 131403384971407) (lf 837761893560385576) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 1004396184519131144) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018101) (lf 909835982755938374) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 13825064995) (lf 101162049536048) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 102266124582956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 76973062479884) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 666607514862911496) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 8855211853688846254096) (lf 7674692312553558081592) (lf 8117414157133615939724)) (node (lf 1564859) (lf 1080959575597514798) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1098983323579875366) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 8117450172732132589576) (lf 3244337) (lf 3244337)))) (node (node (node (lf 756683911430455428) (lf 3309929) (lf 81370840170516) (lf 756683911430455428)) (node (lf 57728185999369) (lf 9297978754052024352796) (lf 114356457898064) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 14362083414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 105015709335608) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 954870334661230632) (lf 909818391173873702) (lf 88520417976457)) (node (lf 62125695688721) (lf 116559507521576) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416773) (lf 936823495659749384) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171))) (node (node (lf 1515681) (lf 16912449571) (lf 990899676335603760) (lf 1515681)) (node (lf 136901614297257) (lf 9298086849239174463532) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297895580) (lf 882786897200971796) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249050865) (lf 7748380183268449107976) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 954842291477315600) (lf 891813888537444408) (lf 1826977)) (node (lf 1630403) (lf 102261024309300) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1004418177033715754) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 990866691792273416) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 666609713886167052) (lf 286725)) (node (lf 1237135) (lf 819734303461523472) (lf 936849884542795832) (lf 1237135)) (node (lf 125358554259650) (lf 14630469684) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 122606955888682) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3342701) (lf 7231925398996240449556) (lf 5033517067)) (node (lf 12416524425) (lf 9297996768450533867548) (lf 1098993765584797778) (lf 12416524425)) (node (lf 62128917192783) (lf 136354072559706) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 1098983324787834936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 1135014319756378152) (lf 91266713714726) (lf 936828446616682632)) (node (lf 62125695672337) (lf 138549740404776) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206549) (lf 1004423672310235144) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084797) (lf 122609103339594) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 1117005970372755534) (lf 990900775847247920) (lf 6107144219)) (node (lf 33539064487979) (lf 9298113870836938735660) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1004413777510744084) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 765686706665242632) (lf 3195139) (lf 3195139)))) (node (node (node (lf 873778601320824964) (lf 3162443) (lf 936825693676109836) (lf 873778601320824964)) (node (lf 319523) (lf 954842292282884112) (lf 7674737350748855124028) (lf 319523)) (node (lf 8486466157489704943750) (lf 102266795671606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 114355585286192) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 7748515297854340235284) (lf 9887652997285959254020)) (node (lf 1053944578930204810) (lf 9298122869240100470812) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 50033618231379) (lf 981901273442500692) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980628) (lf 105015977803836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 954870335063883822) (lf 846770195413827626) (lf 14161436819)) (node (lf 102266796662930) (lf 9298275998224501112872) (lf 102266796662930) (lf 102266796662930)) (node (lf 16644751572) (lf 860280996711710732) (lf 16644751572) (lf 16644751572)) (node (lf 1153060609606975676) (lf 115455969452114) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537050976269) (lf 6420169578360718196752) (lf 120953527566384) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 95663954493486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 105014500917286) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 74773770403848) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 7305793435686459179020) (lf 13221666949)) (node (lf 56628540137479) (lf 7822176177757792567324) (lf 7748524331441874059332) (lf 56628540137479)) (node (lf 12175256455500754599946) (lf 116560715481146) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722499121) (lf 134155384815664) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154255887) (lf 107212047810576) (lf 9003001981259928535060) (lf 3154255887)) (node (lf 12684992653) (lf 9150359772062875484200) (lf 12684992653) (lf 12684992653)) (node (lf 8043744303020015894674) (lf 120959097626716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440393833) (lf 990899676537126980) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 138551552344116) (lf 936846584397054000) (lf 3691175955)) (node (lf 11363716799950764785684) (lf 94564442865708) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8191345281055680184474) (lf 1004411577950584844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 134155384815724) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 9297915697060171284496) (lf 9002893911361545863218) (lf 121506840682645)) (node (lf 33538661785629) (lf 138550143057966) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 936839988334166054) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7231970428395444469768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 9002758786880050085908) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 927827290380206108) (lf 909835983359918150) (lf 1035927981531652230)) (node (lf 114912858300559) (lf 119860592590926) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 1004406083345154104) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 13087506460) (lf 7674674288259443916838) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 1080956277062271016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 860290892048072712) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 990900776048754758) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376969) (lf 14362894422) (lf 909830483788398640) (lf 12416376969)) (node (lf 1515577) (lf 113261241024556) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1004393986301149204) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067577) (lf 7748299118475156291592) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 95667175669776) (lf 7305793459875714990136) (lf 270351)) (node (lf 8657510449) (lf 12214255668) (lf 8657510449) (lf 8657510449)) (node (lf 7584161895) (lf 860290894329774122) (lf 7584161895) (lf 7584161895)) (node (lf 3375413) (lf 7674737322161552801800) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 747674507178983436) (lf 286739)) (node (lf 1826959) (lf 837748701971038224) (lf 9002956965054864048184) (lf 1826959)) (node (lf 1026937276495052932) (lf 16912449588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478765) (lf 105015708942384) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3482023) (lf 7231952420594004721684) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 119857237147676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 16912449632) (lf 6510223377) (lf 6510223377)) (node (lf 112434676543674628493180980) (lf 1004410481660166204) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 927848737165393964) (lf 846770192460939306) (lf 1204243)) (node (lf 7583703057) (lf 9150512894450206359592) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856248672278) (lf 105012488142856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 945870277333106768) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 117660831187030) (lf 111057654333488) (lf 12550643867)) (node (lf 11585104750433446215706) (lf 9298122878036193493036) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450695248) (lf 1004418175557320724) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3318163) (lf 765686710423339016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 1098955282677366796) (lf 4630585349)) (node (lf 15369347241) (lf 9298140877041540218896) (lf 891816087560699964) (lf 15369347241)) (node (lf 7047094343) (lf 12214599734) (lf 7047094343) (lf 7047094343)) (node (lf 16175194319) (lf 122609640030256) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293049483) (lf 3416479) (lf 9002893894868871446548) (lf 95118293049483)) (node (lf 26941055131661) (lf 9150666010240467468316) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033618214931) (lf 1117009263874277460) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896951) (lf 1099000917242314812) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182836931262867980292) (lf 1080971124630487086) (lf 882798992432857130) (lf 10182836931262867980292)) (node (lf 1089973376620322962) (lf 95669054717996) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626072694859) (lf 76972189679628) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 122610311299164) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85835946946058649289785356) (lf 8855139796094808195088) (lf 134148204101680) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 8855256906177794457646) (lf 4094124077) (lf 4094124077)) (node (lf 1990887) (lf 860288695038050342) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 801715507710803976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 9002893890470824935436) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 774704901304713244) (lf 9002902928456405270596) (lf 88859811120685952352403462)) (node (lf 120410416439435) (lf 136351925076026) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991998988336) (lf 882803389875388466) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 927848735286345744) (lf 765703203097755686) (lf 9731956875)) (node (lf 26941189349391) (lf 6862972514117985091624) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 1004379691844468744) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950943288) (lf 122608700686404) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237139) (lf 1080971125167358006) (lf 1098976173398310960) (lf 1237139)) (node (lf 11437512781245968695318) (lf 7600878308063751618604) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810525) (lf 945832893937762316) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 6936606350433440595976) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 6862963493724590800912) (lf 9002947954557074407474) (lf 103914386137229)) (node (lf 139100906021021) (lf 8855392014166615818286) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 990883183862710310) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 7748479262460251439112) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907719) (lf 3162467) (lf 828743699055116308) (lf 9731907719)) (node (lf 57727649128487) (lf 85768349843484) (lf 9003002008747719229510) (lf 57727649128487)) (node (lf 131405532717255) (lf 117661971955796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1004411580903374904) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429028706310520840) (lf 1080971123422527516) (lf 7231970444888118886438) (lf 82209907429028706310520840)) (node (lf 26941189365777) (lf 819747497601056808) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330785941) (lf 882780300131205128) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 122608834904134) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 1597536) (lf 103361072824368) (lf 12416458901)) (node (lf 8120639543) (lf 131952938975276) (lf 8120639543) (lf 8120639543)) (node (lf 121510733455517) (lf 81370236190740) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 6272640657369000624136) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 783705506442493968) (lf 882806689014251576) (lf 778267)) (node (lf 1441222253529661472) (lf 981884780365135924) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7584161833) (lf 1004410480452206634) (lf 7584161833) (lf 7584161833)) (node (lf 3408183) (lf 9002902895471056437256) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 6789167508031340363788) (lf 1204357)) (node (lf 270365) (lf 116557896908816) (lf 1098979471933669432) (lf 270365)) (node (lf 98531217821735768159698950) (lf 1080980466318344244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 107764957872176) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3277173) (lf 828743702276407316) (lf 13624369291)) (node (lf 129204361732267) (lf 138548935098396) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595473) (lf 8043735292514105196622) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028069) (lf 936852082962071612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 93465468076074) (lf 10134659219)) (node (lf 63225878470707) (lf 9150539916047970631720) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650887) (lf 1098953083654496264) (lf 16577650887) (lf 16577650887)) (node (lf 139105067245789) (lf 114356189388880) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 119859854442586) (lf 114356189265968) (lf 12550627467)) (node (lf 103916399583387) (lf 1116987273641721900) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450596896) (lf 81370840555540) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178765) (lf 828737101985349640) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 7305739392490930634764) (lf 9463472261)) (node (lf 15302230184) (lf 9150666003643397701648) (lf 945859282820808764) (lf 15302230184)) (node (lf 5436383241) (lf 927841585239539766) (lf 5436383241) (lf 5436383241)) (node (lf 16040911055) (lf 12818645040) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 3408255) (lf 909808495569223700) (lf 95118293049477)) (node (lf 59926403964941) (lf 774711498374479912) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 1080983764853325914) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 107214866432052) (lf 936842188229836842) (lf 10537312403)) (node (lf 33538661834773) (lf 783720899605282860) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 860288693293219852) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 1099000919389798492) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 756683905725431824) (lf 828760194950823986) (lf 86322065875085)) (node (lf 68723570860085) (lf 8855274920576303972398) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 1004406082137194534) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 7305739390291907379208) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 9002947933666353479692) (lf 10134560903)) (node (lf 100616656707719) (lf 9297933718055750565916) (lf 8117513256112264724548) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 981886979791339578) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175186128) (lf 990896933328093234) (lf 16175186128) (lf 16175186128))) (node (node (lf 11745222795) (lf 107212048171024) (lf 882796790993518630) (lf 11745222795)) (node (lf 11142328842320922066958) (lf 8855220874082240544808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327135158341) (lf 747672311309844488) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125199416) (lf 1098986074036666436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 107214866743354) (lf 936849882931986480) (lf 12282159251)) (node (lf 135802102669491) (lf 8855256905078282829868) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 105012756545548) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 630578721870413832) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 7895981161854204739600) (lf 1098976173398786098) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 981880382721572910) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 105014501408806) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 7305793433487435923464) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92918464454789) (lf 3342691) (lf 936830091722620948) (lf 92918464454789)) (node (lf 31339370061833) (lf 100066027552796) (lf 1098989367538286666) (lf 31339370061833)) (node (lf 8191291231262545068174) (lf 136353669906516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1004418177973239864) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 878301994170105896) (lf 882796793409601574) (lf 79724190736521)) (node (lf 62125695688745) (lf 837761896110571560) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 1004411577682149384) (lf 14832804037) (lf 14832804037)) (node (lf 16846315739) (lf 936859779543466058) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515669) (lf 16643981347) (lf 909834881834975280) (lf 1515669)) (node (lf 8120639529) (lf 927836087681400876) (lf 8120639529) (lf 8120639529)) (node (lf 121510666338460) (lf 860290892853379092) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056881) (lf 6936723444023752441864) (lf 1056881) (lf 1056881))) (node (node (lf 1319063) (lf 819734300642934800) (lf 7748524324844804292664) (lf 1319063)) (node (lf 614467) (lf 12482723892) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1004413778987139114) (lf 7449976939) (lf 7449976939)) (node (lf 3178809) (lf 8117513223126915891208) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 828739301008605196) (lf 1597575)) (node (lf 794657) (lf 131951059927056) (lf 8117450201319434911804) (lf 794657)) (node (lf 1035945575865442498) (lf 119853210615860) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 122608834625584) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3408249) (lf 846758101054357524) (lf 24740957921293)) (node (lf 129205167055019) (lf 8043735265026314502172) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 981897974907617358) (lf 131955422773392) (lf 131955422773392)) (node (lf 9298276040563618513108) (lf 1004423675799896124) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 6936804527508742930474) (lf 12013723795)) (node (lf 102816619585683) (lf 1116985074618466344) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868629) (lf 1004384090159480844) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719037) (lf 990907373118521426) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 138551552344160) (lf 115455700910128) (lf 1286173)) (node (lf 138001260044443) (lf 9298276000423524368428) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 1098983322371915796) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 909801896485978120) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 7231970430594467725324) (lf 10000375941)) (node (lf 1368103) (lf 756690502795198492) (lf 1098981670956892220) (lf 1368103)) (node (lf 1477237857751449608) (lf 9150548930943806783542) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1974385) (lf 7248535600) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479523466) (lf 3539327) (lf 8117513229723985657876) (lf 774704907479523466)) (node (lf 59927477723149) (lf 7600833269868454576168) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 1135043453861691488) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 1004417079266902084) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 119859854393396) (lf 1098971775352274986) (lf 14295474325)) (node (lf 64325524332597) (lf 819749693805723692) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410684874907) (lf 882810539720867852) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 134153237332072) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 7822176171160722800656) (lf 9002857882564526833714) (lf 121506572230797)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 891803992060379174) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 8117396129536604045320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 7231871355800711905300) (lf 13355835527)) (node (lf 819750800968704134) (lf 8855220867485170778140) (lf 9003002007648207601732) (lf 819750800968704134)) (node (lf 100949364644900102929465358) (lf 1135009369001033786) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 122607492759602) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 878297595318222876) (lf 1098969576328527910) (lf 13892968591)) (node (lf 131403384938639) (lf 11274715176) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 105012487651336) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 1004413780866187334) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429905047) (lf 13826023502) (lf 101162317971504) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 7822257251347178405932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 122604942622732) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 6567707497755597504520) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 9150359758868735950864) (lf 7748479288848530505784) (lf 8117414155484147122316)) (node (lf 1564855) (lf 1116988373153349678) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1099000915765919782) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 882780300735184904) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3178861) (lf 81371108605972) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 102265050841116) (lf 1098992666073170000) (lf 89464347826477860678582280)) (node (lf 1712209) (lf 131955757547606) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 101162049855544) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697043081) (lf 963877533915988008) (lf 936839988938145830) (lf 114908697043081)) (node (lf 3288703017) (lf 119858042454056) (lf 3288703017) (lf 3288703017)) (node (lf 14295802005) (lf 1004417075240370184) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 990902975072010314) (lf 16846119099) (lf 16846119099))) (node (node (lf 1515657) (lf 16913031292) (lf 107759119401008) (lf 1515657)) (node (lf 16711622839) (lf 8043735273822407524396) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1004410478975811604) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 8117315064743311228936) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 79171280076816) (lf 9002902921859335503928) (lf 1269911)) (node (lf 1663171) (lf 1080966172666970164) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1004423674591936554) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 9003001974662858768392) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7231790286609372577804) (lf 548869)) (node (lf 1564823) (lf 8855256889685120040976) (lf 936849884811231288) (lf 1564823)) (node (lf 116561454579844) (lf 786484) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250155) (lf 1099000916034355242) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3285391) (lf 7674647256766074994708) (lf 9597722763)) (node (lf 101166412513416) (lf 113260167282716) (lf 1098999263142936668) (lf 101166412513416)) (node (lf 53331750412305) (lf 138553095848026) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 1099000916973879352) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155233932) (lf 878297596391964716) (lf 1098969576328986662) (lf 936836693155233932)) (node (lf 3288670225) (lf 7822347321140702724136) (lf 3288670225) (lf 3288670225)) (node (lf 134704470204565) (lf 105012488110088) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558109) (lf 111057922941002) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 108858631045168) (lf 6107389979)) (node (lf 32439015923739) (lf 963864884700430380) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 936830092729516052) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 6936741458422261956616) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3195211) (lf 990868890009862156) (lf 1089541)) (node (lf 352291) (lf 8855391997673941401616) (lf 7748524327043827548220) (lf 352291)) (node (lf 5436399685) (lf 7896044233139708969014) (lf 5436399685) (lf 5436399685)) (node (lf 7449731119) (lf 122609505796144) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605188) (lf 3187075) (lf 8117450179329202356244) (lf 9887652997286160605188)) (node (lf 1053944579064422538) (lf 981870487116922908) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63227757764691) (lf 8855419056655101018196) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982748884) (lf 103361341546556) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 9002857878166480322602) (lf 7748434236364146507923)) (node (lf 133053390700723) (lf 783720896652492844) (lf 133053390700723) (lf 133053390700723)) (node (lf 1794139) (lf 765688908842614796) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 122609640243282) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 702640710196887568) (lf 1098999263142838320) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 1080959575597154350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 860285396503117862) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 74774038839304) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3359063) (lf 7748515293456293724172) (lf 1613957)) (node (lf 88859811120685952419553314) (lf 8855193845887406506012) (lf 8117459212916736180292) (lf 88859811120685952419553314)) (node (lf 12175328513094792527882) (lf 119859250413626) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084153393) (lf 1004403883919212594) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 81371109064724) (lf 5301739535)) (node (lf 103365704237196) (lf 9297933724652820332584) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929188018558074372242) (lf 12818645087) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926621122665) (lf 1004423676336767044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659603) (lf 13087719478) (lf 990889780730806320) (lf 5838659603)) (node (lf 1499191) (lf 1080958476085526572) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 909804096918732812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 6124949611188743929864) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 6420241635954756255760) (lf 7674737345251296985138) (lf 103914654638221)) (node (lf 68723570810909) (lf 927837187193028654) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 1004417077253636134) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 7305757404690416893960) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3490145) (lf 765693303735009300) (lf 1122313)) (node (lf 1384489) (lf 954848888547082268) (lf 936857581124190278) (lf 1384489)) (node (lf 131405666967751) (lf 13825212494) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 882810542673657912) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 927848736091652124) (lf 8117396146029278461990) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 1134999473396023336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 846751503112175624) (lf 16443416787) (lf 16443416787)) (node (lf 8389615675) (lf 1004423676470984774) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237129) (lf 14630469667) (lf 936852081955274800) (lf 1237129)) (node (lf 3825655861) (lf 116559775957036) (lf 3825655861) (lf 3825655861)) (node (lf 105181121531399715726983196) (lf 860280997248581652) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067569) (lf 666607518621007880) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 7600842263873569800208) (lf 7674728341350577111096) (lf 778273)) (node (lf 1441184869865881632) (lf 927841584031383604) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7584161893) (lf 1004406082405629994) (lf 7584161893) (lf 7584161893)) (node (lf 3391797) (lf 8117459179931387346952) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 6936723446222775697420) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 8855274904083629555728) (lf 990893080071340088) (lf 8191210140627507527822)) (node (lf 1630279) (lf 113256140750900) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 122607894986800) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3506545) (lf 7305739396888977145876) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 10469769244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965201) (lf 136355548954736) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 1004411581171810364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 963877534184423468) (lf 882798990016774186) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 7896161319033439420456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104422856248573974) (lf 74774039224328) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 1004418179583852624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 1098989367538040880) (lf 14698127515)) (node (lf 103916399648939) (lf 981879283209945132) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 990873288258060308) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 765686710691774472) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 9002812825677532119052) (lf 1409392645)) (node (lf 15369314437) (lf 1080943082923098128) (lf 909830485801779260) (lf 15369314437)) (node (lf 5436399625) (lf 131953610063926) (lf 5436399625) (lf 5436399625)) (node (lf 16175194287) (lf 120959097602096) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3539325) (lf 7674737328758622568468) (lf 86321394720901)) (node (lf 59926672416811) (lf 9298239962830412316700) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438020456222141603906) (lf 1135023662652194900) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798647) (lf 891820491177246788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 1116999921649516590) (lf 882798992701292586) (lf 10182981046450943836164)) (node (lf 33538930286643) (lf 7600842279266732589100) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 122604942131212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 120953527591004) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 9297861653864642740240) (lf 6936804531906789441586) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 1004403883113906214) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 9002812823478508863496) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 891789699013197836) (lf 2617434119)) (node (lf 100617059377319) (lf 94568469331996) (lf 936856481612562500) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 138550948364346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991730552880) (lf 1004410480989077554) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956871) (lf 954870333050617872) (lf 801731996492890150) (lf 9731956871)) (node (lf 61026049810471) (lf 95668786282536) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 666607518017028104) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 107764958199876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237127) (lf 1116999922186387510) (lf 846777889042399280) (lf 1237127)) (node (lf 11437512781245968597014) (lf 7822239236948668891180) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555817045) (lf 1004418175020449804) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 7231754255613330292744) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 94567664025616) (lf 990889781536456754) (lf 121506572181645)) (node (lf 139100905906333) (lf 9298113871936450363438) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449944167) (lf 1004423674323501094) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 8117414143935113560072) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 846758097833033748) (lf 92918464454791)) (node (lf 31338833174537) (lf 1080949679992504348) (lf 108858899759174) (lf 31338833174537)) (node (lf 113813078204559) (lf 119860995244116) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 909828286174543928) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 1116999920441557020) (lf 7674692302657953431590) (lf 82209907429036952849072140)) (node (lf 62125695688749) (lf 8855256902879259574312) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319301) (lf 1004410478170505224) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599019) (lf 108858899685446) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319061) (lf 16107044899) (lf 103361341259824) (lf 1319061)) (node (lf 3825639465) (lf 136350985551916) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 122605479002132) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 747672308155727880) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 8855220860888101011472) (lf 882806689282687032) (lf 188431)) (node (lf 1441222253261226016) (lf 100062001020980) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 8121032745) (lf 891806191083634730) (lf 8121032745) (lf 8121032745)) (node (lf 3424567) (lf 9002920909869565952008) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 6936741460621285212172) (lf 1597573)) (node (lf 6509830173) (lf 117657408552976) (lf 7305793462074738245692) (lf 6509830173)) (node (lf 127008023109831) (lf 1135023662652096564) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 107758515421232) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3309941) (lf 9002839851673342902292) (lf 13624500363)) (node (lf 102815948431499) (lf 7896134290838605381660) (lf 102815948431499) (lf 102815948431499)) (node (lf 16107839694) (lf 954876377143345230) (lf 16107839694) (lf 16107839694)) (node (lf 139104933028053) (lf 945860937725395004) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 1116999921515298860) (lf 93465736511530) (lf 10403094675)) (node (lf 92484965266054652776169490) (lf 9298113868637915480104) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430036119) (lf 1099000913752653832) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245757) (lf 122609505992784) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 114356457701424) (lf 14698111115)) (node (lf 138001394393259) (lf 1135001672419639340) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 122605479460884) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 846751500763267080) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 7674674273965792755724) (lf 10000343173)) (node (lf 125355869667460) (lf 9298239956233342550032) (lf 9002956967253887303740) (lf 125355869667460)) (node (lf 7046995977) (lf 9150512902146787754038) (lf 7046995977) (lf 7046995977)) (node (lf 16040911023) (lf 6980100144) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 936830093333495828) (lf 6346382602072256233604)) (node (lf 33538393350157) (lf 6715389554328785485864) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953392339) (lf 1135026961187078234) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 1597492) (lf 9002947950159027896362) (lf 14295408787)) (node (lf 64325524299827) (lf 8855220876281263800364) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 1004403881369075724) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 12818677864) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 6862945479326081286160) (lf 9002839868166017318962) (lf 103914386186389)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089999768121016514) (lf 882810541465698342) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3359007) (lf 7453313342881852227592) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 9002956940865608237068) (lf 11208302727)) (node (lf 127005875314855) (lf 783712100559470620) (lf 945863680867319876) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 9298140900131284402234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541456) (lf 1004423675128807474) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 936839987327270950) (lf 13892706443)) (node (lf 96218744414351) (lf 9150368779262130241576) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1004393985495842824) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 1098986069003329604) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 1080971125435793466) (lf 945857082320945200) (lf 14429642899)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 122604942589964) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 6124985639985762959368) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 8043555114444149587984) (lf 7231970454783723536440) (lf 8117288054694580748428)) (node (lf 1135011022429847708) (lf 8855419035764380090414) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6912794663) (lf 91266713640998) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 7674728314962298044424) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11342520453) (lf 3211625) (lf 945837291111579668) (lf 11342520453)) (node (lf 57728186064937) (lf 7822239228152575868956) (lf 945870277937086544) (lf 57728186064937)) (node (lf 8781650092566125297806) (lf 138552693194836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 990893079467360312) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 878304193193394216) (lf 9002893904764476096550) (lf 114908697059469)) (node (lf 3288719377) (lf 8855274917277769089064) (lf 3288719377) (lf 3288719377)) (node (lf 16443482325) (lf 909801897895477256) (lf 16443482325) (lf 16443482325)) (node (lf 16846315707) (lf 1004417079669555274) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458889) (lf 16643981379) (lf 936856480001851440) (lf 12416458889)) (node (lf 11511308765289750364200) (lf 8855364991469339918380) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1135028616763703452) (lf 1004406080929234964) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056865) (lf 7231871349203642138632) (lf 1056865) (lf 1056865))) (node (node (lf 1319055) (lf 837748699420852240) (lf 8117459206319666413624) (lf 1319055)) (node (lf 680003) (lf 954865381221548084) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 936842187357421610) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 945830695518486536) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 846753699786522636) (lf 1204363)) (node (lf 1319069) (lf 136349106503696) (lf 882808888037507132) (lf 1319069)) (node (lf 963883583311200390) (lf 131948912312372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 111057050353712) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 9002857866071852417044) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 954848889352650780) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131955422773392) (lf 1117005965339394126) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135043461982863588) (lf 105015977771068) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 878304193596047406) (lf 828755797172748330) (lf 14161207443)) (node (lf 133603213631667) (lf 1134999473396383784) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761493) (lf 860278797688422412) (lf 1761493) (lf 1761493)) (node (lf 141304224522429) (lf 1004423677276291154) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537051025421) (lf 1117024662070427760) (lf 115455969345584) (lf 33537051025421)) (node (lf 7010609527555859234970) (lf 819750793317351470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1099000914557960212) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 936823494652854280) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155205) (lf 3227987) (lf 7305757406889440149516) (lf 1155205)) (node (lf 30239724216359) (lf 6715371533333206204444) (lf 1098981670956924988) (lf 30239724216359)) (node (lf 58829979639883) (lf 1080963973644025910) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722695761) (lf 14966161456) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 878287698908119056) (lf 945837292588253204) (lf 774704907278172292)) (node (lf 12684992683) (lf 7895981175048344272936) (lf 12684992683) (lf 12684992683)) (node (lf 120410953375891) (lf 9298276037806919712880) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 945863686705791044) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 13087014964) (lf 828760191729549360) (lf 14295408773)) (node (lf 64325255864341) (lf 837764092583641132) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 882782499154460684) (lf 138003407855771) (lf 138003407855771)) (node (lf 974943) (lf 134148204068959) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 756683908678221840) (lf 7674728338052042227762) (lf 121508719730843)) (node (lf 4094009373) (lf 11677728814) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 1004411579695415334) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 828737105206640648) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 7748380189865518874644) (lf 11208417415)) (node (lf 1035927981531660455) (lf 9297942725255005323292) (lf 107759388131396) (lf 1035927981531660455)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 107212853116956) (lf 801732000116785190) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 954855485616848936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 74773166424072) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 1004417079401119814) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659209) (lf 14227767331) (lf 1098979471933243440) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 837764095133827116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1098983321835044876) (lf 68725987057693) (lf 68725987057693)) (node (lf 1827007) (lf 6936642379230459625480) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615890572) (lf 9297933711458680799248) (lf 846777891995222072) (lf 8117414157133615890572)) (node (lf 1564847) (lf 1135002771931267118) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 105014769352746) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 882780301003620360) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006739467) (lf 3244397) (lf 1098959680723877908) (lf 1006739467)) (node (lf 12416524455) (lf 837755299040804892) (lf 1098992666073202768) (lf 12416524455)) (node (lf 6510223439) (lf 138552827412566) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 105015709368376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817677) (lf 981891932425502760) (lf 945847188192903206) (lf 114909770817677)) (node (lf 26941055115281) (lf 11275075624) (lf 26941055115281) (lf 26941055115281)) (node (lf 16443416725) (lf 945830694914506760) (lf 16443416725) (lf 16443416725)) (node (lf 9298289549712696230074) (lf 1004423676739420234) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302433935496) (lf 963883583041880142) (lf 107759387836464) (lf 828750302433935496)) (node (lf 16711622825) (lf 954857685445673004) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 891794096455729172) (lf 794719) (lf 794719)) (node (lf 141304157634800) (lf 747672311913824264) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1269903) (lf 1080943082922737680) (lf 909828286778523704) (lf 1269903)) (node (lf 1728707) (lf 1135009369000722484) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 105014769811498) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 74774039298056) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p34506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c11b525589b249529e2c4e109b2495a428c197019a083a424c76f0b0614bc252885110a622cc456885f109216440f1850ca7871dbc2ae93b3042e21ac0d787b590221ed29d0c21d274114be0c386eb094a14ba9e0c22302fd4efe37983a08b2b15fc2ca440b8076102a9dec5890a494eee31586290b6d4ee61ee815106b54ede0c48024a76b218c44fc8a1113d4ece2bf82170aba16429d8c0b303b94ebe7e88f53034a3d9a3cfc5cb0f3d4a0e862925d09ae4a0a9d6c7450e9a1c8a263c677098d4eae0c580ad03a94ea63bd8724a203419488084d721ed4e9e6cf8f2909ae3b6291bd09f246e135c91153a5a30241fc26b91a0898f049426353a38ef64c6c9c785b6a74315fc3bb8591264a0fb21d1c3db07454e7e0f981fd02fd4e762fd80810b420a3443a87d190061f429cdc1fb041205fa9ccd38b272f087c0fe81d8a72b046c264539380ae098a9c8c5870b12130a9c7c5df0bb61d829c6c29107410c661148318a717087c0bf538987fe046c26353878de60e8a9c2ca93075e313298dc77b26354e0e1ff84c6911305441b047d38c9e22243e943a587b60e929c0c3db0de60e929bfc18d03b54df630480970549410e3b286810e2140ae11080b3020d0b961ef82e4a02f172411d5013a026406480b82af2085406694682ab2031404e809901f056640aa9bdc2e126f318dc31985b6a6ef089c040828e8f930ad43e4537584fe0d7c132537390ee1e529b8d3711f2a039480e537181ce03a47a5536f990632442a88c88a02309e41359010a6db3e047d3826d1ffd4dae3b38710a6d34354139917ca6cf0f6c334866d074d4d96018935ca6c70f6c334866d07414d861138085051d4d7e1629354a6bb170c20147c98b8617ec1f88227010200c414787c90805206e42e881aa6b7172c0238238a6b3172434f47a790ba1e9a9abc03f04654d5601f823aa6a71c847fec4f70d413fd61f881a725d64c543e6c81d0f53200c3d4479f808e08da37fcff51ffa13547ed46e38b4a169c37f46a78bc21a9a356c12b035d0516248821b0ee615fc31180c50706217c43288b3111a1edc3e988b10f3e222c9a882d301de03c4326864f051217540258081005217ec2dd828f0f9e1f3442e88990f1621c43e0800f0b42092c0a286ad03e21d040c086e307494d4631182fb018a0b429a7c0d1020d4d363b583eaa69715fc3b984910b251cb605980ad0e5a016c012534981ca286a9a3d021058a4582985c08126154d162e0870b0c314d0e3ee87a4a68303043bc8760a67f0fec2c5858908494cf6042828c8fbb229c3ee410b96d6183c6464105821607dc082533b808608e240ac12509951e4e3c98814a673009495c832106bd4cde01f8236a66b02342285333900a4cc645987d2a65f2184376c8ad0f5d030637786ed0b6d02f605e801301814cb60468452a6571bc42b7872888ef162c06e8476a653023422a53278afe08749908593264b2034433c86910cd4c8e1b59321843a0fba98fc6eb030e0e2a98ec3db0df64c6e3148760a6331a5c39353178cee049419441df8cce16dc35a86a283bb07740f981dea60b16849828618a62b0ce4270810f02651e4e45487928caf18bc32b531381fa02e2988c6f30ec14c3e3bd8722a61b1c2430c530b8052039405053098b52168c21053078b424c1643e88a710d94c0e38484df0d194c062fc8614a5ff17ec15a8614a5fb1c2c0b652fb872a083a97cc0fd01754bde30c92f5902e21fe44c887ea5e31c2c34647c9a5e21f22979c6c102ba0d7a412c82525e3229c40952ef8c7a126a976c16b02be083a975c5c50066138420152e989b20444099479d81e222ac456879ca5cf18b432b52e383ee07d4172875506c1196e31782e48c371bc42a3461787fa4b8a2ccc05f04c505b630d85990c2d05860b68161041d195632a87470cb54b962fc8618a5c7182404b8452822f1bec1d04115822e045410752e184fe08ca96fc7dd114e224a23bc63908ed4b761ef82e2a523162c31c847a8e5b06d40e080ad041e0454948472b8e561d0c3965291817200940da81c125211f162c584768f231e443e252cfa59e1f2296dc7410c9e22c4444c8b31111207e45388248f071e0c40f482d87f220b243bc8a70f9121060a9820e8f131e2442047878f0e21da96cc3f909fa101a204c3f90b96102296bc829113220fa96ac78d0f9d4b4e30c92d1904a4b3e453887ca59b186430a87670c9d1efe45487bea597172c92f482d8b8e141c20542df87be0b7a3c6c78d10594b261fc840a8f7b229c3de52c787f210223efc7df258b22643e652c3823613a40a052c190ca4afe446879ea57b088405781d6a577055c0ad8024a57305640aa8024a56f053c0a68024a56b1bc40c78546a567031417b80f08d4f018c131407582320ca2037c06f00ea0092350c6a70b4e1a82578c37106ce0dbc57852b18c92191490852af82324ab63368328a55707d40fe81daa553062c0c78454a54f06340c5929ea54b1d2c3a481b9038a083a951c01d0b5e0992950c1f703fe076a94bc5ad063e0992496d297125a0bdc46b529f823200942da832aa53b4a74322863f22d94a768b7864924754a6694c929b8916120463352999912123450e529785f20c3446152958e961d24949c05b2523017c107440d80821032947c03d02814a3615e82b90566404a945c21d07d5) (ReplayFast.packedGroup 6 0x5162a33c0310149519630382a6a8c71bec1d247a3818a188c3d1546183060ebc0d846258426516c1db8624a8bf031417b80eea8bb010c0bf545b8abe1da42c9414585f60512a2cc291115e515e3a783a4a8ab1b9c1c654538b8e4b22a28c21d0eee1652420c5891081513e4118864a89b04ec09a802490e321c4a25c84b0a1d5126068943880830104203544785be0b9431982a4a88b4b042ca544380f2088ca1c9441840a05faa1fc2950c1550f695c8360a877032c22f52b38dfa152a44ac0b101560092389c4110d5f1ac40a4850e8c4b1b9c0c1855f0ed2085c2bf885f10c21fec3768895071a0e2c0d781b10e261c4495980810bf61984087861510fa21dc3ee87bb051a0c64357862510dd50e603c94378446040aa1ac15106bd50ce17b80c5285d50c601e80b8a85f0fb4a0c80ee86471bdc0c88323074d22be14892dc8f6b1ed4457542d81a60422a15c0d1205550a602b8260a84f063c2a454258bc2108aa11c21f027a075aa10c1990dfa1522a0dc2152835507ea0a941d901a219c2ca541b8eea0fb2a0cc7a11019505e06892dca82b1ddc1f65413807208e2a08d32f0361503e06893faa81b1ddc1f6940ba64a164aa04c08d017d501e3788548a80b1884a01c41108bd50060b3820ea7ff4d7403d488f90ce223a9fec0d105224fee31792dca7f318e496e53f78c4e0b4a9fac0d100f54f761629356a73b1e2440c538d912a21829bdc80d10ce43ca9bac81b0f6d1f463e887b8a6bb014c02a820e91231e2c3db47a381de19343d18890a67b18b423c5339807208ca991c4d520e14c6e7a48fa7056a3e1298cd02923520ad488a531581aa0b7a986c62f05c12006400886aa6171fec1c55303824a19dc19552e38022006c0a052b38e221704389414587b60512396c03d0e590b761ef82dca033089c9ce4ff5a6ea098245ec3dd26712126354884891130f7444448bb87be4dea45cc2b7203116463b78590916f170498148b58b824c32459c3db27b921462c388508a5f160429748ad8dde4c6a455c3df271922a61f8935c914f00cc7fa48a18bfe4cf244cc2b5261522360fc92e290d31ddc991485d80664c5241ac77926310c5e1148316851f089c147428d844e0a32408c2192565164e2bf8592849708941254247844a091a124c22504910936112824c888f0fd4223431b84520c6a201c3f1080510561f98414895f0fdc25744b587ee12d2258c3f7096111762c2845c901f20444074801902220023f9c8110fe51e8e40887a283e321a40f847b390d21eca401c86910691e8643487a08297200c0a5400f9006003a3cdc8030f351f8e40187e28f1721743c5485b90ba216a41dc85d10751e6642e879890872174421488b911a222a419c88d1065208e44688228fab22343ea47e991421fa2425c8a11095225645688aa90a722b442947fd915a1ff23f3c8ad0fcd21be459886e8f1f22cc3c748479166211a417c8b3105d1fee45987fa8fd722cc3f54887910e225242cc88710b11fde44387f690af226442b4829913220a23edc8990fb51e5e44c8796907322a441c47d991521f623ddc8a70f751e064538780907b229c41e474191721d02458c8bd0e8121d645a874090e722ec3a04871916e1d02437c8b10e81168643885a090db21bc2d047bb90da16823dcc8750b411ede43985a083e31eec0f847ab8f7207c23c7c7b703e1052e3d5814a801f1e3c007478b8f16003a3c2c785001d1e063c0800e8f5f085c2bf859310c222b43d78183035e22ac373871110be22cc3fd833907154fce02285032591142e2c1850a8a1b160c286450f8b06143a22fc58508bd11161fa844488930fd4224444387ea110a259c3f709654fc62bf85908b1b15fc2c6458f8afe163a879c21d21e54f1e14093c6a77f0f6c9df440b87f2102a30dc5870c3510361fc840ca70f0f6c9c3539587fe4e529a5c21b26954c863bb9320a6c317fc9b0533587fa4cd240ac67710294ca61fe9328a5d70fc4975530980b24c22996c3fd2659196e1ef865aa7df0104963411787b6045a95ac56f25694b8602192e0a5b3011496c42e187be0b82173c3df05cd11ee2c5847a8a87161c2a1440787f2101a202c3f90809115e1fe845688a30ff4228444f87fa113a23ac58b08e911ce2c5847288f3162c23c435d87ba0d721b0c3dd06c10d8e1ee836289870ffc26143a787b60e9a1d0c3db07410e7e1ed839e89970ffc26544c587fe1312211c3fb0845146e2c4851a86b70f741ad435f87ba0d7a210c3fb084110761fd841c883f0fec20f445387fa114a22ac3fd08a913261ff84c88a97161c2a545478b0e151a2a2c5870a8915262c38548a5530ff4954442587f610929e6c37d27994e461ff9390a7db172499d52f387ba4bca9f5c04510594fa6084805b04c10b8e12e82630bb60b8a9f3c1b7041d4f9627f86a0a7c716b434f47c791421f1a427c869109d1fbe45087eea7c3016c10753df8c5e194a9eec291073d4f6e1118108a7b306340ea53d784ba097c00885a30471440640d8896a0bf417c88053d58f4e225a9e9c05b279e09829e8c5df0dc10b763b082dd041d109603185e108494f3e06c80d500494f361ee86b702a20d7a879c57f0eee1642813d07922d6069481344c787fe131a82fd3cd20be138487953cd89b2135482e53cb8aba4e829e4c3df01a2196a9e3c0392726)) (q (ReplayFast.packedGroup 6 0x1d4c1ed874b058a4d7c1e885c92ab7074c39142cd9b4a37546b18ad90eba082c3a581f91a3e0aecab5955b1b5a0a1466981031ba2194c071864113b60afc1e782cd1b4155ae6d28dd50eba1d2c1ef956b1ba2194c320956d85ee2e9aab5cda51baa2b643ae874b2ad6374432986412a9555ae5078cc1840e07e40bf4a0f9a3e36946ea8ad90eba082c3a581f9050a334c0818dd10ca6038c32089fe859b347c6d28dd51ac62b6466083db0eba082c3a581f907ba0f7caad8dad050a334c0818dd10ca6038c3208a0f13de26b45038183059a04ac10a83130fe2289c28f8a28aad337541ed83d507a6067415482bf058a36846d28d1f0bf655643cd88851ba2559e2dd95658c821852aadc3db07ba0cc419f955aaac70f6c1ee8341066a556e6ed8da72aab19b41934dcb9baa372caaa8ddb07ba0f6c9c68da70ea61d2caad8db10e4a0cdc3858a712ac30ebc5ff555baaaa376c2e08dcb07ba0f6c9c68da707aa0f4438082a92ab60b146d08da51a3e17ec040861910fa220c43b8799051a0bdc050555f90fa184a6e5d55507ba0f6c9c68da700861d4c3a583df1b9608ec2d282a11baa3684aae81d10e460f4a6e5cdd507ba0f6c9c68da72aaa556c6d08ad9045a0aa40ce8ddb0bf655749af81d11a3e372c04088b528f20292aaecddb0ea60f6c3a58db10e4a0cdc385838517fd556e6ed87530eba1d2c1ef82bf1b4a37543928db1066e1c2c5d482f90ca6308aaacc0810149555e1bf8173050d55569f58db702e6334c21b8dd0aaa70e1418d5551839e4a3aaa7c641174e0bdc4ff554d81160a7a18ac3150f75552e03c89feaa8f171c205553b8a224e22416c5c709f6102a01bc037105954e6380819d07a92b66a9d83dd07be2b64a9c553f9b620e146d05539aa62369c9ad8db72a76376ca9c8d632a8e00cc270953f0cc20c643f087a7026154fea9883391b4d54e66ed83db07ba4e34a9f8da7066636b4a9bd53d07012b66a9c8ad92a6e2e7aaa4c03b258d551e1ed83dd021a043c1928da6aa8b0dac56f55438cd64e52a9dd53b040e07e4aa193ed0b9208e401c86dd02fd550e9ad8db72a8637440be843719a5550ea9d95418e961d64370553baa760f74605838106da36b2a9fcddb07ba3744a9e8c0b07021b246d6553d8e961d640ba86e0aa7754c46d395391bb60ce41998d6302ea36b2a9cd5311b4e0f749f68d63066236b436e8380aa6f0bc46d25535807254ce2e48238aa630f6c1ee8327064a169c00a8238aa5f0f741ef952d80ae097299ec495267954ae1de934caa531b9c437552787620524358831306ce0d349a687eb100950be3ba8219061a50baa92c5ad08421306260851aaa471df432954718cea51c2a90c6ab06260da41a5478f804a4f3c3c7551f8b8e4fbaa8ed2dd05ca0a5412985b68d971aa43655473819651ca426c7450eaa194a399c0c7109a211c419885f08be1ccca87551b83321bf42a348b18ed222c2a8cc0cd019e0092a8bc18b03125456039806d00495066a0c83eeaa270f2c9c055118eee543a94ac747252a0b92a49c21b090e524aa87c21b091a1652a86c6b102920d3a0d8c55f03611ffe3f787fe90eb1ff443a550ba30e10ac8be55098aa23212325c86310ca227c44586d30e7a192aa83c11f0049541604580beaa0715642ab8caea823085c0c2855328224fc2085c10b191154062f48b24a9ff057428d54fd8d521b3aa7dc18903a9047e091811f041d53e623d8496a9ef183c5b754f58022006405f54f387b6063410754f1831a0e921abd29706ad512e0a486b128962022a77c63901ba11e2a63c149298d201e3fe8806a9db11f432a547f879a51faa0ac21d282953ae23e86551916122c6475387831a4e1a504c367141153a633686a2a9070634a4147f182921ac40f887f10699539e06c825905c9539609b813f0049511610d944501e1535ea6b81930649538e025824aa9c304f40ec54df8c725322a6bd31729ae0c9aa6ec5a726bd536e30382a4a9b3322c2af8a92a9af19d42a354d585be0a6c95c54d3863a4f3aa68c83310c9533e189931ea71b046419248b1a7e24e3438847f38fe622c2a66d3cf05c9532e1ff83fd0a89532606e82e4a98f1ac41a654c588ee4df49fc54c38d0a04ac86254c1a89620c2a5fc193041d52f60ff87c4a977012c2ea88908f5f157c3d7478f85264b720a1c7fb0f1e0e2c0a1831106bd52e60ff854890db1e1c43652cd849e0b8416f8755259952de12782e5259b08141b0461f8f2a1e643dd88830c3e4b342e8886ea7f303749fc54b58f362072a59c78b0f9d52c63a98728a95f1bec14c83a4a95b00dc9ae8024a95707fc08454a98076101aa06c21d2819529e0668106a94b16942d886a2a947172411a54a1846608d4009949f8b4a0a8aa43c297290d52764258862a937087c0ed485390a62182a4cc3ed292f06c4a4ac7b31019524e06380eea923087c0ea548f8ef6195aa46c74f115d522e389884710be1652a44c1530a35521e18e8024a90b015c012548385224e02a2ac18328a952060c4818b004951561db945486af0d5c194547f831a4e02a36c623018a217c4329331257e222c9a8946d01dd51f63a2874d0e5151ee052861928f31e6c4425477826a0762a3ac6f30e5151ce313845ca8e319c43b0546f8c4e0b42a36c2b50c9951ae021823aa8d34aa423d5459831a) (ReplayFast.packedGroup 6 0x169496455f1913e1b4aaf7c4f51d9957b62e49354abd70e3c1e955e98b12161cae555e78b12161c2c5841d083e16ac00c8456a7ab0e3c1e852f7a7aa1a321f9c5870b164cd4227861708a2355c2f985ab1c02006479d933f056a3bb41f985c325ee4d92a37c0cb28dd31fe2c4858718f2154463f55e58086405a3e6c7cd025d577eaef95e18eb61d2432955df8b1231ecaf0848b0b16577aaf1c4e109ae3d04ae88f22abc3162463e55df892e3c5aaeec3cf0e51223e447864e90eb1bac43a94ceabb7078c2ca55d9883e107400885a3258d575e1658248abab046c26555d38b12161cae655d18cd64e42ae7c1d50ae9573608d84c4ab970ffc40a55c983a215daae3cd45084a348aae2c059083d570e2c4858b0852351421b841f00b23332ae0c6fd03320e92adfc5f92b3b170cace542580c650922c8c57f0ab619fc2c893b50d9d4c463bd9310ab7b0de41b05343821e198419c813126860c6aaddc101093d56e63d4812eab6f0e0c152558f8106563aadac7fd071556ce1c183d4ab63210c3f053778eaa1942983d30726ed56ae251854d2b5556be1c782a4ab5b1bc42a155ab8a8656a62948c6eab4f182422a52ef8bf24b4cac092ef0c29560604180a0aae305ec0b4820eaab715cc0c7857aaa6315cc2bd94ff831e152aa4cc5f926ef18fc30a52f18e12158a969c0830bf2111a7a1c34125e2069444b87a725d13cf62fd82b526ed3a5e1a882629d0b1754a714e7f8f7e1e12448c5f91121398e36094fe9c7700642294e29810617e496984468fb70a5c0ca839e8f83092418787db0f8137e600f80be9bcb007c05d4da18dba4d4a6b3c2152931357e1618cd29ab3044c33284b29a6b002c18d4d2b8bf61862692c6dd0d4534663b886cf07de344e40788a498af315c62e85531509090e01b82250ea61d2c1ee83df0cf61c2c3928ba9260a090c5f94d0d8f5204c2664c5290965283e01981329287556c1e8468987b60f74acd83272a62169c34495811abe4d7c7558e4107c23a141428d13086e3cf2344c3db07ba0c9419385a70b620f7c00f82a70cba0434686959b2b323d0c01b8cc91a321a249af8d3d1a4a34ac16589428d135664acd8d0d07ba0f6c19385a70b620f7c192801f054e332468c865d021a3d0c6d087530e961c943448de91bf235646f24689867e00dc2fd86890e163a244a182cb1c21250e2708033067e0f741ef8a0f173d1a2601b822507ba0f7c5d48bf31286090c1b687bb11261a2268cc0370ea61d2c1ef8d191ace4d7c3928d751ad60cf47144cc987b60f7419283270b4e16c41ef801f054e3434acd9599006e1d4c3ae874b199234646b3935f0e4a35d46b58d930ca61c2c165864117c533261ed83dd064a0c9c2d385b107be007c153810d2a623434acd8f431b4200dc3a9874b199234f46f4935f0e4a3a2469a8e149c531c2c1658ba8999300dc3a9874b07be33249af87251c7638a474b8df91a6b0b2c1a0870b1751332669a8285199210dc6aa4e3b8ea61d2c3928d591cc60a14672cce5086e3a7a6acc4e100660f6c1a0870b25e22ffc44b83af2ae134367678d591a1a38ec73f55a58582334a71dc3db07ba0c9c2d3935f1d4a0f8471d4d0daa620a1468684371e6d3d0e7a185c50b823b3a7a1c3db07ba56042e195551e85568e2fd8614ab43006405d559f802a007c05c559d88064bd430a559b87b60f74aaa52f189b2197c978558186225602accc3db07ba4e32acbc6c90d1556562fd88b4ab1f14a42245579814a15649724eaf9d5e00b40148d3c9d5f33ac0188cc89bab1f3c3cc955899e302040418de92af23ad201bd57519e200da683c5ff0fa24d82678cd072b1e37546788eaf086233aa678cdd52b1e33c2ac9c5a326a956464e482f7164d33c6214843719e15176a2e823a9dd3004411b4d079d923754774958f0856341aac7c2812a5d563617b8ab2ab170dac61c55898dc2561e3648c0aab0b16c434f558381c61e043ca809eaa6f0f74a9b558187b60f7476a95551c9555fe04080a0aafb03f4250557b8d861a8aabcc3db07be55de3048097054d55d62e5953eaae717ec3dd55718f4e04caab7c27f267555ae17b8bbaaac70054964555d93ca0be450e554f8b56114aa9fc047258d4bbe22c8ddb81c24bba6eac3dd07be37462f0806304c9372e00c80b89b6f011428184069b6314446d6c0590845369e04285ff089136962e38404881b171c280840c9b430f6c1ee8d63824a19dc1964d1f892a0422669c3db07be553256cc047080d283e1b682cd82624f54345403787b60f7456c82cd1b4a283c6d08d1f005200c40178cd31b6e358c142938d1b5a369c19980371bb536866e582a91b4a283c166800107b60f7416082c51baa36846d885fb2ac6358c9c68da7070a0a3c43b8dd110fa559a6e5c2cd004e0f6c1ee83df047616942d385c90b960a841938dd51b6e36846d380310066557468f8d63039a0f42507c75d0e960f7c6e88a0f2a9e3752507c3dd07b6372c9c68da71ba21d743a583df1baa194c3208bfd174e0bac5a3956b141e0b04162953eaad72b64ab4c079050d372e1668ad91ac600ac03c8cd2859b0f6c3ae874b1b96358c6ea82cd1b62558c6d2956b0572374432995690c822d1c5fe80b3075e29baab4cda51b96358c1668db12ac637543ae874b07be3744aa7c6532a9d0b366e59569059a))) (q (q (ReplayFast.packedGroup 6 0x18fc3b986411e26163424e885f10ca0384445861f2b01129e2fc85bf07ea16242c3896718f21124253881f0f1a21f43db85e50c2951ee77f875128f655e4adc47cd8b0e155c3e655b9aba205ccad5c4371a0155e626795aaa8f7574404d875103f6080c2c38ec30a5256ac640855b0aba321c54681db079e5792791c1731a013bfeae88efb1dfe3ae426787510e92161c7968c6f18e22d9c2a8855318ee57745444a9daba2026c0fd82030b0e36446c281d71b1a14a47918a9d099e35f49d0d5472c093c8e6c28d912ba2363429487512b56161c3e6c55d190113be27f8d911b0a366c04184cd00fa16242c385bb0bf21f346c684ef0cd635f4265803108060054409881d102e207c3cd887f08923c8c15490168f9b17e41fa84cd00fa563c40f881310fa4d946be85c727420aa43e653a18bf216ec9c8d5651add4ba62e6933f1dcd3d063368f3b82320caa796c2a92bc93c8e04195789e2f1724782c03904753bb6aac94b511513b362c3858b26693a8e20681fb0406161c9f595ce9cb71c842b94e018cbe4bdc9744d9781fa12626abc4f52c19329e3ad8749192f162c3298496992b13149c8801b0b5a4cfa1f9d3b50da501f61f98f051e7617e46538ecd00fa3cb464a8f230a52133c3c48c971e82197c259800b00061124685c8251151325e64a8f2300fa3cb41f98f050a52329c76684cf1e761e246ac8e5b192e365c68592ae8f1317e441f87891052206422480011151342e64b8d9727da329c76682090b121d5c2c595bd084a0a04776842b1a15325e6538ecd00fa3cb464a8f23099e0fcc78285291e7617e401981111152204c40e881f107a1ea4ac784491ab204bc6ab80851cb606740d48e011d460b0c9ea4c9580fa3cb479d8ca71d9a16242c383ff102a396c2208d970066137408788a9103a1ea40978131034e06a419c8d571d463d04223c2c52bd9110627495d280fb110464a83f31e0a111c0428e010106355c03e800b0002325c40e87a90882133409884f71e820ce41a08e5b1d460b141c7935f195316941524447992e20746538ecd1952365c01995df07e63c1479d85f91026207c2248f171e4612b422383f52742104477653a18b12162c212841f1ba60124112800e9e2f329c7668033192e20743d48441099a16242c383ff102a13ac72d95fd1e8132a627c84409933016499f4c978882133479d8ca71d9a22a40198c9589f2365a220cca71d9a1d6c3a485890b0e32a478b8651274232542208c971e4613149c8801b0b5a4cfc2138eec992f3cec6538ecd2bbe12ac64b8d0b1932204c454803302e6365a64ccf3b194e3b342e183f31e0a17e41fa85890b16207c223845b1dda109402c8dd3267e08942e687ba992f329c21a8ecc88834e841f98f050b16110464c8c96a743329c76695e31b2e05cc21a8d0a995311f479d8ca71d9a577c3a887490b0e15cc2ba819d1952355c0e781d31b2e1c9401995e32ba222a46378f23103a12b4adc4ca98b0e15d42b9854d1e76329c76685c307e63c142fc8083006251ec15e82bb1d4607446cb95e3281a31c2653c3f31e0a3cec2fc95df0ea21d242c396071e821704ab18f232c1232a42a68ca7094a58346ab8083295215cc2ba8c711a161c9401483a928f60aec9d0560d8ea21d242c385730aea074c3924c9989163262653d6092ac63c8cb038f410e921d5c65384d91b2e582e0ba93bd8dc24ef2653c58718dd32562c58587192a32943ad87491e2e19446534ca9ac12558c79196071e823cec1f98f050ea21d242c38f2d0e461344294870919515826ab18f232c0e3d041f98f051e761d443a4858709ea3cb439185290e12321aab1c4e50b0e162426293910b4e558ab03c5c709f6102c9f59605a736580e36e93bcac0316242c595c4abff301c5318553180957f608783390261329e2428ca6abf713dcafc55b382220cfc098559589ea101271cc5ad0651343627895d28f9b011c11d43f387e61f347914bcf856a56523e6c5890b0e162c228844f003e16c426545079a1a20721f9c5870b160fcc99a8d5687e757dcaef875f0eb6083410487490eae161c2c587cd1b2e3cec1f98f2d2bf6141c71c92dd0ca62f3c3848f410b924fb435086a506fe16b42d8866d02e6115c14380191fe92f3e5e784a5197232c617c8bd8979f32c417c8bce98af0e9c1ea45079c021d441018587027a141c75183a50e1e06ac62b83ab14e1141e09e82b50bf6141c7a088b510fa21dcad98f3c8a0f04f426685071d9a56cc3e455fb8f9a365c1f987510e921ca439195e5079e13fcaabc20d2bee1d6c96e93ed0b92010c3af82090eae161c2c58141003e006c08c84570b5616c47fa95570d450fce3e68d9707ee161cafd81d12bfa15d438084cd0a060fcc76655fd8b0e15e2afdcf3b2bee380415a85fb1d4657ecafc84cd0a0614147668f4126ca4bd49a255fbabee026c3a887490e4a0b1caf2547b8e023cec0ce947aabf3161c2b955f78b0e162c04b860908ad57d63908576abdf19b419547cd9e7604a4af787cd1d9a57d4afb84f52be557de7a0809b0ea21d240fd82031e5a075c3918709152957d627d95f28f9b00bc08883f709ae1f349b255ef8b0e06740d381a51e5a3a8caf78f410e4215e2af7c1a71e5a067426c95f5034e3cb40ce85870aea0fccaf755f58b0e1c042bc55f38b0e162c228844f0026) (ReplayFast.packedGroup 6 0x1d242c485870b1634744388d9b1b2216ec2558d9f0e461c2499a8d8507ea17e44bd897d190e14a46c688151ae219842d0887f0a5512ae6c88d9b000a347403e875b0ea21d242c395ed058a1ca46b78653094f19049b744418a52321a209c86d0be1003627395d0800b0014afb807d0f1a16ec00688711ad2089c2fd84410826133427184f709ea36346cf8d7d07ee3602220c07d0f1a003400295f71ad21104209c4132be635f2220cd910bf60ad443885bb099a11046cf84e709f636346be83f726ca205c43f9390888317ec15a822718da1c246be84e51b1a0fdc651409f89d65742006c07d0f1a0014515800d2bee027c63e86c70ea2080c761865f0cca3b647278967074a3d0204fc6c70b7657dc2c3858b18fa37b42e78ec3044e020415a85fb09f20fdc25593070f2a21f475e81730ae615d46778701033a00a43098ddb013d003651595f7001a37b4afb807d0852579c6f8400d856a089c515807d0b7657dc2208d651b76129c76183f7095621f40068e18894f01f451584411aca36ec2fd82b50b760fc401884a71b12197454b8f29099e19943e48e6107063cea54bc5c909fe2a5c3524dbbabee01f43af875b041a08243ab85870b1617342ea85d312c6172427f8a970d4a16c4336845700324cfc6df92dd1fe9362601883f10bf60ad411385a10f764c143cb88132ab215849b244a7844e010c03e85870b16129c79a85c909fe2a5c352865d0b62168422b8797003e55640ce81409acb17ec11385bb1aca0fc463684a71e3e13546c0c65f26ea4d926b2c5fb056a089c2dd8ec30b9e3b1c1fb87091947197c9824c7d885210dcaf3817319e931b61f884db179e4bd49b24a97abca1d443a48729079e555a3c6c07d000a1e346cd4a2b89fa57ca3e0c2cb0f81220e2c4858b0baa174c54b478dabce3bc421888828827104c2148d80895b20743cd957e895717ec43b87bb1e7a199432f83831c9e3d0476c44a9892e3622006ced31bda001e2fd9564800b003421f84ad005200c427c80051da652a468840058d8e00c4014807d0eb61d2432984f9000e00140138406800f3b0ca548d00800b16ec0188007000200142c48eb91c32173c2fc86410576559443e881f0f76112432f84ab09523b642828ca2895b003421f878d0cf613e42564989892e3bda3c6c78d087e003403e8f45008614142038ed3086e220e0b98d108f1b10fc006807d0eb61d24329878d1106133428185051e16391476c8641057656fa441c6c71312220c51586410086101c70c843702e63382441c5f90b76162c71682bb2aca220c3cc958101c2039c24f8f0e945717e404185bb0b12010c5158e4512ce405c70982a90c2a21f4441881f0f32112405283bb182a129460d4a2b8bf2020c2dd85870576559444187991ac92626363809b041a16240fd85871df63884785864112ce4fb474983e11ce20a140818cf901c628aa3c6c75b0e92194c03e85bb001a10fc3638c6d18fa36ec77d878d1c420fdc32f80430c82101c75c84d51702100c4c48813102e1eec43f85fb02da37d438582bf1d2536ee03e85bb0b0e17e46dd879b110a18649a295650e0257247094dbb8106161c6b2c0a5033a15d263ecc6d087e00342c382bb057a384c0e8857498db003427c843e953b17540258273049128ae5138a2b094a28a254bcef1084a37624b3c1d10b0e1414afa482b8d5621ba383c437085210cc76f960119f91b1e27695d28ba308743bb937b07dd10fe2e8843e8bfb0aec6b745d1994e1742280c5870a02396c75145d180fa10b46c4443f887e55d46be443f887e3602295c6110c8235ba21fc07d082710dcb008cd0801b01f4209800d1b2236143838d9f1b2235f426d85bd0062100c409881f0106026c0fd820303ae10fc2e88448887f21c426d85bd0062100c40c8887103a1e6c409808307ea16242be85870a5214ac6c683ff102a35c4114866110561b1436387bb0bfa10fc439884f12ce10a428549678b12162c64d8553152d21c62c4858b0baa174c6b284251b0120ae33086870e021c342ac8d77014a0aa41ec48299526154c64547078b12161c2c595631b1a14a42f28d8118f2104463245e58b12162caec45d18bf2366a006c413001a13f4256400d8bca104c03e87510e92110400683f10b7e00c42e887071df63c2c267865f0806204c3c687bb0e463c24384897a8f1b16242c585d50ba6370c2128edc8e0f01f42df878d086e1c1a3c6c031099e563c41284028e0f110479145d18bca104c006807d0ba205cc21b8cf88e07121c06394448ba305cc20985e5001a01f42fc84371a21003603e8eb91db2003436481751cd5173e2c4858b0baa174c0a3cdbb084a3aca006ced908823b0c03e80830b7a1344294865f07ea15f441484af096600340a389672b1e20ac3c688870f6e1a1c2e785d10ba61c0c3838870905320fc414844912cf17e476949638b12162c6ee84251de5187e2c485872ba9179603e92d902e613be76384371a0912b63a487572c15129e2c4858b0baa174c6e784251dcd104e03e84ef153a4fac77f947b1d8e00c403e85bf2ba23c7c04183f50b12161c2c584a718da31bc631895f080612ac256843f10261e043dd804908264ba2253cf2d006201f42df95d11e3e020c3ad87490b123cc4253852d094a12a463d89630bca194c63e45e58bf20fd42be858b0c7a)) (q (ReplayFast.packedGroup 6 0x18c42db4d698442075c95e80a9256d35963bb93269aa70c0ca0d4d4f812a14e422a4d4581160a92699c7470e9e1c8a428c22310a25454429c587297d163e10f944300f202bc05492b702fd14be29788530b1d34a610a94609a4b0c0c18689d89a471dbca7e445b88b631a2686cf0b2bee381a683c6610631335e2c485871993154c63c4cbf8b122a2a658c66d0d3d328e2c58d9690e310fc0948ca310e21e340a38a97086233ba651c4fb2741325624b8f0e98fb172413f823898db1dbca084963850201ea438c429028d2056aa28be88f1b051c653842d1b8d1b1e14895128c3f169c11c45cf8b923492212c5cb099a10120a3cc6d028e139443884f507f2187c4b186c7099a173c3c6843f005604a49ad842504fe4e6a212c0470b9620546df8dcf084a579c3d28dc3107a332230fc14709f631b2212c815025e06a40d3823b084a0b1430f4c6d95b2051e0a385cf086e1e325f5c5890b0e3252441c3cd0e4d051e2c4858b028d21b608c8140902b0444087881510e219dc43644258b12162c21248158b12161c0868111099621c22e7d6010b9d1b1e2c485870cbe1984438881510d9173e6df85cf0b460a04a0945cf8e921d5c64c8dbf0b9e21b444186c7087e2a5c4b186e117af0cfcac3468b89b21a2a515c4d70805173e64c8dbf00ae08243ab831102fa0d7c14082628b2f17342ea85d30b9e1e3464c8597087d220e64c8a2a8b2f17542e985cf0f1a165c2e68dbf0502504c54b85a712c60cfc1a083390d8e220c4364a97850254d2441c75b041a36fc747835106520c9c00d838f25ba0992436c5890b16220a2e7c86d086e173a436c5d30baa21b43638a9712c62ec627d8da4952f165c19f843e90db173443685d30baa2ec22cbc5d50ba6165c54b85cf0b9a21b45d8cdbf172309fc9ad4a978ba617542cb843702fa1e32515cdbf0506015c74b49678d2e0f62212ce8f084a36d2441ce51084a36aa2cbc5970b3b167421f48718b12162c6e484251dc51676094939a8b2f220caf485d32c023b8c0b988711456259c08885d50d8e162c09887a7112e165c4b1859d0b9e1c1c24c80792a69167627d8a968b2f165c2ce9596952f1d243ab9547277928ae2e985d5099a135c26c85cf2a8e258a4b3c5d50ba610fc01780330c3e173c2e593ee91070bbc104875706be174c2ea85cd273658046df828127250bbe09482ee90db16242c5841c8f1b16242c58cf5084a335a363c5890b1639b42128dae8c3f16242c595c68b43022c15144ab899e56a221fc43f05df0bbc25581cf0b0e15d427c82ee89570bbc00284ab1a39140e3208d2e895705d403e82090e921d5c69b84ab06c2348c2d086e11ac21b2430f85032b86350230fc5a11ac21b1c6a780430c3e30e41a48d330232050460581d1067a34ea30fc4d5080e35022d0c6c71a9e16242c3850512ce4abc69d8d33065e0d245f68beb094a2fa2277c5f90f7512ae2c58589084a351469b8d5d00fa1d6c3a487571a5e09dc329864109de0a049f686e11ac21b2459044a7844e16ecab942ef800a01f43a887490b12080c2c584ab05de1c0439187290b924fb4af282bf26be099c15495131a5235746978f410bf616ec3208d330c2621f43de81751a6e129c691842505021e32277c4311999129e2ea82cb0692091a177c4ab000a01f43ad8751041a1d24101858705de129c44184ef14560b0432992dd074a168443685c91e8255bc30f8f311bb238fc7548e051cba0b2c1c28bb10aa22eca30fc2030ea20e94106875b25ba187c7198e571d3a37f46e78641070a0b2c5da461f841a1d6c96e85870e1e384c6da861f1bcd28ae02190171455220e03e875b041a1d242c38d531aba1c243878d611a761724af282bf2ade4b7469486531a5e348c30fc2cb0c822f5c2a88bda894f01f43ad820d04121d243ab861f06c2129c6a98d5d1a6e348c384870f1ac234ecaf292af057e34cc96e8d290ca634bc1a482cb0c822eb2253c7570e92129c54b86e10b9205cc44144a78086405c2538a2a952f0b142d093e510d928ae2d0886d9e8a21b479a48838c3e010c14385a127da08dc7a28f35058a21b63878eac8c3f187c3ad874927da194c14095e50b92162c2c4842500fa1d7c10682090eae13fc35285ad0cda1e3416092dd1fea006c94780b3092e4a6467e84311dbd1e3666684311a89187e2d08d611e8a3cd438784ef1d5916862d087090e1a35742778ea88b43354c798870b1d3a13be16284a7839a0f62220c329074d0bbe255800500fa1d6c3a887490406194c177844109de129c6a98f31058a0b043208e9d074a317c1d58c2289df1d6c1068587197219046ae82c125ba32c2253c441055216242c384a70c82357444182c505823b347548e051e1214ac11383f507fe2054686861f1cba3b4c32e83850b7e341a220c2a90b0e162c6978e3f1c660b1416085bb1c26378422093351c4111062fd92e5010a21f443b881f26c211241c285291c1657a471642ef8eb61d24329804300fa1d5c80b82ef0dc211047228e0f0d92324a220c4410c823d1474186c906062e72220c441094f161c9b744419e6238cc79a8e790c821b2465f42ef80864b84a3582330b4a169c2e582850c3e13bc106875b05ca161c2c5844f08820bbc253852b9e1214a479342ef972232e41778bd88883161c71084411c5912ae002807d0ea2) (q (ReplayFast.packedGroup 6 0x40c416d90eb1692277c1dd8341066e295486391d1031a088403a8353041d43ae1de83c313925184526822128b60422818c3a503fe0b7a577cb27077a2cea33ec74f0e8e1c94209923b2212104c91d874f0e8e1c9499f9289218e0d045a383092809104e2e4867d082650443a787470e4a1d543a386e1055e0ae432085cb15de40c418082eb227a43ac97cc28724a3552c1b88079146943ae14082d921d544f65f08be312de2e9a875cf87086e4482818c5cb15de1d543a386e1055e0ae415d86410b4a478c8eb9031223a022c15182d9050e0c0489e91bb21d628da8ddc681191d44f64ff90eb81fa10cc8ed4aef8eaa1d1c37082af05721904875827716420db43648aef224e05449748360a1d70abc15c8641223a4ba4871826d160142764ed900f85ee2cda7f9cb4712df1a041b891e28cfb172433e84130e8e1d3c392910912dd28e689e833d2b0d25be3aa87470dc216a42d3874f247e4784364827712de08bc6058333067e46ec84e81191e760ca46e38025032a0e9414d830305d62f824b7c303164119f620987470eaa172c2e486e10cfa3fcc9888649201e25bc143936507c225c68f7842923f525be3a3874f0e4a2cfc17c896f077a43aa4b7c74f16922c9c1e182d929e2293233ec7550e8e1724370874f0e4a19f44b78971147243be56185e9158943ae1dd8b3b14aa0b64a78500f87c2481a7f9d23f23c21b245cc8c0b05f20d9c59c8b57049e222251cc26d04ee43aa4b8c5c90eaa1d1c370867d0e9e1c942d492e9074a06540c88a3904ee09e47e08039290925be9838309158e0ec455c467da47e478436482771589183606882210211104e80782671fe650442e585c904fe0a14117860d0e9e1d1c39282b905764e6c209945b2609183615782b905761694306939b1a8a10dc7c3460da242351481e4413857219042dc8c9112de25c4604860d0866488c876867d0d0217542094ff38b924be4807874f0e8e1c942e58285045e520c7f9945b26f60adca3d4ff38b9643bc9c8864924a210dc7f95483850a172c2d290ef056e0aaca368d4528f7412c7aac4371ea951b689784371f1d4be697c900ea867022c05d52f98b9250cc97c546181a2040c1e182211499517e0f981ff0205516e2d385a50e9e1d6ca22808b054602fc05d82db031a03fca2d4b3f967e2d6e5b883b516b550ce3a787470e4a50caa2dc3a329e60d4ca2cc11d065151161d294f1032a02fa59fcb4907622cfaa19cb7128370ef45a052f9850a43be2e5937aa19703f401a80baa0c708840ea500fa01e192458082fd16d9403e8318641201e0ae45b6500fa0c61904a0882bb055e2c041368279283643bc7ba900f219600e404592f8a8374ba49ab9012a82319045b65375885240fa972c4632659418e3a787470b921c94831937522130c0c9c850638e9e1d1c2e48725267e4dd4a02826d28224c1c972910920c60d045a35411a6ea1d3c3a385c90e4a17b4a02cac7077a2ad251ccac707622ae40c68a38a6eb48cc2e59221086e10a49ba8fd2a7cb016421053bd8cc24e86087831aa5cb169c2d2874f25d24b941d2835102420ca29cdd03d086e3d329c8c3c10772308a9bdd221086e3f4a988c74f0e8e1724392931117354dd6916936588ce4c22974c5a50b464ba299fc04304654cf61108102a64f043c6834a39958e0f0c51c5311877a2d1a983cb9b07622d82982c5cb050a486421b8fcaa5d30b64130801905454b963a783a107460b6404982a2a5c3169c2d183511d2e006c19651358312049a891d12305720aac89a5123a4660abc8914e0189b2380295ad3792a391fc62c187f08f470bec3d14305860a51b280cc2b5203122f62da88bca52b16f4acb452f8a9e14ba515c033145516463b285909e8717047a1473389061cca1abc05f06ad06c610b81b0a5170864a1952678ac2530a3d7c3b50f5d363610b8d8ca4930f6c98852438062100a7f8c5c325c93fa62dd94989fcb154ca814fd781b24a527eac3c928b13cd610c945e9e631204a024edd856a3b726e3c1591b8d354e1df8d529aaf10346ab4e8584e63a12796c1512b79130635c84c089d313a4a9d4f238796520a78fc21728b53c4e1f893649143089c4504f0f8eee4a2a279c4f32a853bfe069933c9ba7161c95a478d8f1a374a77bc1f303fe041a778c3d307b206341d34ee3802e4eea76fcaf9090e2bfa76ec0810bf60a32751c53108a93a76a23829e9cf3010c0e881409cdb04540a04e338ada38ca72bc6ab06993946045808725b938fe2c994d108bd38ce25b8e0b831e151a702c7550e9e19e49dd4dfd80c2107a6f8c1fd03ea075a6f0c01b02ae549222bc60108ad288e246848b08fe288a6edc5d90841376602e820e9b9f373c50d848318cd373e246847f142537266e4848d091628726e4ca1b091e32226e3c25506c136d611080cf041d36be26d84e1218536ae6e38dab1b6a10c46d74dab9b8e36ac7eb842d1fb9371e6e48db51b8e36ba6e4cdab1fa9371e6da8439248536be6d7924e9b6b10d46da4dbf9b7e10a4213927c9b7f49c421992689b7717541244db5886e10ac9334daf887210bc9244dab9b563fc42148fe49b5710cc2138fe89b3f4fb4a9b4d97a8e20caa6c8c58b01a6083a6b4c1fd1ad136362a993f0907f215c41f4d8987560ebc5364d8587560ebc5344d818c12025c2b784549adf) (ReplayFast.packedGroup 6 0x190407486e1173218345a383710dd203ac03c8fb317260874219936c81d719043b883711222244c2dc861d13b60bdc10c8b3707d618e4406880516ee1e84401858517361b14437929901d52e6e8f88fc300e2376c21491fc8dd319045c9821d08724db2306c5c90eaa1d1c3708b99042317bc56140e980de104c108822f050a09fc3208365075216942d1837f17320de45aa86ab01d2088c9828ff30c76034c084847d1726174e10e936c81d31dc410882850c822d1c1b289111226172c1d485b90c3a276c17b8219166e0fac31c8809101a20145bb889f0f42200c2c2886f0c1a03a407580e708663d3a075c5f7018e03ac22e845f0106174c30a887d103e1eec374844881d3031c074843108bd18362e48b9b0d9d084632083a9158608cc9ab803906ca0c1c4ed8105260a11f4108939a8827172403787470eaa104c30686e1242242545cc913d86e22d1a84ac60d242217243aa87470dc24a242d49095045e44f459e8333067e474486381192a3250e43a78747039a0f6494784f90e452cf660582f906da2c9c5ce8b3ca27b17243aa87470dc248444e4837125f142569088233008600e48638fff067e09d455a460d8c1a0a147ff92cb086a10ac93d913d24dd2e6e3a787470d0242545cd4e9784464c12528c42b24dd272618689c88c1b0d942e492890752168c99f823326ae431c008803920b23ffc071860d28be0414982847d042208841e88a51220a09ac9b68ac094a3168c3a792e91d2e0e9a306c9b1139209ac19c91051d2e4742209c5c90b961d1c3aa860d08261b845cc8a5101c24854988925123de10cc214930724fd4c4699c92158b921d543a386e11732172c5a38371242747bc21b8fc094a317243aa87470dc22e645a38a5113b60dc417b903b166e039c31c931094a32d1c3a7874706e24854340868317362e0439185710179104e30685c900de0ea42d1874f0e8e0d94209828524262944082847d260a084411083d917261c8c3bb8f0f0a9a502a982d30528230814081524b886210dc9254a5180de183490985a30b92104c117828504fe1694a088a5108fa35a66b4945b8c76034c9ed4d6981a24f6a528cb990ee20d9403783a90b5216942d1874f0eb61d1c7f9863b01a635a4391854d03a6294410a83eb101a219c2c98b92a823168c2e4837f0825501687993251e1d4e6e5c9936d8eee50747875213a6da2e644ed85a30b92104c14283650b960ea410c877107d6203443392130b2a2e4a209cb47267e2b0c119826d04f2004401c90031f02104c7b4536d93b60c1c1bf8ac2a42703a42198fde8c1b01bc306936d24264d9601c807904654c1e9b291faa4271d542e487470dc24db490993072735484e3aa85c90e8e1b842d3803f27ba0a1c2f492128c8f1d3c3a38646a4271d3c3a382f91672191e12782d90c8e1c8c0e983d1242602fa9cdc5e927230c24562537b8c7212729b6c5c90eaa1d1c3708649236a18e497c9311893a49fa97cc30d13b949fe90386c924fd484e00f80890881191e16c874f0eb61d1c3aa83d307b206340e3921305b91836037860d0c8e4be40539307a8924c42323c06f0c1a08bc13f93070c8e3fcc988c2f90bd22ce26b4c3d31ad20f627f9c5a90b4a1d6c88480d11a8a022c05f8d69839a074c0e38d6929e5191e30682850b923fcc323830d13921a044ee46478b92172c323530780de4be61bf860ca47b169c2d2875d0e9e0f4c1ec818d038e364405482a3242751641d351b585f20c344e34ff38e9e1d1c7f990958e46074c05e4ff3861a277a306c3a926ae08cc01c860c8cfb09e49b64647a4c610dc801460d86ca191c32490eb05f20c2455980d1020608441f5941d1581104e19c8e971f5901be209867d0c1a01bc15782b905761d1c2d287550b921b848ef9041224a022c15182d906060c0497c935680df104c33e860d00dd0fce1f98594973b093c796406f8e8e1d3c3aa85c90e4a1b840378b9b17324c1c2e48ff280df17243aa87470dc216a43a78b9d262248f41f082f9061a2d2459f92131676277c1dd8341066e295484a91b529e2046416c829b00de0a1a988c7470b921d543708b9d260f1c2c1f09212973b477c9838b9d06e22d22983c5c929ee25bc5a0460d8b921832982c5a50b461d74a2f81031b22034431d40a7861a273a051c6ab0da500060538001014548f61848ac6a1d70c3418489b08c1b172c9828285045e183415c921f1fa20ae41579125057641049bd909b886a48c2306c74f0e8e1c94982822f050a426c98890eb0e162d2491e82f9061a0eec57789df0c1a2952875c64521364c14117828524fa43ac91e52efa76a165291ecb49167e0be418683bb15de277c52a80d10442516c08150eba60a0a1484d822f167e0be418683bd15de272406890eaa13748f4982909b17362d1c340837f1731426e2e59305050a09fc117864505f20c345b892311fa248f42dc870924724c1c9bd904121362d0434284f916cd426e918921f005a48f484d92eb165a204c40e88170c72207c3cd887f0c2e4bbc917537b8b4a516c6a25307965a44244e75305a20e0aec15c93572081441e5b68309157540c6883826b200119f6209923b0b9219f41f092108cfb104c91d90310cf944f62338496a213034416f50318e9e1d1c392928922120a14117827f0b4e1d743a7875b26222cfc17c830d15de))))) (q (q (q (ReplayFast.packedGroup 6 0x22741b9806f0c5e0bac5d14aef831e075a44ecb4106e701bc316862f113a0dcc17e82f1165d0dce44e82fd00de18bc44e83730ede1d3c3a385ef05e208742e9859507522bbc431889f1ad21c9244ec89d05d656eaadec151286a05fc08c95c8ab7701bc3168b652b7a0dc43a787472b75572627c8e78ab7b01bcade862f0b4a1d3c1b885d3158f0ea41de8b5b07762b1c52a94f12b8f1684151808f2871570e06f820e913b01bc316862f113a0dc4a2d847f177156f63f3806e913b01bc316862f0e9e1d1c1b8889d0caa11f4addc5d307521724392489d86e22bbc59785d28fcf535432a46cd86261aac1a186cd0fca07a4add46cd86861f943f387fb113a0e2c39786ccab771fac72b55b98d061a0458b49c7938e273aad4c3cd0e49565e04782a2ab1f1a0c606558d8a9607f428d4b2f965e11fc59a5587819652fe0a494be8e231c443da81aeaaf31a146055573913e53f2ab7c6810cfe2b7aab2c2fd159d52fe20886b1297d558ea9d8abaaaaf0ef4a02554b958a0bc459c4b6596ca2daaaa3d20523e610a48f35545877a4f0a6dfcdbf24c210b492655438eaa4854132805f0a351fce37287f2aa770bc45964b6588fe2d929f4d42927d144ae165912aaa4b15bca13551d85ee2cb2a86c2f71675540e17b8b34a9ef1aaca9454d58c5a1262a69c6ab0b0221d2a61c76f0b29271e2438b649363530c4d882fd05e2271a4d8d4c313620bac4d954c3860e0c04ac654c18a96138c2bd41b3878e06ca9f8c1490a19244e4899446a65f4cbc9f85055810639fa829d0530d9241523f9c6b10fe65432a5fd4c108bd52662af83c3280952160be86e081470db405152cba5962cd431c848116e9494e6df9252a8db0344a41545b8772174aa05c77728163c3aa00c4110d52143a9dbc7730b294c463b9858ca36b02242d480af276d43a61dd85d2a13b07bc22f4ac3a1d246d484e40eb95864c4407582f1166d1e863d0820ea78711fc2e952cb890a4b2c59e539b8242083a965c63916c925c63208970a4a30eeca02521387521c9220ac5d70829481e0cc8191099143ae0ae8360a0a34164825842920a142e618689d094a33ffc528925ea07751b489c501583a634ca74bc30d139535a633d86d4872304841c84ac3a62203ac56149bfa20e0c0c580488d82564f0a0d9c55f1e3e4cbc0d947afa17243ac561830713b5190e3b487ae85ff108406c82de85d34c1c03186391bb503a62a5857680df03a474b806f05d20bfc4df80790eaa1d1c2e486e1050200e43ae875b21d218e43d08d6905b6190c80a903b2b765002321c5a90b4e1d5444683610c864b2c1ae501586064054176503ba07643a431c9298a07740dc15d92069ad335a4181830124a13a5e07482ff137e01e414090e9006a516c01a943305bd26fe99c82ff85d203a417f89bf050e3a5c874824f05b20c0c1768d69202b0c041b38a069ad335a481d82ad223d26fe4df939b262135a615d82af202926fe08290b9050e172ca4249bb938226ec323c485137d0bfe17480e900de484c2e4803f050e169c2d285a30eba35a4323863b06060bfc07f90951b22053c0a882649ad3172c14385a50b4635a4a4252b1a562481c3209204a90b36ac0318ddb0c7243a618182fe9ee743a47df826d1ee543a613c826b21d1520e1119304a4274f740375211a4264842a3dc2eb1781518627a8406a4f7022493d50b9860642e2174c17d05d1516e06a80baa89f0a1499c531186064c429c8c199074d4c4617e82eb15a94c1e0318260a47b183c582491381aa244a2c8c6ab0b213fb6a6885948f4307fc3d082de94473fb480084291fc1250e030851708450e461c8832a8c87190c10294d48c871d743ad8755041e534c1b142ed860227fa174ca2300de03a42e4939105d20bb411785a70b4a168c3a78747273618ec0698379044650e432185a1212a48f41d38942944701bc074939105d209fc176822f0b4a168c511945a945f0bac5ed4a23820a18e4884930701164c4217fc30105d627ba176c3a906ca0c04517821d05d627bc9b6863914450ba62e585a304664d5c0088e9705da2704174944f13dd0bb617682ff15aa513e31c849f084236aa85cc30105fa2702324c64921714e6e31c8496a7230c0c0744dafa15236bc8645311892e02fc08246498c92191486350b9a172190485b530781a218e41109305892e0422974c7650d021b3a965c155065549fe1b8836716ad49ee0dd80b6a0330b2c80c526f89ea010290ac46700c6108284ac089037602fa7f9c7ef2a192cf617c8b2c9223513c2ca434f913622943f5880f069e078c1f547a1872a024ca23460d872a0a92074c0e916d9104e1f595f1101103a630684130c8a03a42e485cb00de029c4888ff3045e2cf43d0822300f24c123d0c3710b4a168c8f6920501fa1e847df863b08ce10ac8fc4b3d8eaa1d1c3708b3d240a0be41118079164e1e849824ff384664d5c075803901a250da488c5c90eaa1d1c3709391045e0be459c80d1044650e403c81090f43169c07e8647050d190e3ae875b06520c9c1c8811d041d1836037841301d21834117827f0c861914053891105f21e841b2837916521aac59a8b9b843a0fca489c08b05bd24461bf82f916721e867f994488dd31044287460d846600e49ab8e9721d503ae17c8309156503a620985c90b9601bc1d487470eaa) (ReplayFast.packedGroup 6 0x12ec2a585d318f6160c3548b5910eb21d460749f18eaa27c25adc5d312962604a5f898c90eb32746288c350ee221d25acd4bf18592d5e0448087041d1e8676f89b885b31d743ad82d905b61e82398c75d0eb61cc4acb92fa96a301742104b4d8d52104484e850e8a1b022428641eb83d62dda517c0d308ce4f6a3dac093041d07ae3da80a3060607ac1808a1c93db4e3c13241eb8f6a07ac051830300f2088c3da806f145e2d94051830305d61ed45f08bad06da01e41118ba70772516c9e1847d285a2f220d9c217036507ae06881ea93cf176c1434915807e02fa3dac62f0c5a028c3da890f05d627b418089e113ce0ee41b893c28f6b01bc111807916ca18bc31680a30f6a302c5a68bcb17ba2ebc1dc836727851ed6037862f0c52571c31680a30c3a1d545b1847d25960d9411d935500223b8ca1c8ddb018608145a687711172174c5e38bab174a2d442c286ab0a36245425e87b517652d465e38bab297e2f425a6c2eb014527b618089ec967b06d405f4b3786560d8a59ac1f329552cce65e868519592456314862b0c5a1d3c3aa81ff040a033c48a83a6965f004c15149f18a360ffc316875d0eb61d549dd92bb1bc242e24efc2211dee075a4eac6810cfe299a4e5c3b91815271e0fa9304921f0bac18089f0835f1b942ac8185035d242e2a88c04920f1dbc2bf891f29ee24723dac87517a906c62af932f03611cc630182a086e70dcc15c82ab223d0dce88e82af23c10c866898f0e814701bc05183212a760dfc1b992cb165d0dce190953b0eaa1d1c1bf85230dc2028c03783730cda1a3c96593cd0f6a277cac8934d06ce272a1b9c3212a1a54ec290862b0c5a18a4051806f0c3a1cc44838373121e36fc111807916ca242a0aec7551b8e4bcc0ae89159bb6441c28d437386e65432487c90f2775241e48393ba8e0b176490a463788fe1044599859486432cf4051806f0c3a0c8431b8b39173218b45bc851f17163f8caa5870516ae36fc5ca470580f2088c5b2463780de0c8448a851f16ee028c4e38079044618ac316841d0c3a2d9431b8b3516a62dd45c380cb166e11f4a5f46378c5618b420e861d0ede18dc10e8b3708fa165442f882f0e0a0db45a68b290196500a382c6a90ede18742bf821d0b2a217c4378863113e212c3a787470ba61b3c5ac83a90cf61c14389872516f518de3b7857f0c5a1d3c3a3861d16e62d4410e847f0d560db42ca85d310c6217c1d4889f10de1b3c33d87050c6d271e48a862d0642147c3aa8b7701461d3c3a38b2f138e27541bc8f2d1b8e50d4ac8837306e24a5c33685d307521c945ad4b33a9a250ea4eac0a313aa0dcc25189ca93ab275417b8b3296ef01bc11a4b37820a27469f78daa922b0c8459e80a300de2cdc5c980eb201e276c111807916ca2d5448a851f1711245648a861d1b7e2ddc31a863101a616dc4e893da9b7f032c23f94be96cb05441bc945c96c701e40828ac780de4d52529d51d139d246610a83bb07d5245e6df92528643543448c8b951706028c03786290c5624347f1954b16ca294cae3891718160c8493f934d158e53aca3f85d307562d8a5b2c75518161ddc10e855d27660eec43094050dda0d9493f90e9286a0c7c5b1491996d624645a0432180f2087c3ae875b0eaa05441bc835f2716371c190813b254e42e248cc3712a7654345b386830ede08749a6891916ca1654431889f0d9e1aac5a549cb96520bdc4e54ac784ce18b431480a30e9e2dec3da8ac727852466a86862b0c5201bc3aa815106f20d7c48c92cb043a18b43a7874706e619b44e3921326d924663508919063e540aa9dc0a32ac5543659e8b6ca69b156caab525186e2494236ac21507864d3468986d4a08716b42d8863a86e718ac31480a300de0dcc9dd82f7120d277e59882f713a51ed6a8689de835f06bc3da9042aa070f4c5ad91e2a8db08140844b658c5a2d92485c90b27754c161028106923324642db47118ac21c42965d35528d6510a934c265050d49060a98524967b028c59e51f38762174a874c18307661ab285cd519041d35be17c8b309a4b18d46b749d188fa128a051c62f01462db2251c21d0eee0db42ca84a310c51b563b2867f0d9d128e44f84a30cf653f2051c6d5014627446924e9784a201925c6c36721d1274603c86390c5e51b231bc7251719028e05180d10daa18bc0f5c6392609028e03786370c66490431c862f093e0b2496586d50eaa0c3410e93b710c6217c42587fb105e028c0f5852113a107ae85c824f06f6540c1ae92cd083a2754188866d063e0a242088f3124d227344e491f303d60cf41c440a385924b2c10e93b710c6227c3b986d50eaa4be42f480a3173a3a5aa81c24f06f643aa982c22300f24c125acc74f0e8e174c36783a90cf61c143928b58a4830c341b9510787fe19dc2db49d193a2272c38989d4921b245c2db4731921a16da36ac62f220d14360de80be89471ac40a4874f0eaa212c3f784a2842317a410844a38a1a531c25183110cf11b4636a87310da1230639086a086e723042db406f80de18bc1b9924105d62efa932c2eb06022792920c37316d53f8e4ee82f716712cbea8189d8913b3f8c932843724810dce597837300de18bc175953b113a2f0aa9dc06f0c5e2cbc17595649ad3063c2644b2f80de18bca9d837315762dbc44ec7470eaa0dfc2e486e086e7)) (q (ReplayFast.packedGroup 6 0x6c425181511b8e18ec45e8d25133e0be449744a39816147c14394250e9e1d1c374817f09fe1c9448389d506ce310c17c8bae8363147c143942504461d1c3ae874f0eaa1dc40d881511b8e18ec45e817f1b22349409484ff03021c944b7821d11d2165435488610dda128c1b883e1035a237a251c771043a1654431889f0ba61b4c5578971128106c6143823d13ce147c11187470eba1d3c3ad861d0dd20994951817f019e04a496184ff09f24f6c1078725092e118c0c08d250a8606c455783e1094627c20d8c7710d9a0db41b883e317de2fcc0d88a608d9b174c4f888750fe512ee3f8836502ba07ac19180b30e8e1d3c25d8c0b0d9a13dc3948b628d9b302c1b281eb01661d3c3a3872516c512ee4e8863103d60c8c06993db25ca1fc41bc836502ba02cc3a3874f0c3a12ec27384f70e52150c36689f111d6174a366c7710cf62abc2e986cd05824d8c9ac44bb93a228bc0b4875d044636443f8817506f205740f583230e8e1d3c3928771097523ae5c982f918460f0c53744bb83020d94059809b045a12ec9f783ff0a121534475894105f2246a475caaf14e6174c47544bb81a602ac058822d04fe34940328bc7097527460ae81eb0646088c24b8109019e20c66ed822d13a11fc619182c503d50d3e1a792e88dab29b436a8c128f632deca8c41b38ab232020d7c69b1a65057632a832303d608b416286290c5618b405580b10166026c111875d0eb618743aa847d01ee1ec41bc81511b8e50d40ae88bd041e05fc94f8525277604a40cc8b5909fe06bc60588ef134606cc4cd41af835e25bc41887f101960dc448d496f933a24fc1de896e8fe3174c41880cb14be246a3d8c32301ee11f40f5822d058a02ac3168b750c5602c4059809b04461d743a7875b0c3a1ba410781810f6204a40ba92c31cda0a1caa18b5909fe13e411e92a3284a38142a193bb06221fc4605890713aa0f941b383e3175e30f461b8637188127567d891d90862477a3f8c7f107c20dc41b68bef17da31b453047f18ee2187425187f3042a21d46078c1917de2e9406587f08fe72a8c5538a791556160c3f94875842a0eec48c8833a92a06b2251c5d3106621d453484a314c121d6a4c8c0c90670eec1de8a7b09462a923d8c75d04461d6c19180f70dd2083c0c0847d03d608b49f782c5058202ac05880b30e9e05fc1b2827f10ea149454183fb081e14449dd87b1181620cc9d489070ba632b45999236920f0eec1de8ab090670d949b189070ba6322a3d8c52506ca11f49f780ab0c5a2dd4059809b0e9e18743b88a650f621a842bd854313aa20cc6098bef18421b5635586d493ab2a7c5538aab13aa15549414833923229cc4068fe510062f54a1d8c9c8f630d94316874f0e8e18749d4872926c6153454c8a6d181e2fec5d28d29287620cc3d84a99951e29ce10a83bb292e2462532c7710c5a187410e8a730b2a53445324a838eba1d6c3aa80650a360ffca834a658ba62a0c54c949914ae50ec5324a99975250ec6084a838776297c1de943b153129ce3b8821d0b2a218c44f85d30c5a1d3c3a3861d0eaa4ea4394867b0d4619ac9b1854d0d9e146c355840f14e62f9c5cf80cb1c7d29ce1dd83ab14e521d6111817f06ca1d743ad80f7041e11f40f593ef058a0b04315862d015602c4059874f0a3e2d6420e8065178e0e8443a8c0b120e174c6598c411552316c65e82152a4d241e1dd83ab150521d63168b750e9e18743b889070cf64d6433584f70a862f2463d94fd1146213c4018875179736245fd83bb14fd21d63548583169a21d25e4c7710ba608742ca8863113e348c3678d850d56309a483c62d0c3a12ec9dd83ff0a121534483892b12962604ac3898c920f1dc410e88e91062163442f8637120e24c225dc74f0eaa16d433c84bb00492f1e090889516f716d419446e9829e05a43744b63955e174c5b18b7a97272abc5c4ca5707862ea252cc3bb075629625c3ca8114de0ebc5fe4a8187760eac5404aaf955e0be452fc3bb077a297a557c3bb077a2aba4f6c75d0e9e1d6c3a389ec96f7174c65d4b758c02114a5b9d25d250e10a49364b65a4d610ac92d4b6385f22f724f8cc1f05f22e92366c9f105f217a45d586cd176527c661f8cb529a63162191c323020a50e4473c0d3092d1ba64f392688c771d743a7875b0e8e1d547968379271e05fc31d85b329c90c8e082847d2872034c06680cf040a030ca2f822303d61d3c30e862b0c52376c2298323058e08ac11682a7258e27c41d18525220e152c5ac8b5b16c604a4a72813d12f206be0d786e9133a23ac1e3893e8dd31dbc47488310d521ba2418c8e7130e20c4a4c4b6383aa15e42844b5b8cda4d625acc74f0e8e4ea427b8728864718a4a1c80d3019a041422980cf1bb618ac23e82050186517c11181eb0eba1d3c30e875507520c8c0bf828704560afc116812904ca3fd44f895bd117a4a7c29294230a9216dca8981af125e266c4c8898513461da410e8636835f2d644ce88eb132a24fc10a81ae96b31dbc47486a90ba61ba4418c37112711ba6208845f106220bc425885f2bb61ba2474c8e9132624ec2af925086470ea4a1c80cf01a6376c082847d019a0814061945f044607ac30e836506f208ac15f822d13e214945ad93bb004a0c8c5ac85d3193e32cca5f8c4096b31d3c31484530c3a0ea45ad93bb004a) (q (ReplayFast.packedGroup 6 0x2b4e56990b6939327245a354bf8cd6130aa55d1772326137483a5497946a0c045cc5495a92a2d0c1d58b5ca92b0ee41d68bf6a91317a43694fe39fc64982176c30305d9520e2d68b50a48349048bd91a709c241e2a36c4dd22f1517603d805300b211e2a17c489285d489e2528411244d310e0a681511885515602c807aa87745ec21b8fa2a85b45ec8cd84d720f1507e0228406946f181422741e183c6078451b4c3d901220143f787fb187a0d32a0ec5710e5550463a787430ca536263b6848b1b11500e94e9166a7c31dc49e1c21d19654e960a8836290e321c403e53878efa196251dca3b05f2291a857d55b20c615ea851c1a7035641ba569d0a3085242ba3e8c7d115a54db68d19185085245ea9acc26904ee43c2997d5471b9647b421391f8a1fb09a413b90fc9e8700bc7a14357823a0d5a424c54f10913786313943a8d731ae46f053238de25492875c6c121d54c1e2f09306a5cb180497244c182ae1302982c3cd270d090e2e08242a5f7456c8a8842922a5484e909836b06ea30c2977c0332b7d0ba62ed82e8a5973f9457d529b88ce376a94bc30905f22b3a414c82919091f1e07e865484fb09f43e38808932f263c4cb84a513154a3e300844ea4ff49fc94d847f18d14a3602c8ddaa4ff4a6c6444bc185e22f02938c427086648aa936c057220d49ae201925d8ac6215e42b8816a4a7025429e819aa08f13648234fe3a50a135c8644cbd9fc632f49d25241a48241fc26d9070a483137c26e9180979b0bc41848bcca46f0db4575523381a2040a5edc5db04bd1f46178830917b517fe2ff87d1114148567ca915b04e64342909cb0306da2ba2906cd6515fd47867a584372065461e8ad9151086e3e527a8cf5108523d4a8b9c437085649c27fcc4db099e3fe288fd2b72781447656882f91625424e846909709aa424a883c5db04c142f685e84e109ae483285ed1f109b247a27b2d0bd1ec23d9426a8f6aa17b42f427084d71ff142f67f084d91fb13f8e9d284d909c245e26fcc0151bf13e6e32f868c885f3e6c8bb842f1f313e6e7f1842f084e3e6a7f1cfe31f3d10be217843522e52bde57b83af148d2b4e58d82f915a5429e85390b99f3e465421b9176a14f429c21984391f31429e7d2843522f9427625d8b35021236445a8509ba1163e947cd84291f31422ea858431086e45ca827d4890a4940de318932913a1403e8f38fb9086e48127f2c5ef0bda323a7e5cfe51fa23f142198fca9fcb3f9421c843724313f9684d921e824b19dc0924fe38856460a7e1d15122a610ac7ca445b8c7e116a65acfc3196a45f421391869f8745dc8c1842923293c7e88682b522dd3b7e158928d222d38fe2a98c6e9c0b49040bf4dcbaa8e10cc21691e49b8f047c2624d89a76e17a44474d29a17a13548534d238eea0fba689c6ab069519363ba864c997b4c8c83b4cb5885a10cc8b94cb3a83a4c8264ec42b209d31b610e8777283d3186148818d07920e9262dc5a706552a0e3a7819115060e9a400cf1f1002515262cc3ab18c125c60c9897098a313d456c4b5996b2287a61bcc372a552f863b792ef1a4505760ae87e717c1310e19485b5256d2f865f0830d145128de51b8e5694cb1d743ad8603054e2994047820e987f395c61ec1e907152f4e1868bd2916319fc2ad88b098770bdc46e4c379a264ba261ad03701c63ee2613d3031cc5308e028824a946f56d43f649e3946e278a608c2f717452ff646a82f712552fb601a80b897cf00fc05c4be38d021d9410c83712a56344ca7e4be182ba28740ae82f913c92f461868bd097ab226c9744bd385ee2f8a5e8c2f7179927a651382f913d12f261b88918978f086ca614baf843a16525cdc66d09ee1a8a5c9c74f0e8e0b143924a37861a28da5c4c75d0eb6241c9f08264824b04942644b7b9f8610ac8f84a0994120dc41b689f4941328246054b6396a2146a503c151120d104e355836d08251056028841493c7278c5034b5985ee2f0a52fc771173526be52f8b88934f26bc1de83c3134d26be4d783bb140128de17b8bac93c70be44f149e1946e278220cc41900c92cce186956c946f0be44ff4a2985ee2f024f9c9f305f228da4f5cb33145227aa599c2f7061a2f4a514c2f914512ac60088dca955f567c195415d80f20572552c96d08fe2572551c74f0eaa563254cc42921192a160928e6295071d743ad811d273529ee3ba83ea94d30a14140836094cb024c4744911922210f2530c77107d527c64f88a2f952a0ec453e49f1a9320ebc62749e7a9b2324a4ead2330c8248c24b8c9710a952746069847488271dc420949718a9212e42bd496f819e0192483c05f13d923ae35486ab187523a630182a6917b088405981029063007c19547f38bb210723f8c1f528211ec6067815900c91ba68f1908b067246ba366cdc7117918ee1d583bb077a2a1225dc1f528d90f1e6c48c5d14fe0f1c5fd4323858e0e8c15341b182321ec20aec1eb04460c8c05981b10eaa05741bc8151286a05fc251c119251d05760f58223064602cc0d886e90c7602c4203815d0eba1d6c3aa86cd0976146c1ff8dab01ee047c25188948d9b06c4292463b82fe0a1c4f6801b251d12ee2ec8a2f16a2520a251c27f00c906c60f58323044606c423e8109019e034c41841b18fe212ec0ae81eb064602ac05880b30136088c3aa822d27de) (ReplayFast.packedGroup 6 0x11b62e684e50afe160c2364c9f83321bf41d1446d88da31ea249ccc509263b2a236cc9f08da034c23e86511b91330e43e95a2993f11b4069862d1b9111b6073847d099a01142bf8cc30a22145423687c51b4a327c76586511da218fc6444c9f8afa10cc7908cc7099e1d8429b8f2a88db13340738cc30a2e14441fd80450afe11f43a7875d0c5a11b4a7f8c9f0d063694547857b1892372439088511f960ecc6034cc5886610e46764cc3808a11f423a84791b4a11b441cc839086610b4758487b8b02160c75b8ec11a7e044c25a92d7088920ee0c980248f5b07fc237854a808b15fc02286458b02320225ec2050a3510260ff854a808b102402286450f5a0ffc73e84bd0b991eb62c1857f08fa573c23946458812011473e847d0b9a19141fd883b008a1d3ca7f847d08121734322851507f6327c341874f0a9a21ec73e873b03da079c2bf8a8f1892349433c8c07062243a41d9930b0f5932b623984750e9e52e264fc5430a8a1d3ca5e468383324aca204c87b081215fc2c285831936148464f8683181d21ee27285cc897b12f469246f58dea551c649483b88e61f14288841703fe12dc2a546f58cfe563a322caa308e512de37a86f90b6d113631687c4808b173473e80450a3e1012022ce7d07fa17342bf8045081211f43228cad10f616142bf8c670b02320422685cd008a0ff473e84090afa11f428884bf0a7a12dc25e8c711a4a20ec26d84791b1e33146a881f701a64d24a568d02995b16142bf8c670b0232046568511097e12dc25e8c712a7e20ec26d803d1b1d32b62bf887b8a3e31c426a84db1e39191620480450afe16046408ec51da21c2464686f10e461dec3228c889077138426f8ec490733bac2138eca906f034c23c48278a2235fa022c0450b9b160c2bf8c7a89fb025422a44c38a2e11bc1074045808a039a249c4351a11011628f8409008a13f42988493098513f627284cd008a39f42028eca89cb147c261c57f18e1124e26a8f2081cf16042bf8c80816f144427185311d4616c4261404589ca01149ce8409195a10cc2c0858301ce34fc05b8eb7092620dc41e84fd1d82197c25784b5099a136408695511af513f628895c6892710cc05b8eb7011a330c31f85850afa15fc249843901c233b401a80b902f2059c9ca81d3037a083c745846f0e1631aa05bc433198618fc2de85850afa15fc22195b5104e207c21c870b107221f46768e8b09263fa401a81d301c20aa405b817902ce2d5a073c4e5273a102465684330c7e16f42c2857f087233b40be85cd1cd21b2427e85f101ce21ea27ec2771c2d039e41d80e7092513969788045aba2102402295c9099a13f42728d8f1e3a197c257883d11264a5421c8e7702fa340aae4d5d11cfa1012022c4391cfa1024ae484cd09be102c9648045199d57262048cad0c7e1c2476b885911025722ae8d39d081232b421985830afe3b142b18ec12b9f144463d55c982da0aa4ac8539dab92102465684331cfa10b421c8eb11dca33cc2b1939d081557262198e7d085a10e47588cf309ea102aae3c5810b0614c463c55b9807e02daa9fcd2508e611e404680db00494bc673e95949b6335349788d43199616b46d84cad9cfa10cca9f8ed08b9b01642e684231b6232b294ac33f252956d62fc844325a21842ad9c4432b723b5a9cec4e51dc139f62e58e7d08114e562c0857f0ade3202222c5850b021112978cd4d1a3613a46a14f3f89da4e5276bc5810afe4bc2257c5810b06197c2574e7d8b463b5c21a8433084e34247758dad0a223c842c1865f0b02135425788450f5205cc0be8d951cfa00ccad94ed78b463b2c21684391d6233b46d68511195b3b042bf817302fa148428f8d7b1cd213643648cac81cf039c70b483f82e635ea2b1c5810b06197c2688563107e12ba2b1c5810afe1c2426885629a2b023401246458c8a385a454c5810b06135432f88a9273a12ba221c5850b0217e4221444581061112204c4091dae10cc79f4409807656d468a403b807610222b2c1a70ac912c62c08583022212c2addc4452b73207c42a55b588723cfaad3c665063111262fc8448ab23011c2e5823aab1b4edca4e850eaaf3504c2d194288bff089c2ff540b843a502a4b1c03900ae258aab6c68f0d2a3492ab2c3dd0d6e1d82ab1c0972b4d555e24a80d10cb64a4e03195569bcb00546f25129a52609927c4d129225a10c47c455578bc21082a6dc39729b5552e00c80d504c6196aaa3c67f2af1550e30b866908a519be339866f0ec154ee63b8c010d0231d2334c0d525b9199e33486670ec154962e486a4aa3b1bcc1d353f7a6521bec30483a48197032c9fb550d844601cc058923299671dd410e848b19651ace35a86b30b6d542e3179522a8330864a0c550786fa2222a0cd41901e1540e35b8b9c9a470c3469149c18ee627025e8c44d08f52b5639e864e9383086c248859490bb171442e866125ed26ce4d98ad505ee27024f4cbd113d153de2ee8760a3fb57943914b25ab722c925bdcb7b23f92cce8ac915d0e12457a4f0cb3313c126ce18682f9136553aea1282e50c721fca942c4cf09b64a12a6cc13b026a0f7c9e7820f03165132a69c025279e015c1724daf9fc64f146d74b2598162c543428b24a987270c1868b20a46b17a45724e9780e23a5a90dc21907d93f360a8817e968f486c91a84371f99)))) (q (q (ReplayFast.packedGroup 6 0x4a5e94b8b30a5672bec5828add24ce290a94bd2b3092a4a5a959cb310efa2b9432c52978a425712572c62d25192b2657282f9159149b617b8acea4332d5cae151af82420092849c30d137126d64da909313fd26d6184830d136943961808abaa1a30c241838a1ca17b1694ac24b0b9616121c58d50a38d1e1a542db5093860e2b9251ad4c306120c1c51a4b13a92e0c0c97c4a27944e0c1c58949d5a53a275280fc7212a4936ee15f944e945328a450e428d855e0b2c2fd8dbb00120a327f4c2852a693e6e15c92fc8fff16c43ff49ef86120bc44f749e5860e0bc44f249ef860e27ba7a1c0d3019a114a798cabb060e273a773c26d21c93b7e317815c9dab0b042d04ecf856e185269ac74526ed0a3e1c28d35051d3b2606882e49d8f034c31684950f893afe0638f3129a227022c9c2170aa6164a75ac77b27bd3abe0a8859891730ea480988b91dbd3a8e05186529d1314c40924dd59baa3cf270ad1ad205a0ad488c46fb8df60e9a3ffc29511750ed61da8313299e1ffca6347d989d638523e5c4611bf90c3e3e587d9061d39fe2e482368f0f09b432085d50b7634f416587cb0f7e1e1c123836d0be139f61648edc9cef11849494451aac64fe42284e678122119422845398a7206e42ba4e4b8a4e558a70ac66b0a6213226f4c24f05c9369635b95069b3f15746b24d798d5252226b3c5230d491f4e3e993509ac70acc30c92cf26c1309e61392f29a7b0b2c76e4d0789b6490a54ec2cb153909163ee82250cc2043c3dd8781048a341a691c313235d34561b78c0a859b197c08882cc95ab04540a0816327cd0796885913f070a453a079c22103b103b607681e501e5202e3b688091016227c4458ad50da511b6236848d0916289a3b5c76b030a15646b34d05818e50ba678c737071533ae2d185ad0d490da61da83688f6b0a7c04787b4998f0c1c1ba9320911f0bec31187731382124444743058ee627042488304998b42f48494c29aade2b9a37ac6f52a752f060928e629773044cad34bad8eaa49b41b04b6198522ee457c823f85e208fa216d21f243210b490b4b558e9a0e8a598d29717822c021d6cb3f07820eb46274b29a96a0002593c5c30b7e17149444acb87ba05549cd86b706bd295ea4081d488934eec32942499cfe092218ac3dd07be2c9c1898b2884870c543448e4b1c2a090c6628ecf07b61d743a583dd07be3b243298641176a2eb41898ba6862b090c6f48ecf1c2a331476e887710fa17ec18a82a92ace3b22121c31505523b3c70a83db07be55dc75a83f50bf22cc469e84491596038c67582bf1d122d54725824314ad2b2e18a8acb057e3a22565cb6108922cc469e8ecf006e0f741ef8b551c96295c6638acb1b3e3412663c315166211241d48ecf1a7a2d547258a5707be0f6cabb8eb519e217e41fa82a9198e02841218eae998f112470a87950f7a34546634a57875234f40fc820107be35e40ea833514ad2d8670a803704da3b22224ce1505ee112230ac02f034a0292224c3df07b655dc75a8ecf166234f42fc831505520afc7448b551c96185475784492b023b543cd888526892d561ed83dd1ac6566cacc8ebf1daa3d0c6bc461596aa0c5415f8e8907be0f6cabb8eb51d9e17e41fa82a90c2a090e5b08ed5066e19841214b619c2a4fb41428cc68c2b0f7c1ed95771d6a3b3c5988d3d0bf20c541548e151af200bcac0879b110a0be430a4b559d9e16ec764444987be0f6cabb8eb51d9e2cc469e8cf107ea0c541548037044a33ac757804b2b021e5440f87810892044c08785271d7e13cc6bc4b3185820c522f9cb4b06da2dba18acd231c2a0be41ed83df16620a842d883dd053e007c1968e4b1d9e334c69e82bb26fa3ad41fa85f3006e08943ae874b1d92194c2ea95670b762d545b0831510f9348e70a8ecf1662334c69e82bb07be2cb2598cecf1c2a0f6c1ee83df1bd233141578b2b16522cc4593938d0626392a598cd231d120f741ef8b2907b62cac6bc8b311c960c4c5934b318ea60f6c3a583dd07be358cacd8ebf1daa0f4c1e884d90e4615c45984d2387be0f6c59587530e960ea41d883851676392cacd872494af069452b4d15806e0a146758a9d1d9134161a48e66998f0f847334cc5806e0b2c6f4436b8c4e561a11fc36b047e4342655d0a3200a06a480f4c3f951231dc2af8c7097ab51e4aac483baaea3b1c03e883910763412512c22701021e0241dc4292c023b9a41cc43700f91a6626a924322023e6a348c65f09650da61b483130d561b9c3488bd483c30da418981e08d231fac3fd8c3e8c8b4c1c06e92928a8f147c35044e593824c9469144c38d321a442db4493844202cc0ed4197832e20ea237c0351a2901162c2857f008a319a236ccab091e2892022c04508da1b6c26187470b0615fc23e8c7b0a3e11bc288847901a6124c34e877b1b91124e2c1857f18f611bc28880450b8e20e2237c57f08fa011423687450e861d1c07386db0b0631ec28f896d0e963314272815308de369424988511cfa3722261c57f0c8a11b43a180450cd6130c2a381fd198e07fc3a586db1b4a39dc73ec77b0d4139de2da8dc910a2124a663c5830afe147c63d44c3808a13dc2c1857f098631ea662c4730f5a1f12261c46d008a19ac3a387430e8a15f423e84e50f5a1f1429c871b0e96130c2bd44e5897a11e2261c21f0985) (ReplayFast.packedGroup 6 0x222c95f821d0a3e2644380899f29a23afc326864f1292179c07880ef1c52019c218889c80430fcc3b488d903c6266c3728777175e21ac40786cb282a0ea42d985a90b6a16bc175890d10ca4afc01094c3125e3cd404d82c7054e302c33283bb11dd1da636583f307f20fec3b4932112051da61f9899b0eee1b945d7886b101e08743658d1507dd1b2e2d985a90b6a0fcc2d782eb121a078c4cd86e50eee2ebc432888b10c6212c10e851f13221b2c3b4890318460bc44cf8eb5125d1da63b4892f02ba18dc43989848ed34d24a5c87688d970fcc46c830d05ee267ca61892e85d70fcc4cd86e50eee2ebc435880f10c6212c10e851f13220aa436583ed05fa0bac0f58903125e228c18088d8914721cc0688de90ed32614389894e8d97272c1f9c51f07e62592332c571079a19921f9c96d07e61b2c24688ca8d970fcc465876f07e6078c3808021002e086c365857109ee13e405c87690ef6213c24c942f0c6e2572427c62d0ca51da61fc83fb07fe12846d5891715a605f499790530d920cfc92792f924ed1b2e3b7950f10d6203c10d81e3126e0dc43b78be10cf61cac1d483ea87e70fec1fe83f308fa1da223fc47f0916260a1f9c96d03c61dbc10e8baf10c6217c425889f105e213c1f988df1146241448d867b269203443658be1127217bc1b68b4d11e624cc30e8de887e71dbc5d7886b101e218c44f821d0d52078c1b8889b1af20fcc1f7867b0bde241447688db0ef63b7c329490587f20ffc09e88a58ae21422427c76f175e21ac407884f114a2f2449e48a58aa6494449b48a3843a1dbc1fd958f0c6e24e477f894105f2362244dc21d06e22f82439c3fb07fa2652433c76f1b19213e2b593948ecb088405992328ccb1deca3a4321885241c20f1c1e30642268a182c21b06090c864a283710ee2147c4c986a907f20fec4ce821d0642174c5d78be107e60eec4318341066e17bc47887ef298e241409e895106f22a648474321930e122c4d041e3926e078c28f8321109e25e428f86a90d5619943b2886b101e0ef41b88f0e8ccb0fec1fe847d091a11fc46889d10cc9213e49b81e30a3e0c844bc884f1146219c3b28873091a4c2c879487388fa0fec1fe876993a22a923b2c769175d1b961fd83fd08fa123423f88d913a22612190c99b131a252c3b285830dca0c8444d884f86e24ba2372c99b07f621cc313899913023bfc5f188d486430ff41ff886f2a521b944aa41e3926e561c28f94b52a8a1a043b283bd03c64d24493892b064253f20f1d599129626344c092e911462294427880f2802078ca955599877a2a942e95545925e266c9a49545130952d62da802306ca0dc4497836f06ce240ca5a894eab1f0fec311862712823bfc49c55878b52005c11d532180f2426a4c3c47d08fe4c844c3558580f24f0231bc6270c6d308e2f6848b06125344327497f86ea52624a5c3fb07fe1aa4355894a929323644c280c5184522761fc83fb07fa2272332c3fb07fe2524731897e82271994089556f87f60ff424b84a1132b034c23d4955932a1a0c4aa48738c42188c4c093491255164e3b984850c4221cc4338592aac31a0c2bc47df84061d822ffc6b706b90c6e16585fe8227044c1c2831b0fbe4d82aa3c18d073d54fe2df86412627228443b8cc2945f074c989463b945e18eaa9dc8fd082223e2a83c6230c4224849a4895ca9a3188c310898518474d2449745d78bae308aa65c74d0e49530e32a94bda6921262a5cc5b500460de4a5ac24f259a4ee4148832aa92f019ca44c3f907f636aaa17c6510c5e2482985c54d0abe15449854c438442008400b9305188653ca990c3fb07fa4c82356c3c50d594f9e2bf8585130123fe3aa82e091ef23dc34188fea73b06742bc494b9296398c4c6530b917e4c2c469539ba736266c3b9899ea7371db43b78998a72b0ff41ff95aca69318e49a4537788221ccc389534987f60ff406e847aa64b0fec1fe862d08f54c863168472a617063ca6552fd8862491a326c30d0c994a4606e9290a5f3171434c4807900e4c7a30dd5ef2606048430d52f18b4616b422452cf8082507c0eb4af995f22bfa562c059259d2ad6562837115694b5e10f94f2a35f191496e4a2f878628ba31dca2f0c765582577c307142922be10f8aee8dc70c1c50d465980b20fec32c86e325ae19148d786a7147e4fec457896291630ec445852d78cb21b8c02c93c9259d46bea1294df2b891b8e3718658a127424c58048af87be088c039884102fa024c8d794348dc70f7cb00805907f600e4a2a80d1044653ac420819725ae376c17486a7147e4ce4a0988af0dc614849784ddba9be376c17252d780b20fec01c83df28aa0344a7582231082065ca8b93392826168c2e493e527f20afc96b872aa5e31dfc3b0465980b21964967c03900f54a5e33784c8a4db49b44dc4fed8a3e15ea6f0c3710ba52f0e1e493d896c328fc1b04af9948652645824a41892a195251fc5dd0d8236b2488ca4114960da451f465996c22cc494b8067081e2b9432c847d092a4b3c10e877715f20bc44888bc295f32be45678fed1bc124462f78910a5af147c2ba4b6196c22cc25ddc0d3092a041a5b0d2970ef61d8c32a847d092a4c24aa492cf043a016421085ad2b8a4c1c207817302fa147c288859521d62d8434e885f242620bc6628de117754b3e5df82f115fd)) (q (ReplayFast.packedGroup 6 0x5062356cc63090a31ca34ec01704461a740369515112a529a34ec017020a4f6c06788948c9b1934a88461d802e56140a6814f112a510a2dac01700f2447a2d9c63916e916be28894248b53034c68f45618dae1b6c3b0450f839e0234a18450b855e1f02252d42508ff28fc444445f8922273a1ffc6b50bc50ff61de8a9487f709cc82f43f98aae15842ae8cb687e732ac81342eb93de26ca16ac54b0a8a1bc42bd41e983d20ef41dd8aa083d3305c1e18a6681e32c445229499162d030e513830d061226f2010d0d12125007600e8fc50862487a00ec42b08523f4200bc017003a24fa00bc017043a07a200bc01700420c2416a402185aa030c9a480208187005c17c801d1235008600b80f1003a18f4061802111e60bac1bf8079092e3ee2175c0170c7a125ca4b42d5802e030c65941e9803a005c06188c509ca24fa00ec0f1003a030ca2d896c81e3005c24580f0803b0074a4480c307f20fec0be932e81e3123c35688d4818f086c24887a2803b25b423e80170c7a007424f934908fd008e21891e4803b11f400b863d01860fcc2e982f9077a0eec1d5801d0046125c9a488dd01e2247a011c93111e225640688fd4803b005c31e80a32add005e00e80c70042005c3be802306fe01e414393df2545031e00b80c300420ff41ff89410a42148c1bf80791332262c063934d132e268434182d526462a0200ec1e907f60fe401080171b56008c00e85af06fe52f493441e980420ff41ff817d0a420bac4a081e913321a0c16a83ab12ad0bae0be80c307f20fec99792fb297a2ff423e80210a46148401180c30eee08742e9859510c6212c22f88c5118e234446783ab0d620bac34e445f85ee008c48e892726ee117c316892288ff24b41f9445faa460082208c6271b7d0fce06183e58eee4f0a1f1cfb508523efa1a2c42b086e47e2011c023002e008429193cd06fa1adc1fd83ff1cc60ff43b4834502e63d04341896112ca25a425280c6868b00841be81512b0a030c1fd83f900420df4997847d25f61adc0a8950307fe398c5fe821d0eee174c534938b1f9a07dc9928345077624e448d863712750d1661d88be804700841be83fb07fe398c01181e9818600841fc83fb07fe148c4cb91f523d210a4905402380424f342da802307fa0ffc0f442d581860fec1fe85d3280a11f423f854d195907a6341832a818f030c1fc83fb07fe47d48f4842b1f75030e06183f907f632d423e80c709324d244b68777175e219495f80c307f20fec465892121162042063c0c7002d050e2528e2c818f030c1fc83fb2641030e06182d507e64d249f383e507c60d9401083e107fa0ffc18388f90a42148c24180c72a7623f448088fb0e664ddc2ca88f510be1adc417845f0e7a1ce4287850b03d212940a188f68187030c46542d587e64d2406183e507c60084208929905aa0c344c185212a060d1216ad3492532008446688d511ae1484a8193b711a20b54463441187e64d2406185b300410fce0618021125a16a44618521124e2ff4246951110be20bc3768923018e104422f861d07e51bb641580208b53030c49683e507c6008417b852111a2235431b882b1199030e06180178b52005c11c40c38b52005c061823a868b25344cc948b131d0b56a4e8712818701e406182232692034491993db092e0b04a0740c38042148c11183ff0a420d941f085b50046007400b83fb07fa030c48d8927124a0d9c48e83dd279a05447e6832b02824a9c34183c91b2224a491389228187008429182230a420f941f1836507c2008c00e801705f21bb41b380c31332263c4a6863707ba4f340a88fcd130605049538d908187008429182230b6a008c2d480170efa0a1c11e92a30d6e4f347e686e106220cac094814105de19ec35288bd24920d14a3f80c30c3a1f94144933105a920ae31695228ed31df437046ed87f6250449f893b12363bfc31b89388d5b0fec1fe847d0902122c4e889808ccb1d3c393464f886e44ca326d2c1102116ce31783f389324e1a0f1c6b706c100860f1897900420fec1fe83ff07e6254c4b0896d1056239434181850b66219c10b857510c2193437681530a361d1432786ad126d0fce1f981e312a64c1401085b500460fec1ff86648c9f20ac0c283f303c6254c379896d0042258432787288d3b0ff41ff88d30d0623221f9c3f312f21da44b6897d0d3a20ae0f183fd07fe254c34189688d3b0fcc2ad85270b6a16a4010869d07f20fec2b98b728ed319fc4be46658cca0ca2372c6f307964ea2367c6ab06da1b3a365c6f32b51199673185248c9f078c4bc83a9111a24d41e589088c9b008429241e3804225e40f1896112da179e373821d1161078e4be81e307fe374c47281e3272a15344bc83f312da1dbc10b93b310c21bb4874893687e700844b041e392d2078c4b680210b661bac2c0877b12f20fec1ff89611092259473183f3128d16ce2a7896087e71aac3b790f310be21bc30e865285d712949f841e3a73625e401083fb07fe078c4b0896d12e6541c4b488cb109215fc2a786eb26960bac4b241e383c625742c2939b12f200841fd83ff12c225b44b9950712d221242a784850dd6259498882eb9cc6217c415894683c700841fd83ff10e61d5482740f18b16034c62140ef9fb63f9c2148ffa804300841f9876911b21b2c17581e313361b943bb8baf10ca) (q (ReplayFast.packedGroup 6 0x1da21dac54d001a0e341e78485078a32340b88587190214ac1da87091e150f1610182c328450ed6710875f0eb61d44106874925ba37d43058bbf0596130c4968dc2871b07846248c070a9a1d443a487cd12a22a3c10a81870a06322a0c3c3ab0b1231ec35483710ee229840c3880483c305c460385871902003410181e112a22a3c1e59513077657dc74c82178a523a4a0f0c1e1177e05c42c38c81001a15340fd82030b160f2424981db14364cd417b82171c590786006875104063184148951312a105c62c38c812bd212a462486eb180e162463d800d0a9a083410481fb04061d5c1e283ab076a322c3548771030e201448c83eb151e08640f08a1b185a02cc45e835f02e2075a0c3c5871902061c375858b18ce08342be87fb10de0e343108627051232249fd8bbe876b57a41e284a91892301c2a687510e9216242c383b5191a154c3938835297d154e0068c072bd212a462483c5076a32342a687510e920f3c3e685038d2e1c8a1dac5871902162463d83b5279a30b2254c00d0ea2080c1d183cb079225421e2c2090eae0d941af8c2d06ce301a10bc5291c4106b6510855114310036af0800c830b54246494143960a154457e400d8b0e00340a1819d12961f344ab8185129e25042a98c830c42085c2c38523190a4edc431885f109620bc5a6418582522dac1e28587190206146448b6b1aa6085440687b3000a06b20a1c00d0952050c09e84858b0e140c6408c8d0aaa31c20a1c4a9001a04f42a681430ea21d242c58729075212145b38c730d5a2592242c5870b16153c6418c6516d20c0c2428c6c828732245b583030b0e32042c48c7b027a574c0a18c708a07140c2ad854f190d140e63b855118dd12a62c3894b151e293c548894f12ae2a3c18183b918d900362a681fb0406161c00681d71296140c4a784a90ea225443a4854d0e4625044a887cd0cf61a5c4ab889b152512a62a6820303f600340eb85030b0e252c4a784a90b16069c24b8d4a8a0712a42a6820303f600340eb8a8f034e32246ae850300f925462c3860f8bfa32346408559151d17f64b08a950aa22a32254c54d040607ec00681d71296161c2c584a9001a34745b585fd1b3500362a687510e92256400644a9929e12a2006c00d1b36161c2c5936f0216254c3078c6b090a12a2006c54d12a257a44aa800d0216301caf6896c801b161c2a6895112aa4dbc0fd820312a625844ae8969152a076400683a90b0e4dbc4a989690b1631ac24295e900fa25b43208c6c92db397419c8f4492d357a42c3855b0aa2183c6378e5d0672139c7a24965860631b24b0c5530abe321a4aec5871217242c60649558ea21d24006872292a3161c2c593350a9a1d443a489511e1225642c3858b266a042c9b789530c1e31ac242898892a325444aa85870b1614a46418c8118ca2da4242895d190e183c24b8f1a92bb161c640858918f215343a887490e4619ec34b8c05113632124aac54d0ea21d24793895512b31c8c223872892af161caff49558b0e162c085936f12a6183c63584851929254e5b4855116e125462a681fb0406161c3e681d912a625442238f270a9a1d443a487231e521c2426f8c7692a7161c2c593351df6134c5b38c73060638824a8c52909a631ba4a7c4851522154c64147cd8b0e1f344a6c94d0aba38fa4a6ca8d0a9e2a224a5c5870b1631946338553150d252617c8a58809b012c0268146928f0044ad049459d8657a472747cd951e1f34638494199ae32fa49fc7552a4524f61d89404927705f497d48938cc2170438585fb0d1a224c43b87dd051d24e606b80db11c9242e4858c06926f29b42ac8c1c80c301846ec4935920a075a499c0970c120a8a498c0dd29d524be10f939f03a924b611e8871271d24ae06d80248e2702a405788d08c8f15b43894489a60e11dc949430f8912191a156c2ad061e3b72259c111096524a60448b3c924f309c94990ea924b1d543a386e0924709fc970823892430f3c0ee45d98bb253da48fc371186d005e00b90a2923b005c978491b802e53323ffc0170ffd130e00b84c288df005c23744b7802e12da224c0170891065e00b8196921b005c52b4909802e534a482c01729011ace00b86b29207005ca6c4901802e50f247ec0172ad923ee00b911e91f3005ca4348f7802e3492428c01710a1163e00b858e91eb005ca8a48f3802e545a3c7c0170f1d23c600b951891df005c95a48ed802e5132472c01729c9237e00b937891bb005ca564895802e225246dc01727a5236600b93ba91af005c9d148bb802e22ea396c0170e59235600b934083bf005c0ef40c1802e0302469c0172571234600b92b6919f005c95d4025802e00922dbc0170b6d0d3640488050fde1fec1a646698c2e114494786688fbf08043ef48cd806a28ba3b5c3c30ed5232e3b68d7889cb0874272473181b23a5a16cc2d90e6123262e28d06918f0a04abc4045808a361a462c0451c49230e0228eba917f011467d48b1808a3c52451c0451e2122760228dc4911b0114729488b808a37da439c0451a91219e0228f1890c3011477a4849808a3c32408c017279d1f0681b88368e63180c39846cd8d761b322edc5db17111e8e06987c4818f1dcc06342d3a82a4ccc169473d87560d9c6914733808a3a52389c18f043e5382378d51d07a11bb624693e0869b33c41a646b58ee2) (ReplayFast.packedGroup 6 0x38c4d282f90ca626b21fac08307ea00bc112866d1c5a04443c287810f7e1e54a7183470652005480b82a90c29113e112823d087e01f4afb875b041a1d240fd935b0472154c00a83290ca6040c172834705d633847168d2f1c42013474283f7022241520c3c0852bee0a2410482ef1a1a35842278d17050a4d6c99c93a705523d140c386411c89113e0d2802f01063ca408883f704120134425827f1bba391411282b72b0509261778e991aee0fdc088844f010a34ecafb8e93010608241778d77001e3ab47f48ce9005608a431383430fca1fac3ad820d0e9216240fd807d10e2165c0268273044a09243c582c90f86538ca6386531c26040c4f5444f801e3ab42e4866d0412003441d875104060e94113d5ef064e005411c837b1735003e21f83410afa34ec0428de7044e003a042c03f04121d6c10682c104764d5c2d2827f05ca3b52007c5870b120bbc22795cb087e0d042be8d3b1d32044432f83f700fa16f42cb85930f72172c674802b009a003c0428ecd1d25172e104843f068201f4142935b28263a342d1842919323a3a2bec5870b120824177844f2b9610fc1a08e9909b2044432f83f700fa16f42cb802f0afa379c11380810b261eec3db88130f160134674828526b63a347898ea88b2717ec754457d8b0e162410482ef089e572c21f802f06823a64088865f07ee01f42de85972bee3a4c041857d1d1a4d6c5c882850f1a3aa46748225009622422bec5870b120824177844f2b9610fc1a095f71d263a6403e85bd1456205c43f883919d20a1499c82a91d524c043208e12889f08a472483411ae1082631382091d0e113c7328341087d13be040822700961eca227c6270b0e16241148e472b9639d41048e8700fa113c277843f26be136469b852d1bc63a0c31382091d0e165c2c385890452391cae58e750cbe0fdc006883b094e204c7898c511cd514b615f95ea89df189c2c385890452391cae58e7504123a1c2778e6b09aa3a0c227807d0b2e197c1fb935f1a6e3c4c40984a71bc60afc1c7823b0026005415285b1065513be3138e830e020824743807d0b7a165c2c385890452391cae58e750cbe0fdcac882a9057e383c6f18641094e17ecaaf444f84121d5c3a486e10c4e3a1c1148e470d4a3a0c38085a500fa16f42cb85870b12572c73a865f07ee10fc2e584d91cd613bc26c81110b7a165c32f83f70afa161c2c5844f1ce217e49758813102e20f43dd887f0d22256c470897512d6184429686c50b2513be006883b1d06161c2c5857103a634dc2278f131ce2257c27788128d4b169410486271d0e161c2c482291c8e572c73a800d107610fc2e584d90d4a074c3138d371cd63a0c1048e8700fa16f42cb87570e921b842c385890452391cae58e750cbe0fdc2c5844f1ce2490c2fc881b0f6e25ec34089748d4b161c006857910750ab627b86a48413189c1148e470cda1d5c1048871047a0d841948015255e0c9c2e4823b055a35cc03e875b0ea21d240fd82031cca0e941608e831a6e2f0c7078653034a1904548422984520cd421f42298c4e10fc19c82291cca3ab4006883b09ee580a114c43f0452189c19c8e87055b003441d87212bf508a621f807d0b2e0ce408782290eb6083415682851fd236ec9ad941327ba4b747038ed90b46358472288c701020fc40198c991bba3bcc165826d00a20922156c43f001a20ec6d0807d06720c4468b885d04ce09fc6ee8e4510de4d7c6b080e3086e3b64ac882bf1c0e25b41658641055921be2e5883490bb01f419c884ba6b620d621b8ed88f9b00346d0883a8f6752cc69e475f80220982313c75b041a01f421f833f0676189c438878d028e3ab43af82bf25ba10c44638d168ebf56442148ed88c4f01f421f833f0c4e0cec756875f0eae0d943a486e1041208f41b082ef0eb6083472282e515e256143298ac28ebf0b1415f8d611c0e39143c38f448c4f10fc198833b0b9208f41b2800d1076161c27b86270d5a396c72446ad801a20ec27b85c90eae08241b0875b0ea2080c336952506520c9c3908015074a08ec11c8299002e0a1cb0083fe8c4f003441d88c10d4619b47244621856a3bb22a8c9370abe154453545538aa600cc0168cd08aa735f40158cee842f162c24f82168a573b4c3208e188a53206c1c645079d7257dc6f645038d1a167c9a244a986722172249ce451e16381c32082af05964c4a242c20d03f6162c084929919f90f162f485ed14910ed62918380871b16fc0198402842f4a6471341e1a5d600cc28341879db23d149778f0a830b0dd4ac54171843a1aa448f400d82e21d4400687490a9a1ca20b8c00d02e215340fd82030b0e17f4a708484801b00340c383cf090a148c0c24187830a15343a887490f9a140c4a841858752161c0c2882902e2255c4a5875b0e92161c1b885d308fa19444a74185875205c4006820d0b0e162c1e78c7f12ba061410e86a906e2247c2e98c6b08fa121c8158a2082e300342a68c0703c231241c68171079e121410b8187076a322a10bc2030432286c059942282e30e3460381e118920eac0b88587190215340fd82030b16076c74c9335042d0ed61c68587190207846248171180e162c2c48c7b001a153410183cf090a3234a938c2d078a124c29483b5266a508a249c75b041a4b745df87571c5a37ec17c82f10596322457f837b10e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212e87289b890774dd481e483991a2167241ac30328f5206e28385b682ef145c20f416582ee059404f47e581261ee23e6c22904c91efe2a980ba8f7305e40b3809e8f6f103405f47b5920a027a3d9c11900491e56384870f22e11e361b68c0a8f1707e410581068f0b12dc2a1478183521c3c5384761887e0ca229fc53f0fbd0fbe2fd8d6284fb09f41f7439d873a0a9a3adc12711e11a460ca816b832200920afc03d02be05ac2a98691017206d418d4757996a4a348534751892a4b9a3a4c48d07c901f611080d100fa040a396c1f728811c1e1ee8151013d1be6110840c8d8b0f7c0a9821f0aee21040bf807712091ab611180d1013d112e41b945c8813112c37c840908f51a9614d819528ae4b7234cc38f26051a462a9803d11da02e2173c81105cd19be02f805b013d199e16095ec8ca313b4ae6463fa77243ac2634627807239fa174c2e9235e4c1a308c493036a027a2f2c3671e1d17662ec85e52182136c85245e5899e134485645d99a524312030c093013d001600280608baf00142ec4561800a15822e5c005243116e600292968b3b001496b4597800a2b522c9c0052ae1162e00287b48b1300145654587800a371a2bec0051b2d15de00289028aa700145ab452b800a19ba283c0050ccd1406002912889eb00149ff44ef800a5592249c0051cd9121600292ec88b700146da444f800a492221fc00528e1103600294f2823f001408f43f5800a237218dc00526b90b7600282dc85df00144564249800a235a114c005271d089e002872c841f001446a420d800a4c720b0c00502c104560028114828f00143b0409f800a083a042c3cf031e15bca4d407d800a02bc05488d10166087c1ef80d1041e4b5c48282511225003e00280610841000e00580030141003631f92fe800b051c0078005010a003441d87490b121d5c27a94850a4901462488b08801f02140be80051db239ac00787490eae562403e4005ac0e00146a08ecd1d7202143ad87490b1601f4b008ed31d66014475e865108b501466518084800b003441d84f72c0e027c002802f00a1027e04180810a0d0146006883b013e581c7618111010a5804759887100a205f4735807d04e2089411e83f70f161f0c2eb83490b92393c33686ad0d4507ee3308349264e4b7c94a40858b3a02140a3c07d0eb61d2464b8706810b02140a38e19041a1d6c13f82e50f1a01f4007874903f6194c2958ba7059637b416082098b42061e2d29354828f061c0a3935b03f733bc6a0807d001e1d6c106874903f6040c70c86530a56038c4ff4187828e10fc03e82ef001a20ec3a88749007e355c9ee95330aa63b4c74687251db216ec385800f001a20ec2c385790ae606742718e011d85051e03e843f028e4f7401f95330e921d443928187001a20ec2718209022256aa104c07d0b7e10fc01987490ea200fca9993dd0e4a061c2668403103a1ea4007800d1076161c104421785824d5a104d39d0265061e00695f91075051e21f807d028e20e466685bf0066003c006883b0b0e061c08884d70afa20743d48133033a06942bb8ce90e021c8434c8d16830f34045f5842919e9051e03e8147086e33320a3c4cd00fa061c40e87a9028d080e32f84a6830f10dc7898d10828f10fc2668147022200cc0078130828f003441d84e32b5601f2026c5ad0d45003e104817d010a003c006883b009a074c3ad820d0e9207ec2c58653020612740fd820d020601f42c59299090a10dc75e4085801a314441d404d801a20ec2c3804d099a15d2026c1870412080ca27959100fa051c0268ce1086e3862026c7490eb60824329807d2b22513c10681fb042e33bc2958ed3009a040c6a082bb01c6276a026c04d2b223b6411489450cbe0fdc03e85bd0b2e00fc04294091bda3ae4157831a842f08343ad823d05ca082403e82ef289e56442a987490ca610dc6888641042e00fc042940919b633e415795be842f0824a27820d03f6040c5614203841205f43ad820d001e0afc96e82c5030e003441d874903f6040c329820309ea17944f48e1c840701f43a4875b0ca6080c68884371da5080e1778553028e003c15f82c5087e08a41018cef1c3225146a08ded07ee04442774203828e07ec106800f058a040c10b83f10b76165c00782bf058a013411484371a2e080c6668cdb0cbe40620c3c07d194e061c3ad87490ca210c424242038b12161c67195cb1a01061e0be8208809b003c3e68208801f08a4006883b001e013404f95e91cc1013600782090452003441d804d1cc23fa4671807d086e1404727404d8ea2080c02683a50492003c113809b030e0b1cac84187887e00bc0d2818704120bbc1428fe926b64ce47038ed9274e0aa47768f44844f01f43a88203009a0e9400782090b16089c1428fe90072504c6b089230b7216947a2878d265a124a113c751040601341d2800f001a20ec0c39591044e10341634227801a20ec6ab8d60830f01f40c388351a2d061e104800d107619b42e48226809b0924007820905de07ec101808503aa01f421f81870cda3fa42e48871089e01346669607086e3502026c20d041207ec7f480850206099c21f807d2bee003441d804d1a0233e467080831d9e1e6c40e83f50afb16fc51543f58a0233ba026c871047a08343ad82e500fa165c21f95f7009a15f41fa8e208afb10fc0d2875b0e92) (ReplayFast.packedGroup 6 0xe9c7968328931b0aa4ac8898b106a07ac99e82210b5201bcacb85ab16a20aea4c5c835129e19540f5805f015202bc0dd88d1055d07ae41a805f055207ac5bb8986931307e4105810283d720d402f82a9130e07ac1ec837f1225261e329877b07b10a7e14f82a10026169411d4923a8d606dc4914985800a108a4c1c66f04b925f61578553033520d6037883492cb004400c949f04750aee4a982bb045d257611081d6845308a428041b1808606c2481c3d11bf20ca4a8e42fd8e322592157c0ff01ee027a037c06f12060bf4986940f12c501be4ae82fd00de0aa43d782af2211257617e930d055f0bf49fc806f05524a4c3cf82ae92a31aec0a349378e9a0e4c1af49238b46003a2d0c97d045f08bc7a8843719390f5e0088950872b001420f42fd872a0bf403782a90b410bf603782d705fa0e5448193df0ef619541ef805f055201cc080893707ae212e47987b8872b240c9ef877b0e8a017c154839502a20f641e9838f124616722bbc57b0af2138c34142fd85520bf21cac90327be1dec3be862f00de017c15485770552017c48193df0ef601bc3be8983072a1e7c1ef82d70d4e25f4909859312b90e561ca83d28aef0b940fb820501b20f641c0857727150bf617e884a9307017c03793dc920701bc481496b837602bc4b5497d85520aec3cf8952923308cc11a80111231248e16b8362907708a4131422fa08a41242188f4e80df01bc11786798caa503c9fc8498860713742ec43018bb2138494142ed897e15ca117c22f00de0ade14094df124508be0378eb5045d0a7621b8431248a49342689246845f01bc02f82a92a164f7c3a2874307b20f4c10f838f053a0a6c1ca8fd711da0bb41438e0504a60adc01f822f03ae16dc9a984e30cf10bb602f82a907b201bc03e865504fe20ea037c2a90606261c4c2898900be0c04143825304a20bb44be92dd0e9e01bc49288df130619b4778497d8e5a035447642ed85da0aa4ac881eb25ba03544be82a9007e02ea4c4c98701a2505c563933c855f193c1578952930f00e414082e100de08ea4c2c2a92b220c0c1ef805f07a20f643798301259a0a1c1298983282e4b7417681ff01aa0e9cadc897d0ef21d8408c872c92fb0aa4589837112f9260e0f58633002e2492180c30304fe44241804981a18e42ac21b8f6892fb252c15d921092f700fca19430386060c021b9c4e70b9d0c0e02f82a901a20dcc4bd830307a250e4111803f126d0c0e1e6933d06064d7a4bdc2a901a20dcc02f807d07b10dce01c828106e608ea4b9c4d709c2415a4b6c11f270525a6803900b09aa40224b2c71f028d25462eb84208d7f1afc8548f67085642c235fc6bf086e10a47b146bf9ec210c485046bb8d7e1aec2db493787be0a6c1ca892d91a2027a25bc4b711af065c2a448398c0a051a181c5a51a890ae624f8916856f0b5c14d883885571b6436f814680bf0aa4155933900be0aa4155879f056e24b41818ed50b4a4cda02fc2a90556017c2d082b90f3e0c0c15482ab26ad017e15c82a905561e7c49b830305520aac49b88d70c5e195401f8e5100be02ea49bc3df0072258c9e3823701a2096c75786ad0b4a01bc96e8093054a064448448d785720aa4155879f0f5e3f2c46b805f81fe017a491c655279212622d0c039046e01bc48d82e500364fd21b9c06f05c90ae615582a926720ade15482ab0f3e4d5c15b42ab8b420aac03c926485570aac154959106060ade15c82b706e520eea6f84988b43168415582a92b2225944918039050208eca6f85a327ca25a4214883b057648ea491c2ab0b420aa4ac8830392a20c0a487d45f0d59168615b82b9055641642d082a92b22243c14394df007208ec2d193e520a1243e15582b9056e0aa4ac8904b05023d522d0c2b705720aac1549591050a0dce8258f5520b10aae15493552bda1694037896d0b4225cc1b9892312f20aac49b890f0d9248fc157912685570aac15c8a39227125e6a918ac292470aa49aa85a512da1684ac88979126e248c496843301fa448a4bcc2ab057244e48978433086e448c07e8f8e92e70aa49aa85a512da1684ac88285125a0aac15c903a92db0aa49aa806f007e394405d82a926aa01bc72885a5007e3b24a0b82511a8a00940c8896b87be23443564969a45a0aec81f4965a4420aec81e495f9f62475c21591d892bb3d2c819842b2069256e0fc820b02112566084820b2139253e3a589458eba194a496c92d1246253c21b894492af3394121442d885a49c491884292449255697b8132919f233c6fe495394a2492c7ef84291fd5193e7c489530c9e3e2a4a9c42908563e3241dc83b208125464a782bb208210dc81e494fa47610dc91046b38d661b82437c16302de027a00ec01d10de485a4a5d1e12071251615791249283517c8314937a24a0abc91d492d9fa60abc7c34923a2420abc91043039fa60aec7a6430186020c0a48fc9252a4524662d1826292271dec329806f03d62364347892492070aa417e89be91bb0b542ba48d78552237415d904111ae3d3246ecfd32476235e13c89be91831de4392405f807e034411e8037266e168c2d2806f1ca2505c05f82a51182017c20648d58322027a460c263120a234c04f48bd83fe07dc0ec48ad8e9a1d0c3704891839206f404f430386062872438c0592526376a437d22b086e3f1a42ec21f1081)) (q (ReplayFast.packedGroup 6 0x12fc2b981ea8c87041424a800f020608ac11688f10d72112231bc37f0197032c32193dd019618dc321c77b0ca650441c086290c5627ba31bc17d0752041423e83650ba516e65498c930c863132180d283060249542ec45a98af62be4078942d1eca09e46d740cb87021df41118365001e195423e849502fa05a4290891d0ca64f7c12f841d12de032c07b80b305822254541855d8c76174a065c77d0ca618a49ef94110a460d94a1b945f1e86032c2bd85490bfa2be42e985d105e226ba2adc3d511d20b1a065d45f0a4605d41b2800f019607ac1d4854d28151436a608578847f047c2dc4229987e156c2ae8a94819742bc9d8400f801e08a446c80cb12262d141b88b95069e2af2065c223131a01e42d488d90452003c489850d0c6e11f4565834f157e08743bb9451047e217c36090eb124e4cc411e844f0146032a565c91311b2003c55e8b6f157f0dc45a046378452088c4c680791f9a05441ee93db020a0334067803d0c6d2af611486b7279a148c3b48a4d8cda5492489c8d9001e17cc114898d00f21df41439523123e4f7c50395e52b0923661118229131a01e414385a92aea4a4c56589131f8518de476845a8a1b093c9e4434f8ef6005e4a7884d123a247c1778016850723640a3423f96722e545bc86371715040608080f9013d08a60078365047e08f432a847d131a0dfc1bc834f0ef64f7c0078365047e08f432a847d092a4a4c4c6828306fe0de41a7877b044600dca088ea30f9a08a484d945f2a3e14321a7ca4d168a2e545a98b970ee21aac1de834e95671df448e423f95e24f241b2823f001e195424a8ab3157a003c5b54abd88fa1dec0078abd1d464f8255ec00f16dd2ace1be837f15822adc5598abd0822148455f4af186ca2b2e007865508fa2dac526cb712836174a4c6c23f001e2aea4a2ca4d1691243e1a091808b333abc111866f0d5a09821ebc66b024d08fe11f823d006e2bc413383d702a21d7c9ab890e87af099c57882230b32503c31780d1286e4cdc728803f07ad166612f898d04b90f5e2cc80be847f003c9e483d7047d24a6494886e87af0d9432a847d27920f5c0078aca87af1df44a2877d04462bc42d48267001e504475183d695fb0dd45b74af184ce4ce211fc84d111208fa286c0110cde143484a872a95ab02a4057802495972dbc5b58b2d05e24f82563c95f0e162dea1ebc79f04660f5c84d46f987b21be41e94aa58a6615ca11fcb2d047e2d2a2ccc5a30b4a552c2cc840d05492a861b78375181529361e18a4c95331bcc9d44a8dab8a52a49974a818e9e1ca252ac3bd077629521f4c77107d129c608f84c894db1c1c1c893b88de31bc41ec4a6b8e0e025447a4a5987b60f0252bd30716c1032e59c80cb16f129462eb898481f700d407d802494731df432b43c18d221ee204cc1fd0132234a1cdc3b9078229c2196c39b02420cb2517c3a503221d841d044fd832e13f2515c3291de125366368c708aaf25346408c710aae2a3a513c55d15f528667d1843123091af635e85e281e331dc0788a8918ea25fc63848a7a04a45dc8cc9075228a229c8c949ff87b6027a007c00f0ca927be00b8724887300f42494435a01e27bc21c843523d927be7d984331f7d1d7e11a82330b461d7a4f5c5d1180d27a62e392c693b731b458f49d198da2bfa0bbc00502ee027a4ded2211fa610dc91d498d8b463ba24b2c22f0c9e0ad44a948cf886e3e9a3dbd16d1f2e10dc8b04421a2da3e5c13990d2801f003c3db849500be0aa43cf82350466168c0088421213522e645c805f1e3e404a3dbc98d001f003c32a407d8486337421b8e34801f55d424a89bd00fa017c15489d12aae259401f80f701fe253ca0887b7288a4d54af685a308421074007851129ea06d42868cbd0a1252523dbc08b2a9a233c3db4965892a555c4de82a91172259421085a30b562cbc11d49d180f255d402f909a939740a48108429204526fe02f9029057a46a24dec07d00be55d48b0916d00f226f24d6d57522c226b44dec4371f2d26b607e80f92871240e2149160864341ec190907280fb0aa403e89ad007e42541118655129e03dc157870711a202a41ec94dd120526ce6168c7b177e0dac63349ad80fa017c03c95752632268c21b910f20420ad48bf49a58b7e16ec8bf49a380be4c6a4d0d439019e033414394432526010c47288ed2586413a4c3c05f1c290826885915d056a407203ec2a9041218bc4d087c700fa261a4d0d44904130aa41048079055224cc763805f2872565c2d58b512aea426a4cfcd6518e126764ce8333067e421a4ced0bb066247324cdc6bb28691836049860c83c313840f0499981260a924cbd05f060244aa4cac8892425264e046847a93230224437498f82c6116a4aec2af125300f4494492d8e9a257246ad1ef1f8210ac8fd40fb91a22352037c0f501f600d447980a91259017e02f806f131b0aa499c406f80de01e402f498b823e132a15dc6070575257630586ba92471bf49c848358ef6194a2d0c93709dd116e2a980be80bf017c037c06f24c90e5e0e1892285770e5c15041eb82f605d40eb405f906a0aa40f582210b52262c99e959100be08d42d18b510b41017e154898b2b220aec4c682a91316517c41a894f03d61fc422d8655044216a402f929312464a6c210895d0ca6168c2d685dd05fa1d0c11d83d3002a) (ReplayFast.packedGroup 6 0x2efc178909a8fe7010c94f47cd82a20f7403981010f8f048462d82388607134c181925889472b1c251462990a24f6a30ec5792565128e55583bb18410dae1368dae819701e4111801706f205440bf800f019602cc1b5852309464f321b5c0ab06f201e4111815102fe0dac12a889511ca149408c92f286d70de4ab440cb86d6005c1bc8079044605440bf8103019e033447280cb279a293448f40cb802e088c03c8103019a0de40a8817f019e2394065800e86d701e4111801706f205440bf83dd001e0d3c1b586290ca90dae1bc8079044605440bf8103019e033447280cb8a4a4bcc08c822b11e1005e00b836b0ef6088c03c861d0206262491980cf019650443e640cb802e032cab4478d8ea21f1c3c68be48f8f0dc46188b8d15251d466458371180d187600780cb002e1874111836b016202ac4688655129e18a600780b10ef603dc30884ff1726194a261d1eb23ee10ac7de436b802e032c0078a410caa253c23e84c3016602ac05887c701ee03fc1439293058a0b04aba940f0c3a234430884f9055e147c1b5801d0bb70f8484d436b803a0dac31d8199124d130e42680171482130c06580791341150e15f8c568987032c3be834f27be005c065800f127e1da43be85db01661f1c143823d058a0b0411680372a461954a08891d089218a497289ed120e03fc261866b26c6006c4be857b0a85176e06580172a461d44143945f0446176a3a8c079002f1d4400b9212836348dc58a401783621dec06580168ea306c43bd80cb0caa4f7c329894f17b623a43e380f701fe003c05880ab0ef61d4446888fb022a184444a851f0fe625ba474c1b10ef64f7c3298bdb0caa11f406588e90fe22364a1b93c1019a033c4768aff15d2290c5c68adc91d306c432a847d282226b41d481eb03621dec9ef8653282226b41d48ae50caa11f4065935b11d24bea4d6d53527511d96090809e882327c41e343c18fe24cec9e0420d961e2c1c575841115a107ae2e98afe8363032c00781eb036202cc3e383c1041a0b04aba95c1242615e43b28aff124f17f47de920f086e47aa3f2c191055d08360f581b10f8e003c05880ab01660f6c065877d0caa213448e80ff01ee1b8410684c3092623ea1e0c637036307ac06583c128be50443f281b107451f961e0945f001e07ac9fe80cb07920afc9eb87e52426157646c855c83631fc4a1b81b127811f96426877d123a1b8410684c3124d1d962bc895f0eca17f44a047659f7a456413c920e878307ac1ed80390caa03e403683c08883007c0ca844083d7032c00781eb0eca02cc3f2921307aa4d6c4d6495fa3be453c13c8fb08fcb1f1c3b2c1eb0196003c90987e5020a11f49ad89ef1506236435393d712be1d9431d4a8393be29ce56e83bd160927be3f2810508fa032c0f59213001e0ea41ea876527ae23644ef47e5801e19544a780f92826168c2d29393279227bc16387e5054d27be42583d491d3174c47449dfa426174c53c49b3a80a174c2a6847d13bd26be025850b8baa142a4d6c63b132f477c7d8843723ad23667b992148dab4d64869827122d9190e871914f04da477a315d2051dce45522aed21315f107ae065800f0efa213437081eb0ab702c4a9941eb8efa194c3158629109a1b849ef94110ea2003c26185c904724fb4a929413002619aca2f855b08a653fc2b992bc8197003c0f5877b0c8602cc06583db07961b94379872902d213dc2ba8199055e1952065c00f03d6157432180b30ef6032c32a865306fe3b7c1628bcb11b1190e0f5855d0ef61d44065865527be11f40be82230c8626ca2aec1eb0ef61d44065865527be27ba213c42721f107ae00781eb0166032c1b286551482253ca0887c701ee2a0c54a817506fe164c0c082c12aea09fc116940f135a57041d08579262e32c428486d5135e1edc2ae8996935b195423e809b078e00743db815d0ca61d8c4d9851f0a222d1c36a89ad14e621d42698c70935b26b45544a958c6e07aa541c1eb0caa290400780cb0582503c4f7c38108fa27ba53ccaed163e2b8c58e836915e9250654783c3191907ae065800f044605f40ba9437177648cc082945f019a11f40f58941058e185c53f83f313660dfc28f8c070d4229e253fc50d0aee51921f9caff151e2efc17883f2932f14246578bdf15560fe44cb46d597de308436a8c0a83d705f4082847d28be003c1119233177605d40658a7f06fe07ac1ea822d057e50441d38cb1180e26cc28f8a7883d729fc007817d020a11f4a1b945f044648cc5dd80cb079250444d9822b11e205a40ba898d03d6049a53fc17d020a11f411192331776032c4f7838094f315ec2ae8c8c93df14844d9436b86d626be1de83bb155526b65558a7906d229fa4c6c3250d720c9a1b5cc0f17de2e941b58c18924f4d9ca92491397be2eac5ee8ba506d22eca474c2f1177d15766389267151d032e1b280cb0aba0dfc3bd865527be194c23e815d07c923664d6916c8c6f0b14007455d81960d9400788d90c6e02cc1bf81750caa11f4160822d2aea50442ae95c1074215e42fe89128abb02cc2ae463791b2032c1b2800f058e0a14115822d020a517c5209411258e11f430b863711d214340ba85490bfa15741d18913a62e32c4180850903d2174a474c8d902fa05d44a048d987520d94360c65508fa174a0f5c51f057e08ac1d388f107aa))) (q (q (ReplayFast.packedGroup 6 0x4cfa3e5cb2f06e20d9c61c43998362087c7e68b4907311d967e48437245d0e660d8938b029a087c660939f0e5a210401189850b5a3f341948765086a37f470284cd2422168c22c87cb26aa24bc4a583d315960e0c7d98029073125a61439356909f25a44b990472099157609a813b0372204443741b18aba0a1c5a9877b109d06160c281b096a71dec21a8dab25ce17749094b4d83fe082c528484f801e213c24c4b49850e484a2aec287168e484c5a382870ab92d1e4268888968b123457f4b3d943602745474995909a265259cc08710dd2cde10f939f1266075a587cb0f18160db45f74b2f98160db45f44b2d965a0cfc1999082965b427c19891bc962f023c4374b15806600b47af40c181821c92587c36706e23102032c8d100c92c2e35d888895c3484c706476b95ce28f43b58ae0926702d405688d1271501860478060883b04642be43e3924624cc3414345883a107c2d58e3a8047008c1a283e294a7017c5294b098efa2c1e00787e70ca52716232809e936f27141d889b695eb327c2b94af18c0e3b52576c3e515811066521809d1371056e0ad8418856b017c15a4aeba05210dc7a44ae3810e264a56fcf8105963e3a15ad07d20ce0ad48024ad1839e50c220cc0db08312b363a6890095973c4c409881f25a647fc21b8fb6804747b40118fb2959300c4ace4ac78bf6567204cc20501312afe0ee95e50e5528dea7895c1146d29162d3823a897312e4705469b8d261a6c2db4a27948a2c445138d64957b2bec57f8d9f14852ab605a80ad12012aa62a980b88d9f18bc3674aa18bda2e622eed2930bb92a56181832895072bac1b38ade94ff003c24c4a5da6e230d48aa45dda1d610746fe85dd06c1295635d835c873347c484693432361066e1cc819a949b0c0c1954a41a47a2c024c5c5791316142251dcbfb076230824ffc3ab077a313a107c6b7041d096e8e391bf0852472a107c8df04b6083a4f8c3fd14c60f0c60643fd87760ff231bc1fd0c6d27be0e581bf013d20de23a88370c62353a4f2c00f01d6028c76449bba2ce46648a291110c3e465a4d9c1c70376027a496c75512591d962d193e28bb341bc8b8833922810c0e08e876486030c042ec84df06052356a6f849687ff2354564425b84b60ffa4d6d071099e41da29fc2e3221108fe29f823e934341ec8d5833922912626956866d12f7048408e89ff064d25ae60585ef246920e67f28b010bd22c0a22ac83908a92546836915f067244fa46ac30911a924fe3bc86e09073180441c4927a0f60d048d5491d9602122c57f46058c02181415549078a621312372c6e5006600c480248e98dba3ff2110c221178523561788ba68f4757146d686350f45234e34a820e914330244fc8491180d1fc63f8893285f30be4566489388c2553c9f248318ef21c9a3ffc3dd12a11ab6356830914751fce9fc937d25211fc6a7786168f9b2f3488e47c7a0ea137c8cc445f96da117c5b547b1892e11ecab18c9f2aed1cc60ff92dc878b0ec457a430f878a2ab42f78a4680a326ec58589bb061e0142372d021005e41c2367d4e70f1d1ab651d82f114b90b8ea9780572a5a034417146a58d762402326c05f1e61192e45092d51b4d18de0fa81d4801b16ec00641fb867e07ea310c151166d187e19b88928c3b017ca9f45db80be4c621dcc3b914a916a6054896a8b331dc4367454980be3a8a2a1c5a50ffd12a627084a88a1b00c431044c380be559a251c0430c3d1256160897a881318c4204444f81aa1a92208c3df0d590fce0a78730865b19d419643d7871e169c15f85a510620a921e0c76d0c950b3626c82cc86d70ad46ea40a380be028a191c9e524d903c6246864c8197479c84884e12411005e33683d6801f003c1b583230196005c0a880b101e22134a08943506c631f49d4436b8646032c00b81510caa03f424a800f016603c44269411286a0d8c1b29293058255d41d0841100390c8e31b80ca84933564ad88bb881970f04a2f801707ba1fc43568105092a03c4065800f109a5044a1a83630b324a4c2d185ab0b5a0924a1b80cd28be0c8c1d4836502ea150caba89b306d50f0600b80f1109a05f4a1a423184620dc45508b0284632a8456e40f1802e0f7400780f10caa08c405880ab01ee03f407f88d306fa4f042918610846303c43be891d0196005c1ee823128be16646d2436b91d22bfa118c0f10efa247400b80cb27be50a46d240f18196005c1ee800f02a2195424a884d2aea1f1c18e87cd046202cc05882af058a225411c81990b46172437283c106ca0d443d8841d02ea15e4288851f0c3a03c482f836b19790f064448063003a176c2bc84c30bfa128c46a4231802e0f740a88655001e032c24a884d28221f1c18e87cd063e4ff4111943711e208c40218ee307822f0c227836506a22d6c57c9437019e0f041b2822317860334a2f957508fa14341638617053229fc2db83f30a92178c2fe841f0a22147c2d4450d819e55d41d482bf0fe6182c28685b70a92178c20f85110a3e155c2d447f39e8616ac5a885d311d11f36080819511e91f1e0a883dd0f9a02c43e382ae8c3f187c79d47cdaaea11f411181510f9a50dc91980cf019a4c0c3f993c106ca249c11c8015065657bc2d685b1120d249eaba85a30b4a1724483cb51054e413c163850907521534483940515fd241eaba940b11d3) (ReplayFast.packedGroup 6 0x1ec41ee8851149a0d7c3a2874d0e4a262a3d8c51f286e01e42528c3f2826168c6d685a70446041c163800f00e601b452c816727260c9c46a8a650f6130fe9b2943685cf0b9c444410b98da042a61bd0430ec12a861ad835f0bbe4fa2252cb1d154230dc0b383dd0202306428f84a50822003c03c9575187130de58e80791542059c208800f0a3e55d41118c37041603e461dc39518732cc465a4c37963a01e455081670822003c2918c190f7230d65988ae098631bdc4c54211842243ba550d45f03fe01e460c8223001e504c99c85a7057e3bdc24b93f9118e29b42919213166220e48ad421184222a8260cc17d163918862d88620921f243c8384bdfa476431c1a092889713125c6d5460f8332183a592c70b12a52c761118102963308040ff8b188207003c081810496330c0c956419b87ba1c1c181809303350c3e1dd830e90172c7458d83e90bd2202a081c8e7020517b62f785ed17bd15a60d385688883022c22049c58ea61c924ccc3db0c76384241bcd9101a620dc4e2847a8abf279c2f7855e913701e4a96939305c610442d589988abf2c942af830e905357fc58c889b10512c666648a8a8abf15642af8b18937745ac8d391a5228e15b488942b3a32e459c88882b313752e1691191b9067242625c1c03f04712db613991aa969f3e147cb8fa90ada3e4a5a1cb43243d1b4e369827904da3df25a1d261238244b42b6925e839302f40e487be877f093ca6f439b877e0e6a54fc0a315860f7c0a34a9ba00a40b419c901a8d5f2fbc3578c188ec32e243b04995817a00f44ca44cf89b6133c8d04a77969e2e0c5c28b4306d22d72434ca7715362a7ca25886890832db428443fb9eca0fec4204c2984e64362613cf4904e64032611ca1b05ee2efa608cc1113f130862bf85830b0a326a607c75525b92d4e26a9176963f157c5104afda406479c267920095d7020457580a48fb73f4413590f082d70e7c3ed816a835b06b450d41398272089a56dc135044d292617b8ba88deb1bd48f143c7a33613548d3422984520f1a51bcb1f15f926be56d83b115cd25f613589ae851b09b41464961956229220d9c961036518d62b88b528c3f185c51b456d8566187a20bc635082d12e62b684b8844302cc11046038c06303a07dc3db01f5091619c824481ff03fc4be49af8c8226ba535c22314d5184601e86108dab24ec84d46438daa190a5b6c1d90312063c26540a7814e2db23f9caf7193e1fca60ec329064e04849c049c980be2722607c2db2b2d2a9e5538c0097fb0de47e64bfb8ade13225f5cf3b00ea05442ce4901a9ce09643aa8900844f08f401b82268abb0f7c2ae4bdf87ca32ea596cc0d07622fd2565cbeb17bd1bfe56586fe8dd32cb437442e78eaa0b9a249c04309252fe68a7915f066e44fa5f5cbeb20fe0cec8b84beb867a0cfc8374be398122f8618689f897bf453c8af834120d92f761818324969b1fbca6341b3836632322aac1f716990f1e1e3855497b71f1423a863508452f4e510830d19210f56ab083d4979b09cc82d4b678d4e4a445b347c78f8e464a06dc477260e036a5e4c39103ad29be2f48a6e977736145fc4bb5a33641e426c91a6976709443c74113a29a468488c8113231d1aee35d83808637070c0db831a975f299423d4baba45248e4214921c8b67537c2d9435586aa0e4c0a34b99925611e25cbc4d722ed2e261ed83248b672e242d94aeba6e64d82524d59f08dd0e566c883948fcb2bac81045778aee18ea28ec3db0fc90b5628e82d494630bfc6e849f397a627ca17fd3f905fd23aea7580d901ba107a45dd43b23451b4e7fd826b22050bfe45d92930b460bfa1e0c863113e0f0447586d2940b03dca7c406580ca0092488c911149127f65188a0513f928ce40882de941b09b413c8f82940b28cc502836914192e4e624836919192e469818508909f3d94071884e971745e48c084d122f52e2630b931495ef4fe4ab192908d5b50b4269946c85f302b405a802485e31ab41d782f915ee0bc45da42f986120be235dc6bb168d036e23a847301b6441a45dd3f9252622eca4182de83d307a431d8545060124862b8892096f707fc0fb81d496f308f401b4b7790224b725b9c8f1286d2da61ed863a96cf4c1c12e8bdb00b611ea495c0d712552d5e02d847896a704f44904b49a77e544c0c892ac8ccb1d1c3324b47a74a0e0220bc4170d7927166a789c4838b07140dc809e8ceb4e3403a867529e12cde2959388965f3f3c90e843724712c96a808b22963f4a1492b84d124c12bf6943925b09aa4a02565cff91fb213447f04aa7980a153c6034a3b94760ef41d58c5c8ce731dc1d88c448aab2a7c1e18cae878b0f1458f4545ab8204941d0839f0ce6481a1fcc18f0a890f1e1e395c107f22aac2aa8aa6956b048c929497b92f60ca253ccafd1569288e476938a932b07043df4969839206f42e54933926624ba0d8cb09036121067f193c5217e13548544399944645cc926843124c108de00a801f195208da0d8c287132a21041cc828703624fb44b483cf12e750449d4496987320a1c0d8896907520f2446c8b470caa11f44ef4969850e2364539899692972c946148c0a908323641cc81b1126624bc1e783a9166e153410f8fcd17860a1ca028a788733252c1cc81b1043e4e7c3968cc1108225a40eb85710a490e661cc894b850e)) (q (ReplayFast.packedGroup 6 0xb8e8758da50a490836180894c81e70834588404d8b460132075c54108a9012602480eb05c6088c059851f00f255d4007816701e63bdc3c5942b187503ce17180790a46059c02480eb00da088c09e8073016624341d482210c6a0f0423e80f911e61c1c04f921313be00dc73d826d1c1903ae216809b05c601b4024813d2aea059c07588f300de2b54079868906bd03ae00782e300f2059c21680f501360f04024813d2aea13342d489b3006e1a2407595351c1235ac7068e3503f63902216c2e300f2088c007842d1dee1e2c4e384111b2249fc29180eb10724652220c8eb15ed10b617181670a4603e41118049078201e400788f30f72104438380eb15c10f060be82e380922c74059935700922c7405780b32aea08ec2d182e301a603dc5a88daa85c72c7402480b3015e04f405488fb0476169caf683790e26147caba859d064e03ec32382e3236a2b54079835f89c6049a171c01b099614244528891046f01f44ab805f167d03ee05981d313661be43a587530e45012611184a500920f740a8855305c601b4039807901ea03f401280fb060608dc0be835f181e2a8211bc2c1046d0b8e2168223009213fc27c8137094a0f0405882e32aea003c16282c111e21a743958707092e4fe459888bb0f6e183c31d442d894a0f04024852305c605441ee95750446003c28f842d02122cd40698395171110b6007849701620aa49ee82c12a664fe459883ef8f6e0fbc4b591a9222a45f483d91ab083717ec38583b887df0c3c49343c1894a4d5c171c04902a2088c25283dd0aa60de4ac288e504aa0a1a024c4a505c60b04252804900f214fc036844105c602ac472822300e6234428f80f501f6225407e809b2aea0f041f782010d12049ca9a863b09c61caa1f7c0fd01ea01e4039806d0446003c04f891518710f0621686592b8a24547088d9085c7129402480f500e601b411182e3011603ec46883c085c71294024807905c6279407e80732aea147c65a80fd28121e8a1e0c89b1d390e6e7ff826d1f0106665a78fa6817f2c9c05f92610b82497a05fc5bb0b7a498a024c4a5017e02c40559575001e147c291804911f604dc34e84970332484c0078023230e24c45984199894a02fc05584410162012447d84ff09f2147caba80ff05821cac31d89412b8217f414388bb284a0f8401140ff850e509400e40c1a3523ffc135910480930ed4aba80bf0a3e129405580b111a2088c024895b166a01ae1ca8daa8093003caba80bf02ea148c28f84a50156110405888d10446125c1cd822d058209fc02484f709ce066431d806b0e9652c2035c67b0c762f2c060800f170e1dcc07b847d06ca027c58c806b01fe065c41493110782218c605957317750f061e08641239e0cd486140ff803625bc20d80ff08c21e121e0c981066a3eb421b91d0818311f484d88bb08c256b4414406b80d6302c5dd85e90d52297a035c06b018219048548335238106665a493630d3d03064c08335238501ae83883352285012622080490e961d4c3928b6880934fe425280f708fa099c0079575017e05d41b285230a3e02ac22080b111a2088c04f80c107de302c3b8850b02ba0664395854d0782012444a8191170e2f2c5dd9311276a232a024c4410e56153459384a508fa147c05f80ab01622344266800f01c201244b7840f0c3201ac3208c08878315ac1e09139220a16341658ba48ad710dc2f48adf174d142e84d846703321cac2a689ea87df03dc04f93f9001e0fbc44a8191170e252435743ef964e03dc04f800f01c2012400d896f08c2119c0cc87010ad62f741c186af0c3a0d044c0850b20d60fbc85a450b886e19047ac850b1ead1876593861d22762f7c1f792748c3b10dc7c88f83200618747f746af88760d0421ed07b086e3d6a21dcfa9086e46aa060c0f7013e133400780e1087a1abc60580c1112a06441818b870bd22d0a060cc0b01ee027c23e800f003625bc20d840f08ce066439580c10ad615343b183110c3210ec2f48c1f21e62fc460d8b4d10c51abe3578765068242a48348f6112fa41723b2d0f724c23f844be91308d5f26041a0926283331dfc31d8a2f033230c22b5c72b277e15ac07f443d921e45f460585e9181101ae035843c8c332084411884710ca1634357439b894a02fc007849704ce55d40ba82a90882133407082c104fe1edc00e89bd08c20e6c58a87652b7e19047e885c300d6012c87843b98b82186497a92ea8737487c7e290ed12fa448209fc3b9073502fe05f933f02c604fc0ba84a504460a1c11e803708b502fe22084a5044600fc9ab823b0b46169c05f872d2782330447d94f512862a5404684bb001e125c50282870fe627b205fc4a50a3e55d41118169007e08ec2d180bf125325646d540bf807e08ec2d1800f01ee53d422d80bf092e108c3ae8992888312941628441026e04fc47884a507a20f6c494444188820b1425249159b5a1e8c2d584fc8f27003c5028a31050d11069b283d907a21bcc3c984a5007e08ec47d85a708811e4e25282c50f26129406689148f272514252808b0112026caba86f10d12164a30ec2cb0c3901ae01684030f2601aa4a2c915094b12941028c19019e033447295852782034c28f95c501f20344aba87b1801e30e21cdc39b12891296a1b807900e612940368a5902ce05cc28f8c192aea088ca9a94130b4e) (q (ReplayFast.packedGroup 6 0x33e0678e0d1cf619646e540cf87ba484a058c10300d6033404582230162033c068934f02121a742c482c10a7d033e05885210206003c0c2806d00e6059c06780f50f7224540cd927f0c521f020cdc185020601ac12e80cd001e0252067c18502ce040c03580cd0446003c77b8d9124fe09740674185820601ac066808b0446003c082810901a649fc11b80cfa4fe0252058c10300d603340458049044602c4068950d269e101c084869d0156059c429845108ee21c4118932e8163066c0c280f502e6059c036808b019a01ac081800f047e012402080b10446149424482e3058a1a7452c88510c86047c2ba8557019e0bc4a164237816202ac11188d1058603d447a823706062a84a9642c3816202ac468822311f62cd411b869d13060464550423f819a003c48e804900d606140b381030a4a1224171823e830b01240cd8041019a040c03582230212034c0c284348337003c066810300d60124111852502a60abc16181731dee041c6c8927f03361ec2161c10302090abe024941f29524f02130ceab09c235d212ec8c7046f18ac87e919504e2435a0f4ccb5265e09dc134842721e9066e32c95c516a2144483a91950b464644965840b172d061690985dd1b55040e03580cd0336040c0c295352a8102565988094830b003c0cd8497020603e40b38521030a21442204185801e066c081816704460124a5480f901fa05cc29086c300d6033442885870aea155ca9a83010f9a1b948bd91592346469c83c919b0b7e0cfc1664103819a0124111800f020601040f483df030907a6007849701a601ac0458223020602ac0588049087223ea0cdc25d01f207a40a883dd00d6033402482230a4a0b8c9798851046e066c174425d80d6088c0f48fcd02a20f740078049092e040c069861083d303340f4806d02ce03e40078497055e0974024806b04c20b0c4288839166238d2161c5750aae484c907915904da439a157c3df27f2537c428956316cd098623e823f801e0334024921316622af20f4c049011601ac1118e05001e125c08192d90a4a054c06681e907be10449fc94df0c720b0c14a82910d4e2d9c41b801d156a18eca3e904e83d3012403582231c0a4b64007849701a6040c0668439030b2cc403e40cfa59606143e6915a812b274452183bb15b9024e1b7881480d70124111817d02d2033c2908093020a256c59a804100d5024e06786dd06fa1b7c290816902ea05f4066808b0092088c00784970206034c02082c503d208040498b3111d618e404a41e98446098404f4093892e426c100847d0dba1b7c36c8365081e23aca128467012608fc1558cbd065a07a45138869137603ac0d4842081d741ec5e68f5a812b1b7c36c847b0556025407542618ea61c945b4895683d314ec2ba409381261f7c303839c819f0334067808b0ab6033c066817d0092088c91995330b9e172402680110b6219b413086ba819f022c60c82c5009201040b481e90822003c066817504460e546c882af24fe033c18743958e961d4c3928b3113310c3e8ca90b724fa493c27087cc819f0d94067830f12d5033e06785d30fa107a6045817d28be0b0459a800f092e4fe402482c515b203340ba82a907de03340078b30832744548d5914922fa46a483d84e10ad905fe2fd83b8819f4b2c2f683c11966202a066c0490446003c03c819303fe081410580d3019a14841ca8ad9171103360c980d301a2033c066820500f2012411181e902fe149402187b325864bcc14382652526177c82741e980f2022c20b8105009201041bc81750326034c10281ff0a4a0b14160869d0d72173c0f481270a2236aa0f4c98d183a57042bd855703d22cba20bc19301a6116a0c9c08b00f250dc05880ab0092088c0c9837f050e16d45bc84388327022c03c9437016202ac46893db0092088c0078525092e16a444a819302fe0a1c5bc81148327022c03c9437016202ac46880490a4a003c9ed84970b522254020809b044605d420b857510a6064c25f8689024d105e02485250116003c03c93db092e50dc05880ab11a216a444a851d058a08b4020841709821a8c395863b0039105e02485250116003c03c93db092e09fc20b8365286e02c405588d10b52225428e82c5045a010423e8461096e155c5978bcb170e18ec3b9858d0e56218c33d856a8b5301e402492e302b609fc9e0456b913e4e142f486d081174d9404544bba0c243fc26b90f4891301e403982230912034447886452a5a2a14550448980f254bc03688510912098c35385ad0bbe12ec28d448980f254bc024822325e608dc1818a6b0911150684891e709ae480225dc04904462144538445b801e125a11bcbc125e5022e1118b1d046e022c084895b097615ac22d408b963a4d5c2d48b1d04460a1c01f823d006e15045fe800f278216d4045808d092e1e4c9fc8a068b532c7411b856b86fe4d5a11bc23726ae2c7222dc72d007a116a2a0c03d131d12ae8b4916b22c212ac8b2423784462c7411b803f050e08f401b80490a4a054c22d4237963a4d542d19591044624a458e93550b4e57b4ac8803f06f2088c07b897b2a0a05a458e822308b608043a583db0ea61bc439282368a172dac5a08b4b171a293a284cd6f1701132e1928327002a2912252c71b0e2a1f7a22ad1dd23c613548eb442d80c600921e0cb1b2796291a1afcc370651) (ReplayFast.packedGroup 6 0x565c5ed42ab88e6180c23a4177892e148c290821f00820b6c26382ab02ee040a155c4c7031a075c00d8947098a107c37e89230fe2509a0bbc49705b605dc10285210a46131c9828041031a0f6c10f8aa5074e018416c82ab271652a40688a39097d05de2908523031a0f6c10f87b902ee25b42d384051b550b6e02084970a4606341ed821f05b610343dc8707029a10d40ec81d50c3e1a0c2b9849528fd10d61ed818d02ee0f3421a85730dfa1a0c30b8a2b0b62169c2298013047510d60c692cf1b550b6e02084970a4614840c683db043e081416d81d7259e251c3df841f006a36aa16dc49705b60f34102852307b615cc37e868301222dd422982ab0b4a3c149c542db840a148c0c683db043e01040ec81d50c3e072421a8683006a15cc39686f328fe0b6c15544978a4614840c6821f00820f245e193ab03b2040c05a84c711a2167424b861f0d0615cc3798f2301a2230436e872c892f010410f83c927562f0c05a88d10b3a1484291818d03b2040c26384c3092e15cc24a95c0892f06343bc856f0de64fdc24b44c38e8e1d3c238953111fa1c92166d07522aa46648bb85c509c20cfc0199343059a45142639190898301040d88ac3085d12fe02092990a420f6cae2817d15a632d499780a313920cc419f825b122e0e4c2b044b799d64f42141c77d07b62a6438a868f0d2a1b5c14144978aaa11ca244d48d1155116e4af827704ea3f42225c65f0d1510f602084e5135110ee21c8a7d0756298a21cc3af07762fd221ac94712d202f206fd42529de037a216c04102de058c5544099813224b41b0435d947e0d72213c057082f00d403d41018d6e24fa052c41102020aa416282bf23aa40bc8a6911b0bf602947d7802901c655fc3cd88850986474a052c4110202475415f911b0bf60b14817914d014a46dc8e987870986438443e88c710ee39f2080c4112b224714080902f007e4d7c8e984171f5e397c2198429239a472407e930924f611a43dc4417ab22471421b91d2820356448e291d3020210dc7d74101a3a656448e28411014a46dc72f8f0526720a042d185a5229a47548708787223610cc3068429239a47249f2894329be04045294411a29a46f405283e1236d02968e9817d1f5e10dc052440b8a62558a052d5752389020604092c50f2e21fc79e80a5076e34aa1ffc9e513610fee1e183bd14790fbe5069030878f1dec3d741df828e1584a5281de8783020c7f8947928cd0e76377943e865b1adc55692ab03c50c06196839d0b8e13ec180439d873a248456c439da7d60cb21cac72b038a4a944e2432d879e507456c431d826a44d2187c7452995024e0498a82860302d496442f1942a1234638401b802a006c6f2893485d30ba46f2832a85d32f240ee42c3809a172440d42a39a8a0a8a157cc4507563002151c60d03ad0a7642b840284cb2e2c26783c684c324ac437425d915a1c8a125d4db0c06051a11fc6dd29d108de1458bf484534c5ca8d94d684070fdc1014223808212820cac07700ae08f401b831d004a24ac0ca87b88443028c4bc4207847a00dc46941e986fe0d3a0cdc661021e25520c9c35d0cda16da0c2c747150103b696080ec8213003ca6a41078032004c03dc04100f503ee46880fa820b04ec09a8025120a2c5a07dc2a5054620442ce40f994fe125a07bc3392779037e6e88b5704c9034e00a801b00f5034602980de819b144435e40c18dfe0a7451b40b794822aea059c67d018102c63ed827904da3dd2057c43b230102a6467917e80f32a442458a8e80e718dc2c58637081901be21e907080db502c5b5406b8baa092a024c05f0a110106020804927da01040b9804900d601040368037047a0f74a9b953d24262c7405989e51c19012603c806d006e08f41438175008301b401b823d040201ac024806f2922026c0598cd300e62794708804101fa52a471182430d12189c2198192808301b401b823d00d608040379491016601cc4f28049008201f2039c06b00da080403794910166081c02480792b0a0dfc3a983db0e960f7456c95ed04861c9403e805f167e098453b406f80de01e4a9a806f00da05f403c800f0e960f743ac83df0dc230d2037c06b163a02bc059901700da081c10580fb00d501b603580a900de02a40b980a9009252a40548079267202a403c9535015201cc03c80b1016e088c08389c71dee01ac11080d300da24341e780d10092003c0668cb481a7034c06895c514ae14444c6875a819b19643e683ff265e245c19f868515a6231c32481e9164502de03580a901f2212a058c17d015302c405b80a900d602cc111959312b102de05480b1009201046d540b1820a02a605880b701ee164c084806b01664d5c0358189015e02a42168049001e0dfc06640b1816e01ac05880b326ad04260b480b700d603dc2c9818915aa25bc059827f26ad040e9828af481eb48341fd899e819f1d1c3a78724819b125c292815b120902de035800f11ce4cf2058c06b0b1e010c09a80b116e6053c56a40b180d604d409d80b112ba2dca058c06b01662dca055c9d5280502562eb8422811708c40f5406b8116012400780cd00d6040c05882010e96082c3ae8753040e0abc4ad806d00e605cc3c5809b01561a2416282c10d3a049c0678521012a49fc5ed844b016e196471787290452384204ac03707be39cc71182690129))))) (q (q (q (ReplayFast.packedGroup 6 0x3032089c03d058a0b04061800501d245bc056811322e2453c8a08333221a08b4204809b0252045408b8141023645a409c84d509a24d1c9f9916a82732fdc4fd8c1514ce0e1c3ba921b043220ca08bc2c50812031c8b8914f066621bc4508939093e459a08ac0c7007a0452089d171229e4504199822d277e045c12c899b0a4613e4155879522d502b6061822d05820b1401e80ad0272046406180c7007a4e3419581df0d9902b608c803d015903a606182c1058a00f40748119022602b643680ad0cea06041f1411381d20b14063803d02260464061803d02d64e34195863b015a1b320b5c0c3045a0b04162803d027305ac0da80ad0cea04e4a3186a482d7030c11682c1058a031c01e824b022b07cc0fe8aa881d30014061822d05820b1409b811501d2551cae093bf022e09644cd8523099a13e41558551137503a616280e902d604f431d416b818e00f4089d41d085903a61628005026e03a45fb83b1075e305c53381cf0e5503a61628005026e030c11682c10226445c8d6914b02d603a41c2833917fe1c348d24113858a001409b82c10552066488c8411070a0b7c395850f0672044a16fc63b17fe073c38791a683330b1400281370e163034074c2c50e56073c0744115a21645748af913f0e1615b42668259022a1cac9f9833903310966141839e844f18cc1ce41e5ab3e0502002c0c703be030c20482272862031c0da81c1015a23b400283f28333442c8ae913f22a2455c26a856c822b2fe40f28bfe818705d4063803d018604645c185a3022a236c43780c3007a046416282c109462e0c2d383290302054406381f315510456061803d02320b1416084a31706169c1948181028257049ad83a327da102404d82e71b4a22241138115061e269c27c8941230e02bc45d833d26de1c342af888f1751060601e80ad29e22b6c56640c387460b149f684090582030c45685210a46058c0b783a111822b640c08227080a23ac00e41818f6e031c2a986110c7607fc84d800511d9030e1d182c527da102416080c70136058c0b785530186045409b818103322b4439541998c7626bc56d93b9242623620c0d3ed073e248caa393bf0506269c3b584cd00d206620b5d19f09aa13448bf93f3234904de5fc832f067a029208acf97229e45b48b8827b0d922c844e1929d0eea4a2c6828ad727f22c32061c163018e05bc2a983a3058a4fb420482c1007a026c0948227146a05ac202845b018621bc08a82df25ba06040da802504b2033c90989b50ee221d448840c3a7da20449ad89b5023604dc061837108a905ae0b580d9091110161628409044e4fb4160803d080a28cc1708135019e18ea202c0c7007a1012204c40902ea031c01e815f26b610140d8440982ea101e063803d02be0a1c202cadb08590f8e366832a8747031c0af424b874a092c37b807486bf55741868a28844f0b64175813502e605d4113828685b3031ca1881df810e26420e6c7450e9a1d540ef40e9ab3e5542063c1cd018e13e402080c70672073c16c87530e960804287872501d10ce60e7803d2585031e04d92d90d12090c4a782d90ea61d2c1ef95a5039a1c9c02080c713e6278419c8f331caa0cdc74d4339877a3aac3848ea4818f1d2c3a9872707b60f7c7208e091c5e377c70884db0e1a0e142b68c5d1422317c0638bb6839b026c96c8689058a073216dc38517410b660b993ed006e08f40ba8286839b334c10081cd0de10b3604688928557302c1b68bf285070f6c0f981ff031a124a125c39f295e0c7c110c5b704ae2c2a0cac0431e8214142e4886d00b653a20bbd40d180d050e8a1907106724602085c08f0495040e0a18afe80b706341ed85210a4605dc09a813b10de2044495810b03a2040c30f84c70d0615cc3bc947f0506041402d8da506bd042e0208177026a06341ed886f027624ac6e788110a46507c0ba816302e6148410f8195132a4a841d483cd02164f3418f84c714a62534a9282648217042c3be81b1096e1402085cdcf09322b0c0859196832b05dc09a818d07b621bc09d892b1022148ca0f817502e6087c1e4937f044e36940d88221032a1d3c8218075074506561e4818d0ec22d540ca42218e860b041d2419587920f6c3b0814715e2551a0bbc1770082128441580f882ef148c290821f0082125c0bb82d905b60654982857307c623aca77419580821484291849702ee0e0c361840529de06543a386df0efa1b6c23c872d1b922b0ca5482cc832b148c16d821f092e05dc20282ab0ae61bf4020852105b21a0c20494ef031a0f6c20382211b4a0df40a88fcd09de06545d644078b4e19b421f86b308e2164a110c523092e05dc20294ef00820ca400a8407044232d2155c18d079a15bca3f81d527ee0aaa202c2db0a4614840c683db043e10142b987790de62942202c1770a42063410f83db130a16b4a128da50082148c24b82d90dfa1eb44bd42db8082087c2908523092e05dc16c818d07b6075c0ec92cf0036546c1e682db080a50944c28da51c7110160208947043e006c29094ef080a4ca423785ab0c0a18047e680df098110164a38bdb007e24aa16dd51b05b61014ab182aa880b3bc437d874f265211ca16dc3db2b26261216cc18d07b6131c98282d9003613149c186fd1246509c2d689850fe10b6626383db154a15cc29883a708ee0aac4c280050b56) (ReplayFast.packedGroup 6 0x4c11a85a5267e03aca51821307ae0a9412a83a113420e0c9d042719e2620743cd802d00d255fa120cf13102e21fc40e879b102621dc2e1804b044a38dc01683f105520afc88a88990f9217ec76e8ac71a5628941c186e7059e09043b3810d25b61eec331865d06564522137c70b268a05b42cf85eb0d0d084e006826726b610dc9b442038cd60dca013c4cd001a084c46c826f01d6138426b8273004e080a137c00d0532084e13d826f21b5080e614919c801b099c7b78fa504e223649ad8f9904063ea49f680eb001a133426b8fa1004f19ac2e7400d9f4e3e9413382031f5254cc01f8c2729460aa401393ed01d64d6c7cc85bf1e26204c40e881710ee1e6c43f82b308420afc7c2850d0f922b1c76e957f1a56003410981a70dce4dac062879c8567099c9ad8f991e2620743cd87a929460aa40f2420384ce3e949ad8f99056603ac2708203002a00fc6138fa71e260b2c40b859f0cba198432f887f1f263e8419583830f923e1434c842105b70af49a242cb9f4a0acc0758203007e309c1338f6f26b63e6427085bf07e217541128f131026206440b87dd094e1eec443887f1f0a17e47ce82cb26fa08d41c180f71f260f5c210834108090b2e15482ca8407099c9ad8f9904660aa47d382031e920b041628f8508361082101c2671ede3e947d3823305524d6c7cc84e107e2175478988131032205c443887f0406129c7c282cb857e10841a083f28407099c1198fa726b63e6478988131032221c40b887f04063e84154859f0cc24d147c9842126060afc1c187c91f090ace7b78fa504e20a660ba88d884070aa47d285bd1ede175432f82031f0a0afc210870b0d0e17ac0b6428d81864cfa139cfa916da437212ad0cf1f2609cc8a4420b91f20954105428b8082258a121c8770f7a0a32053c05f014d082e14c82970d490806148839f03fe12220c8c291089e0e940c8822b004a09445194049a2aa032c0244137a3220acc5a99198815b04dc05641f9a32a45548cc8bd720e9075656e836506ce222457440b796620754a5083cd016e2aec9ee879f267245fc4d184370bb507565678b0115762cc41d48af305162bfca0a880526624d4402089b8821318bc9bd40c78212128203ec0830bf252ea01bd575018e08041218037086e337201bc201006e05cc6b540378402019c03e8e0d006e0f740fc959b1c120cc41a481d5008227d40788bee83f3080403e8e0d018e07e4720407d82fa01f4100c04107be1d743a5865306bd07e6aa08bd683ab00dc1ee83df0401031e121820b018e38d46ff95a51aaa0f7c1ed95771e023a7c02f8f3703aa1c0421c83c083ab082c1ed82b91d3d031e144820b0ea61d2c0ea80c7058e22e4af287251c6a082c01b83db07be0b2c5958b3b07623a7a0eac289041600dc1ed83df1c6a3a7c6c982cb03aa026c34481f91cb108061a48331173d07e619a82da83ab017c10583db03f208041ef82c703aa2cac52783af1d3d0c5603880770049082e1218315006238d402f803707b6082c15f8f371bfe170c69e87cf10ee1e6443e95592a7234aa105c315013638d402f8037047a0f741ef83ff041639ec1438f172a8217ca105c75307b61d74105874b0eb2513c1e8933d0ca62a7a18ace3500be00dc1ed83df0d12355472c8d5f1bfe0b141658315165510fe27081fa886b13dc07c8467086a149436d8653044510d627b81df0a2203e42338515086a237423480410942253c42e4435894a556a219d57f014201fc168441faa660054af7441197060b1a061c0410185102615e85f901064d14a3c8614880b0af41f943fb805e00ac0198f4e87e71c2c2e08502873b0e742cf83b887c70c1c50543238646196c01043a1a35619848a4439d8b821a348808f12851f1c2c2e085fb1a5621f443b87dd0cc20a3a1c3cf671f5603dc800407396f601ca1adc01d07320d0435f4091812224ac229433d808203a219cca69271504962b8856f02490cce38d857a863b0c04ac8410b8416042a173c5c326010b7e0a6831c85b3035c5e8420f87ba083a15cc9ff16590aae3bd8b0684b350443bd87230d261122125c00f1b9d07ce1fd8ae70776292a0f2c02f0c2a0694005812e83bf118407c41b5aaea42b40da8f6b086e432209cc13914410706046803512c2234444841b5a19207948568429216605f40da800f12c601640b38b61212e070485d80391b3a247c07c84690f7224143c641c1a9da06d60da81c1045a43240ef84332a9242b20efc039036a0a1485d81df219201044b188d5212e01c4832907f1b3a059c0bc81e5215a10a48598b6108d2278c04f83490d222f7405241e5838206d4116954883bf010424f41b5a0fe432432c81b483834ce40e0907f21920a1414090970082077c02f8b130bd244f20efc0410a4614845618ad929be23ac15c41b5a16610a40da41c1a0fe4ce41429097001e258c02f884d123e3cb42f941b5807642b20ccc057050201ea0c0c041064505ae55194ff08f61d3425e4159876205620afca49140105665d082f713ed04e617b8bc4822f07fc0fb81d6822b1d3c7058456822705641ad40e982ea05cc16c81c1036a00149ab80c7050e19bc59c88ec815b45048b88333229d00160ba80ad007a079427f8004815b030c0638adb02be0a1a002c005058a03a48a7916f22e202b48a083330226073c395916b0f2a)) (q (ReplayFast.packedGroup 6 0x10ec37440a18082020456c8021093636ac9498286810301040538021001a01dc04080a109362f8405880c3003e053405981ff0d8e038c065822d0502049c2a180eb133a4ac2075c0370cd607342db88df0bc60334ae240e3849e150c11686a4819752a4aaa898d11d62a34569833f122d030e03b8071004a0a4c1408a32816700dc00694a901020284438804101622f8424d817906064cbc12d833115a502c6247848114250286020802100ee01c4053800d27f20a4c14a88d102f200dc06e86390082027c27e84a10f89020601b8021295201dc02080a7001a3024639808118d24fe431c83bf01ba0a4c1488909185e312c1b38313014205e408f40a1806e302466281790f7226240c49081011704ac548408198e630240208a1d004252a400684590906126c0409503049e18fc64783710a8102066398c09185e0d9c065854123ce424498b866b09ba46cc9018335203e476a013cbb31235008601380a1001a008407c86568043003c010800d0c9a4fe414886e30142195c23e808105560ae42e94021801e008436189b915fe123404582ab14e50286058800f0c9a008405980a08103020401040b3801e1b8c3bd8743001a0dd41838a2112fe26a463083e30bce24f4577854d035a12e40c786cf016a508a058c00d001e193401086c30462003c4dc877b160a1d0c57c8c6115e60ec45a281ea81431dec3a1800f0c9a0084361800d242602844dc8aff160a2be46308af3091a47ca050c77b0e86003c00686e3014208741838a211406285c4bf859113522bbc6308e3307c606b449e40a18ef61d0c007800d043a0c1c5108a0312fe26a463083e307622984209880904da3fca040c6c3046101fe5498c4d192625dc4ba85b90c4900860108b0300fe0c1c50f407f80422c0c0078309191d0086020802100eb542c006402780820082006c00d0302009c0ae800f106a04e4608800f00fe01d461181710a3e285c17b8bbc80eb0604013815d106a01d203fc02716b101d600780751822009c09c8b5906e24d346114075aad62852013cb09001b01041af400b88c20d12001c0f9018e11ea000c0010076000a003c037008205e427a40038006099c0008039000e0104a2a8cb48007010400184a0801355dc5d740038006099c004891f000200e40209455109a222490980070da9002613395350001001e00082670072010403d80530645000e0be800184ce000c02f8027000e00c4006807f000209b400480b30c823c4cadf8813158e3de43ee8f6d057e4cfca51823526fa3d5c1f783d7070603dc7b840098006000413680270b7e01fc00680070062017c13380b1016619047898ac92b7e204c40c8817158e167c7bc883d110e21fc7b6826f02da0fbc38793ed2a661b4c7ab80150fb23dec72584b2800301fc0068007004e000c040839b01623dfc018809b00be099c7898813103a1ef43d4879b00ea0fbc9f695331ece4ebc00a86150002002400582f3061604cc56483350b363eac1268347255901d6789881710fe2064443881d0f36204c3de803100be099c1f980911f364d1419b8f6706160bd42cd8fab267602842d3800900ea0d1c1264081800601fc7bf800d000e009c13380b31e26204c43b87dd1a7a3e3415f933f294608d411985a507ae004cadb838680ff003401380070062000c02f826704ea09e4071826b11b202041f794a300fe0afc88290cd095a3c4a03fc27904d6038c03f906100be02c40d2910516523c4a040c00304f209ac0138007001a038c13a88d900fe418402f808101624414048c3410e160e72040c031220a3c4c409881d0fba1e6cabf9581219a43ec15f937d07060e3c07b90de80ff00dc018805f04ce010c9f6933b267e44141f785a51e26207440c88170f36221c43f957f0002560486690fb057e02c420281ab066e1b4c86f8d4f023202440b0400d804e000c006827504f209ac46c807f02ea418203fc4010252138425d820307dd00360138003001a3dfc13488d902ea3d9c27084d707de080c7fb400d804e000c13b826d11b200340ba8f56801b138426b83ef04063dea003c0270006099c003800d010209b403f8f4709c200fca9983ee8103003401380070006099c7a9803f2a660fbc19e84e11ecd003600680278006099c013827904d64d6c87a40278006099c013826d26b63dda013c26726b63f72003c00304ce003401380b1000e01fc7a9828d1ecd01fe001826704da3d1c1468f56804f000c133802704da4f747a3402784ce4f747a94007801a000c02f8267000e3d4c01f80b32a660fbc10b870b02fe3e32003c00d0006017c13385bf04da0e347a3881710fe085c05980071ed90036001805f04ce404413c826b007e4f748789105046654cc10b83ef219a1c2c2fd80c307724182001c267001a4d6c9b48213000640a49ee8217007e4d5c8d48421222a54cc15485fb04e61c2c06183b901d5000e10991a904821084006821321b6012c71b826726b64da4013802d0b860af47898813103a206440b87bd0f521e6c443887f01020794075933b27da169c139870b080a4d140b683370b36167c2fa85f722921a1c03a876d068e093400180e50fa5000e3cd8001000610cc050819f03461f5c3ea807f03e21d04354814a8483026c10990db001a099c9ad9369004e46a478988130fba090412a91150bb609c212ac2670466) (q (ReplayFast.packedGroup 6 0x49e01b8586823f00dc2a94101806e14aa07fc0370a0d03de01b850081d700dc27a40e3806e1212070c03707e9037e01b82ee819700dc7fa40c3806e051a04fc037013d02ce186849118d902ae1028b62814f00dc03082a6803702ac05380411b4a006c1be86b70a42509449f8695279a19b405982570442081c318849f2532460c54b919508623e7a059cda500360df435b893f0d2a4f343368521284a083c3af40ab80360df41a7401b80364f3405595ef0163005480b401b803602ac1d685211b4a0df435b87690166029c05840ab815602ce1458da4815702ac00d805b027e36941be86b70ed2029c29080b1a2da3e5ca12843122c502ae9e6831f0b92359a00dc0ab00b60f641be801b020102ae0a893cd06fa02cc3a1874f016202aa059c1511b4a0df435b804107a60f4410f8963271656f43bc91fc80374f34336804100361b6c5d8815106fa010402d893707b213bc47e80a3018e1d5a00dc3d307a20cac79d8721003502c601b85a1083902ae01b93cd0d6e0104277839307a60f442be82fd0037087c00d40a780821ebca818ac281430e64592801c811701d40528341210a3d7421b908880eb0cd419b81b4804300dc09a813b0372098200bc24b24fd003600680210082029a006c05f0042038c5b7805f0042003c4e78219002e0d945a0800d16e254ac404889f01be2d2c3408598801b3ad40064021801a01d4317883501be008400b407f8ba6022a010c00d00ea4f7c071800d00fe0d9403a80210e863184360808b991603fc616407f801a01d401082b92822318203ac0e3002e01041b280df17c6028403f88090fd202ac5e9808b016201d406140b181c6005c0208be301562f4c04580a100fe20243f480df06ca280c03ac075068502ae006802101c601045f180a100fe20243f780df079e3c8c0588a1f143a280c50580ab2a42042424e823d299102c60108017001a3c8c1e780e300822f8c050807f100a1fec40487ef01be0d94061830d00ea323c6258d13299e08f464194df0a8615bc99181852a850286006802100820eac1de8bd31e46028203fc01700820d94787807f0432286a050c0b1061a282a03fca7b1e1e322203ac021001a0c44189807f07920802010c04100ea02cc010870101962f8a010c01700420dfc03a80b317a6028418680df01862f8c647836901d6312a050c07517c6037c5e9801701660084501837f143e0da40758a0a80ff03845054075801a01d4148867880eb005c010800d00ea0a2413f930c80eb03dc3bd801713e20d9406f80750c7a017c32a847d00fe02842e980ff9726301a07bd3df001903ae006829127f203ac24e8017001a2ec40be82ff1b5503ae065808b001a008414893f9002e03ac07b811f09361c0400682c900be03fc29385590af249e208fc00d27f24a6207fd1370c9649ca07bc27f0b65022e340808b061a287a075c017001a0a44010827f05c1032e010800d01d6032c1e586f30321032e02080eb01960034505830d1d6a312a075c0e301d6032c4f88c4f1926085453088090fde03dc0208bd281ef00341488021261a4fec11e824f03fe30cc6898311074e1d0c9ef40e1861a312a065c0cb01c2003402080df14063ad406140eb86ca005a070c0e3042a0d9c02083130766060c00682c900be03ac0708a1f0d56395c5309521187a07bc4068805047a1ce437588030ff6537c1c48a130512192c22e930d253103860c183b301d60c4c00682c900be038407b880d100a0d3440187fb03de0e24a67838b0512192c39b873927f20d2c11e930d061a31a494c845c81ef0ecc2f28a61191503ae18987ed0fd61ff4402838b0e5e0faa071c01706fe0082065c0210196324c1bf8016819708541d981830ee20dc41f58809100a1fbc3fd80cb1866037e0108379002d032e00683132a420e2411e828900824c345e940c3861a30ba059ca91061a26a2050cc2514ea30b44008c3280ff287c03f8c8a810300dc10f87b4802f005c010800d056e003400b950b2aea020423e8021001a0a1c127825100be02842f98023252611a447586c50a150286aba808108fa00840068017050e093c128862f106a08ac013801f029a288c4f880f927f20afc07f851f0f1a1a8437a40818caa005e040801702e6010424d92d901424a4c6d540a1850e0082045d1bb1811020600b8173006e005c0068041014e4fe4149802129be09444769431077e2394129829501ba18e4a0f84a11b9253bc23b80df10de14842d7878d1a9e297457e8a14802f010400b8bd31b920204010800d061a302464483bd1bc2323c2e9950306ce30ba040c041004200344fc8a1b077a378450f85d32a06028200bc04101162f84053800d061a005c1dd83ab13523c8c50540178082005c045830d14362f842918081143d022e00b8041014e0034604808b01630eec1d58a911e46312a045cc890082148c64780819b92378200bc0370102003402080a7273e1b1c3968021045a2b6447780170cee19b43388b9d17ba0c9410f959f01162f840588c71151211b45c68c2a8163213c66280a186ce280a045ca1d109e31ca00bc041014e0034040872d004208b447785b1273e1b1c4cd8017181231cc6258c2f06261cf41b39081079e022a00bc041014e0034040872d004208b4477822b273e1b1c5f080a127f218e414982bf0582009c4689491002e) (ReplayFast.packedGroup 6 0x7d40ab80e1213504361db8710812f13fc00540439e8219b495785c927da57940219525050653a41bd820b2a2502362148260808b16042bf84dd0066170c935403d9762002a018c435001500b60068d2c801755d4018824b007a0104005802d1a7e3b1426f80e91af500b60058041007a00c412584db04ae03a46a8400b807a023404b802d0496047c215883d021a12bc125800b008a003471e400b84ea3cbc78e811900163bf208fc08d012e00b412585c51026100a086c24b1dca0114777408d808200f4018824b0b0215fc69f8ed11d8a1c24ad98eb7011a043442a8567033a2f9a086c24b107a12bc76082751da200f476295b31d6e025c136800b1d61025e020803d04ea00c412585810afe025c69f8ed11d8a33b4384810d2b663adc046889312c23ac40ce856710aa1e0c13b89631b71043604b8ced007a3b1412584df107d025e01e824b012e136c12d8256812f025c020803d021a340c08f80e91b1d047e01e8f2f04ea00cc08c8efd011a224c77284291e55043604b824b028200cc0228d0f049600cc0228f39006a092c019804508523bbc02c816702fa05e408f8e81004a0cfc08681e08283010404b80e9001a35b204bc24b008200f40188d5b1aa2332c26d85631dae025c42a80330f06258c69082771b6101162e28044812f092c2e280311ab63544022c29d1dad00f613c8097028200f40224141812e09d40d681c103be0504667842b1afd05060bf824b09c205040cd842b1a1e22a467f419b84ea077c1258eef1152066a0e0c097035a05fc12581c1038a33dc6c1842b09c23b6c0e788a91df1073e2c1857f09c6144465041c582fe160c2bf8119115231ec2708ccf1b1610ac41341c1835a343c21b8f38835b09d401a80fd2afa05bc0be863d02ce05e40e281b90552074c0d6824d1d0238f41f08ea6835b39bc74883e11c3d066e1258d7f1dc23bbc270814102323b6a0bfc02d0066333a0b7c0fd0382119407c4097806234fc04b8d1b0062356c019824b09c204646a38141115235320a0c5810afe138c0d641199a16110a04bc0311ab609d41258581012e353426a84af0f12351c0b98ccb0856077c6a14097806213b40a08119012e351a08cc0311a7213b42c0857f0a62102c7448d270a8a34c41c28c54812f00c46ad857f0bf2110c40f887d18e200c46ad824b099a13546a6811b1cf234e41399344808b073c0f840318232092c4338031109205bc451870904d6230c04b804509e2507a04bc70904d6230c2bf84df0ad221644408bcf1116025c1a09591057e1cca04bc4df02fe2184384857f0ad221644408bcf1116025c304885b112e069c01785c1116e066c2cf888d116a0b6c15495af0e6505be08c824b10ce00c442484e302de09a456c88c284d300c442484e3013616042bf840109c209bc0d6c531194905be08c824b10ce00c442484e30b8216142c08045023605040218733057a1c2c71488610a623a24483888d0a220cdc147888b0c2e2e64a77862d019e2f64462804119720bec5164141823639e2018c0311186158c62888a2806300c44544119849605bc1308031115209ec125816f0232098401885c10806206442c8ed710261e0c0a0828d035a3b9421582771a060a2c6e6414180621704201881910b23b5c134857f02823bf2130d57504f105062718c7082331334125816f0b82026c2c2842504e209840a082891d82197c26c8d7b05223adc43d8e291c9a0af408c8e791d150a4607c84650a7205b2144c585035a3adc714805f1c2d05061388261049605bc2e08585006222a4270827b035a05046c18e2900be35b213dc00d1c5509de2c285830829050613080f9099a046c010804302810986130827684e3092c33f85830afe31ec2908c8a84c3133412584db09a2137c1308ec125b2362a130c26115b2160c2bf95cf1d61098656c8d7b04c209b62188eca82ff020c2c2858102fd05be0b795751da105feadd827082df092c2e2827b1dde0a247928511051a3c1c134826d099a136c6cc93891e5e19442d6853502de05fa146c51108c23082144c27b1dde092c2e284d504d2077c783427b88523ce20d6c5810afe14c4640410189f204040d68f3f0a2614cc0614279801a385a13bc00d1c6109d600688c484e7017c69642718b0215fc2b2426f90e6218446185c504db1384134426b8b0215fc46484db24b909a62228825248509860b98cec84b705cc681400b8a22002a12bc4db09c2363a12ac46502c109361268442849f4b4c126d2d105cd092e0068e42834710340d140fb818e194c250408f827604d4982947f17d6023c07d4105914207e200cc019020909060068cb4846305840d84213801a426a107c035037a03aa106c07700e20202103c46900b202020dac00d041905760a5815c82cb2ed40b2907709a206d2100cf9522b610c48a94165976a134c26f91a0806f00dc0b241cd806e07320e0c037038107c601b842c83df00dc18d4061806e01820f2c037058501ce01b8072812b00dc04a4105806e04120e4c03706a9071601b81c8837300dc55441ad806e2cda0d5c0370389069601b8890834700dc526419f806e27ba0c8c0371365060601b82fc82ff00dc4c24171806e0e5a0b6c03710dd058601b87b882bb00dc41d414d806e21720a5c0370cdd051e01b8560827300dc2e54133806e165a095c0370b25)))) (q (q (ReplayFast.packedGroup 6 0x12e025847d00c21dec4b986531d6a0ea41e780a31a6615c4365829f00bd018602084a10095017e2a6831d02ea0d940bb899f00da32f44c382b5024a13840a1404b80260a14aba808c807b04ec0404013802600f499f401380c2012c1e6803d00e61d143a387790e3e017c9ee8233046a004c00a85a50b4e0a9419585db056a261c5eb8209168e087c3af873103ad01ce030805f00960f3401e804100e64ce4ac88233046a004c00a85a50b4e0a9419582b5130e268c04b854d0ade15c42648cbd18022854638833f153603946b24097807a08cc00a804b079a08d42d3832b0026169415285a300225644039809700c2017c0208df11a664eb4329836301964fe494c849d114d02de16b819f0e45025e04b874f00c2012c01e80411a6615340e5856f0ae206fc0ae8001016e11f46e492e70f4102de000875500be4ce4ac88233046a00542d384c903aa03d204bc04b007a194c04b80e701fa0b8400080b681fb1d3415d810b05c9039e01e8918812f00f402583cd0ca61c8c06181cb037e025c2ef814b04c5025e0008233046a004c2d282a505c202da030c03d00c201043d783c70a91018602583cd007a018404b80e701fa2ae400d89a12b224ce455b8313228610dc7c940fd846a168c11980110002006c13140e780960f349818101008200f402583a9079a0c449818dd301ce018410c810d100a1fec07e9591114904361f3941506de2b02073c9d9139a275c4039414812f012c1e683a9007a010453c810d01ce27744e989cd07d2025c402831126061fec6e9931f13ad039e086804b079a0ea401e80e716be2dfc5ca82190ee20fb404b880506224c0c3fd8dd3263e2e3a086c03d099a0404ac88233046a490400a85a717f504062128cbc812f00f4030857100960f3453c809707024eb40a883630ebe268475a821081fb0f345ae83a906224c0c98f8dd316f9039e01e8a790e91025e4a895911721018601e8b408097087c067804b00e62dec96e8637007a4f6403082a50b4a08d2039c03d26ad012e01e9357007a01044d8804b117201cc1b28acb168101ce01e80411362012c45c875f12e6000422f8aec8097087c039403d879e25cc020803d0096025c175813b026a20441e780cf072a053c3c74097807a0c040b990a6807b0f3c4b98301008200f4250808d801a429a025c041079e01164b984a0807b05f41e780cf0e56087c9d58041126600f431b8bc329f60b1ca0980390b4a2424053403d9266087c10740318d5a26b4a16402d8202432a015c4690255002e016800b088e00ac018803d1d1639a41f08e168063012c21b802d0016111c0468eeb11623a8404b8d9500623cac79c870f0089012e046802d00963bac45880e71a11012e046804b01fa33cc45f8cd50b5e025c67f8e7702fe333c26b8cf70232343a07ec04b005a03f408680570502105a086c08d005a36f444e8dd7059a04346e0411f820202ea025c00b005a03f4333804a821b017c320824c81fb023401688c51c36039c66f404b811a00b402f804b111637bc7018cd9059a19041268df280970234016804b1dde343c43380e7820203f2025c05f0b7e090c3208cc28057002c2e4802d088e00fc7f4866704760aa40158d0919be339c0868cd91a1e080c0ba803d0f4a21f42dd85fb0c8233fc6678ced0c26135c0888033078604ba015c0e7005a002c333803f18fa172422385810b0600ac2668141023e080c2e7823f0cba053408884b5108a1e443f1804b1b52368c6d983352aa5012e016800b0cce00fca9982670096175401e8e172bae37aa0a6c02d27de3b020a0c02b01ce002c26b843704063c82015c02b01cf025c073800b0b9200b404b93ef1af500ae00585c90056047c01e802d0016199c01f8c7d1b72385c6f58203153a3b043e188430961047e01693ef1d9500ae015808d086e3bac4588f390232077c781410d805a002c01f8c7d0cce335466f8cd90486343a07ec0fd006a23445f6820701f10406043808902c1039e21b8d94805b16042bf8c81005a09d40058435005a039c13a800b021a13ac2998333023615fc2c1810118f5043608f85850afe319c2c18c7b01ce2a8c23d81ff05aa043208fc57f0b0a319c0168275001614c429b846308c2051c086c57f1916160c63d8e63185a0034005867b0e7e079c1b68d188203144c06140fb80822cf2016c0e70afe2a3c04b802d001a38c40d38d6c81cf025c2c0857f01ce22bc64040e784ea002c006808d086a386a046c00d011a38da04bc11f01ce03ec13a8101012e501c086811b8082031a086c1ff0b0a15fc633800b0cd613a423d40978afe039c07d81012842312404b8c710252002c33d873b03da079c39a8c8d021a002c08f866b012e15fc2c28c6702364e24073818f02810406005811f0cd6025c9c4811b0b0a15fc63380e70a6a04042bd8141829a04ec4954101823e039c29a857f0b0a319c00582750e360404235816c823f025c07380fb025209d400585850afe17346338c71023e050438a854b03fe10d4551847a828304a407d80e70afe025c638811f0b0a319c2e68275001615ec21a816a823f1a0c2bf8c49001619ec39d81ed03ce1cd4ad683f9191a04360868a8e81f716142bf8c6704ea119400580fb09e614f40b640fb84ea118423185cd01ce0b6408f851b0e8a010407d411f801a1734130840103fa) (ReplayFast.packedGroup 6 0x25629185212705023e5ea95a2811b097c0004085906a06bc12c407980f2021400d407980362a3c00693e10e9201e400789a8803702345488a8f15262384471800d008226a40478267012a006c6d29503055208f452d8623018a0b4c1d4843b028a270204aca75011e099c547808d152201044d4849104362a4c47088e30a422a2c0a486b10942544475f80b32b1a2a1c1d4843b081e53bc52d83050289023e521808f06de298a047c08d152210f4547408d811a2a1c31695231525023600789a9151e121c3bb821b152600342ca8c6d0e06217c432843b266220bc95f8383292600a4046950b14b50236a37947305622baa042c37114c501ce26390eb262d01860768bc680ab003415c84aa80932ac402a804880b329cc4e8401580c6016400a405f93522c7c50d405d94121234587404b8a3611a4055404980a60642010c035023d006647b80d0802b056c07c4013808219b402e83cb06560054024804b07221c74030801302c2172411c844904420a1c1ac80210c62003424e90a680271c5c38e866d0722012c02e83cb00c20cac08e81f70032017c15f80128033012c00c805d079619b4195811d00c23d04396807300420d6400a87210c3601245b085c9057e0264733824080e71d545348bac80c30de420f405f86b20b7202ec05d000a4f541e885c90092012c33683910e3a1c5c07c80c7094200843ff81c90c160d64232823080bb172411d80111e0a0124025871d0e2e0034336801b0d46147c04a842e809719b4aaa8329079602c2024c66d00920cac00a89e8809319b402580150796171c002804912ce514a025c3cb0cda0ca400d866d0b8e012627d86a2808b069c83a4019800a00641e580bc803319b40028aae802723fc1b0400580320014a51801280874e649cb88bd0419002e00587aa80431c7438b80c28033004c00295ed0032087c0028013008257942e4831d157e01b40eb823b079a1c7438b836506f20dfc13f81ff0316080c00894470042147c12c809515861b52010d5e50cf652940f280a3006230ac63a8a150d56086468c4019800a004c2b887210e3600642a6821f2bca524431b8b7b27b2062c106892f0b9e0d9413f80ff1d3a028c45c85d116d5006600995ed000b003418083cf00260104380819d043e00840028019010a18d40ee82c70c6e4f64ab1871b294a0794053862f0c72042494c808c80330f3c10f8005275600841808013008202d446885c90032010c10f801303b215bc2b894a52651006600983cf043e00140108019008a07642b8804c808b004c1e785c90082087c00293ab016a2344180804383fe06f40c288350472083425090a68033010c9918013079e0b042e4947f000a0c0434d85b70cd600640de8031055e12aa00cc0b5000a0f3c00985c9008616dc10f93ab0cd619b416f802511a20c0400c809e8087004c1e782c10b92010410f8005275602d446883010b621bbc113860b030a23dc0de81a50272006602e8053213500160108013008204f4a528005027604d409e83cf00260b1c9f68043260a006447688d1054e03640d58185004d006600c82c68043004c36e80130d1e1de434a84490446004c347877900821a5422483cf2656016c34b8dc922aa459c0109193008a0abc6028c0717ea0874297852118050116197833b228a065483a4021954e0eac1578c470a9e3122009c00d0026011402583cf12e60c040208701033a1cac187893f00920b1c6c0802109420232010d299114200845654049880e24cc565957d02090116022804100be01240e8806112e62b0a030c05f009236dc030805f0092074402580730159018602f804903a20114020806128d625cc2d288a100e64c1415084a1026d01cea3585a70b4a023c79d406180be01242b78f3f0b4e51aa024c06100be15c4020804505562b0c0258ad9094237240249199067e41d2030c05f00c20ea4020804505562b0c2a688a102ed01861558041009601145618acb11420c3c49f84a103f1017e030804500960104380819d00e61cac699805f063a0f3441a84cb1586025c5048b0f075212346364097a2a2457c83684a9227d01ce030804b00261cac9d683cd00da4d542d394350656055419c4061808a0104030872b00e60c74561849f02e232d2039c72b012e07bc0db807301c5025e39581c3036e0f34009804b275a0114a3585a30b4e0a1c79d943501ed01ce06b88ec80c334cc41a404580c2087c0228013079e08ac3328027031251da030c0450096004c699806105c24b74128820501aa0a0451140618026012c02280610e56087c03982a3030e01b2039c1b7026a04ec408816c80c3087c022818d28fe0f3414d806103b23f5c476406d843e075c6f881ff041a4e7a030c6f31105017e3bc825c808b0114a47804500da11dc030805f0ae20104380819d25322b64039808d801a462c8b39177232e409415e83c080e700fc6f284951022033c96e406d8ade36049fc866880c31574009804b0456087c02f85710ade24cc9d58167041a01c4228802501ba3c8c0258013019e0c3c1168227296e24fc292898d0d720b7c2db82530199011602f80410089017e020805f0212060438c871f0ade03e49fc94df15ee110428c80b680bf1c7c0e883cd079e0ea42a6804b0082195ca629299001a05dc8cc9075067e4552025c0610ef6012c4b990150ca5)) (q (ReplayFast.packedGroup 6 0x453c292802109c60f5200dc0031fda55d400681730a22147c00d4021a822456446b81b280330a0423f4003808601240018ae5000e01540078018800f000c021807702a2177410386548007010c024865508fa01c403b890502c2001c010800280931954024804300ab01c403b8017120a11a40b04049aaea003436a4043802e18b4007821f0072515407580970b4a504a00cc019270e0172010c00f002e18b45718835109a19541d18b09119a05bc18a92912aea008482782ed0a49008600684f71596015200bc0170149001e0b98b7b0752045c2a68b09001a50343a84003aaea2c2400783a30042001c00182c50085000e01a945500f602cc0298002800f003c01a809b00ce02dca2a816700f6109c059817900a6012423e80f9018e001c206818f012e02140008b0302062eac1e289b707c2018205bc65501f211940b3820c816700d4a2a8240816355d48b6890322c502b600288ae80ab00345d189f9180e015484d40ab81de2d9421b92fc814b03e400c409581a60252051c13f031a0eb204fc23d29be2efa048c3e91012227c2cc405180820142018c4e10121006e018801a8133069c4e5406d800a01b203acb8500ea02941a09084810b51f406f405b808202e202cc0052715015603380f080370164007805b00aa0bc400d405580b607a402a405b801e28540068c7518e21bb41b88c0080ab01540068059001e026400580c7106a006e63b86c3010a19cc1e1805b00350166638800d18e6122c02c405595f631d402a809f18e2003c50a876f04361654435880f198d027e02a8099801e0bc202acc7318e2010450a805509c9025e0ff9468811f17245c140598446002a02acafb06ea31d2028c0052861013e002821f03b100f600289328047302c1de8c5918150046aba81b0800b00f40278023026a04ec10f8041047203a42d2800502c60162002c04f000a04ec01182390b4e169402080e926b600f409a813d002201440db818b031e025c16382a71236537c08a805480a30104074821f03b604f409a802326b64fb409d82390b4e05d4027803d094600449dc82bf1466023c1d48001000a087c0208173026606c449582eb00a22ccc4ed408f8082484c049891f012a0bac1324011809e05d4002813b004608e42d385a50b464fb402080e926b600f409a813d043e3abc46d809f010206dc0c5809700ae018c16382a7002203040498673132d01660e881ab058e2044053403d82ea00f402783c9031a04d409d821f1022318445987070dee25ea01ec04f0792010401e813d00b60014350804f031a008c09a821f00820a5c47680e1029600044a5805905d64d6c0d84059a2be0b8c909404fa67e008e0ba8022807b03a4163402382e6008c143942502a600f2011c02302e604f456c909a804705cc09e813b043e0a1c56c8163007a008c6d5804f02660f8400e404f826a04ec49580f8807b04d409d8063252624ac01e402d801e02f4006803f001e195404780e9000a08ecaf682330b4e50446f2943301762ddc043805903a6071c7788191005a013a02cd445075a0cac88685d900b1013e027945906ae0d4c143408f801e1f9a008c011120101260208048810b00344a6407d801a4832039c00d13d501ae1de815880b32e8c11b8b40809f3cec174404d801a1dec02c4045834e023a01dc3d3000a0f42019c4a1001500be0068f94805300348b64019801a002a009c0290b7601f2005c00b2aea42e2005c17d007645540b9907522ee465401c8013228a002c8cc843f0332435a005d15502e641d400985c9007208e454b800a802705cc83a80192332004ca9a4019a2ee05cc83a919522aa13845eb80130082059c291896303c6024a005d0d7232a0d9411e8287228a002c8cc843f007645da005c365047a0a1c0058019228a0d24198882d09ee45dc214918306ba2fa2005c5c900320a0486b828522aa099c266882d22ee135c8c8866b203e55ec8b39177006646542df91450692043c19885d506ee1fd43fc87f70f7a1f743d3887900d6091c18b812d0be2013c064862303060e140d0800b0faa0b4200cd1450502435c8ca828522aa04a400c802f105a52aa017c28522aa465414090d7228a00642e4919306920cc401780450bfe2f92022d0d722aa45141a4810f066242f434f8a550cba19ac5f98319232220b43f0824922ee1e9c2ac8a0e805f435c8aa914506920cc4017882d22ee01142739191177214a43f04045809a1f2ca5281cd032500be2ff869717d1006609491990f8e07ea009d195050a45540948281007200648c98041002607e48cc8925115a1f1c19f80990a464e1c60a89fb1826305c05983a91061004e8c991550b9219b40178cb10d460014042801322ce0cec0d48a6f1815006614281290156011433685c905023694194801f0242010415681610e2a00640a340458d860a048ca828522aa46642de833f0146464408884d90896225c3d3803b22ee00cc098402fa32604a4336901700e60cec8b38447057e40940229197222200bc1b5838306560c9c08e81e280e7405c3369193025201cca9284cd015a111c15f9025008a465c888850d09f645da056d193015a0cb4114890a815b459c3c0919680e70014009869722ce01cc0d4919109a6299a055c1f90b922e6a051c4e300e5026638491968033237c00c4045808a409204bc1231ad1) (q (ReplayFast.packedGroup 6 0x6c58480030002000c1b2865508fa0022001c01300160034aba8017000a004484d802f08b2000c31e8f991f4e3e747a4882b000e003c1274011801655d4006909b000a002c00893070032005c00a847d27be20ac026806906ea011200cc00b2aea00348c340158026001400a80db002d00560058010802755d40058213002e118432a40098072001400683e515fe01240348008801f0aa4029837500e100260068017000a322c57f8049001217bc3b880c5013e09f2004c00d19161ad40244003800a002401a810700b6002400080028013003c004817b02d200fc02a400f8002002600280092aea06c49838212801318bc7288051000a1cb410b93fa800b002419e800500260c540048089010e00dc00740138012001401a801f050a000c02d4005aaea00241558655001a004c002801921361edc0ef80010aed001600680130002003400983650012006458482ab000a02a403788bb0f6e06a438789e700ba1bb45554013801200b4162803d001200b4162803f05820aaca08805b01120e9431d87b68013003400995750012542c32a847d000a005c3f2909b0152537c1df88eb0a2e09fc8c3801d0be6005415e8c6d01f5004e15b8009aaea010c0068009002e1954230909a8013003401083650086195423e800501520aac00488bb160e1df41f28c8d19161c3c384806b06f230b2004c2ab001a001402180a90fca2694010863d11d202bc01184cd09c613e403786e500121edc00983f1086e3c4c7ce881304fe020c2fc95bf1ede091415489a31f260e3c14f40139f3245e48ba83f70cbe0444009827f21a90026204800922e9008e01082ab000215ea010c043050e003432a847d000a00846e892930e0a5094415883525e655d45ad80af0152461c3648c9319161c2c636402180860034a08800521360804023802113d25184036930f1432279c3648fa908624622010cbb1123d00560008058800b00541bf8379000a195423e8365001a01e41f282150236301c6458c2d106a0ff42094015801e0074008800d2aea18f484d8655109a45f48d485af002e39dc03185e108464a6c016847d002a11648c68943106a40a412789bf0bb600a4636852d01f61b14065401d80220034aba865508fa426c42691870b5e005c03185e108464a6c11580151056250c41a8751010227c463640078362001c3534013844a004a00ac2050095002615e8030800b003400d8001801200040df800d2aea00aa000cb0902d200540008017001206942348654800305f401180090a9a005c00a8005292255d46a78b7b089a10d423e802107020d94039801d06a2000403e4021800a087c9ec94fb06ca0de419280208047195410f800516f618dc2d881a3002a55d4004854d06ca10d4010c073003b022c03a8029086e009200ac0170c5a00240028015003a524404b85a52b29007600a926f0011005600482ab02fa001447480a106b63032004c00500f600240ee804f05560624010802700ee02d417c86cf002a015c98395750572007200ac07b0012013c00288bd0042009c10f837d03ba0aac03b80b5002e062436780330c5a0be49cb802308f655d400a85250076029c02085a7082101060ee808f108100ee2d890bd1081008e03d8009009e001445e8021004e07741558077016a005c0c486cf0066062c2308022806718b40c48d351732113498386212551009e58480210701008e0be806480430024027818f031200140ee82ab01364e5c45e807b06ca0de41bf820d00ee0c9405a95750caa2c1c08d802708fa1d8c01080330ba6008c2a3808a8067244c0208a3b2515008e2e994510046022c1de83ab10c619ecab98c528043242c59788bb00c2017a004c07b06ca00ec1e7800906f20dfc32a847d075201fa004c0050076006408b8009057e4fea004c3a906ca019c00483510caa11f400081ea8013005c033837d000a05f401d80191be2045c10f81d7079e01ec3168033001211ec95490bd26b60082019c37d000a00646f893070065019e002821f003202b408b83a907020ed43be86dd0a42049c03392e708fa0212033c21f000a045c0568127001a059403380f2807701ec01d4085aaea06d203dc005043e063403d81d880ef01dc1d480a3009d01de03b800507a6087c0c6807b8032075a03bc17d0052003401284372aea458201cc215043a00e2038c07916de0274022406b86da0242033cab32a16023201cc21900710066006801b2aea00640dd802b8caa0d9436a802b002d010602089fc80c30104035405f8082057a02ec04100bd015602081b880a7010420c40498082286a022c041143d00e602089aa801700e402084a10072003400580411b9100e601c804382fa003a01cc28b0002003401c82390b4e54d403d805302f20104562816702fa0a2c02280430226222453681a3061e07cc0584045a6b60104562893a808700e411c85a726b654d40b980412426148c04a8cbd012500ce1c0884d06c500960068f96804318f405f86bf0156254c327822f12ca0fec022400782a2001c02c401b80823724019401980820b1405e400f803201dc001800f00360034aba807926da05cc0b38179064206e404c401b801e19540638835002e504400c807700e2000c2bc819705b2009412a8970803301dc0388ae5003220d400d8655002e118423e8b090006003403c89f10f1a) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34506 : (runProg 6 (evenMask 217) (s34506,get4 s34506 0) p34506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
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
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h76 h82 h88 h90 h96 h100 h102 h108 h112 h116 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z6882 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4825 u90 90),Z7667,(R u79 Z749 79)⟩,⟨Z1712,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z6340 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3814,Z7095,(R u1 Z200 1)⟩,⟨(R u82 Z999 82),Z5135,(R Z7837 u116 116),(R u82 Z999 82)⟩,⟨(R u36 Z2036 36),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2978,(R Z6487 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z397,(R Z4240 u112 112),Z7387,Z397⟩,⟨(R u32 Z1196 32),(R (R Z5282 u38 38) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨Z3177,(R Z6618 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4636 u112 112),(R Z7530 u88 88),Z618⟩,⟨(R (R Z1442 u90 90) u96 96),Z5400,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z6777 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R Z6949 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z4875 u38 38) u102 102),(R Z7695 u118 118),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R (R Z5583 u90 90) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6372 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3861,Z7128,(R Z270 u38 38)⟩,⟨(R Z1071 u81 81),Z5177,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5839 u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z3014 u90 90),(R Z6523 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4336 u38 38) u102 102),Z7434,(R u65 Z449 65)⟩,⟨Z1277,Z5310,Z1277,Z1277⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6039,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3222,(R Z6663 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z683,Z4728,(R Z7556 u88 88),Z683⟩,⟨Z1495,(R Z5419 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R Z6800 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R Z6989 u116 116),(R u65 Z68 65)⟩,⟨Z924,Z5061,Z7733,Z924⟩,⟨Z1886,(R Z5648 u112 112),Z1886,Z1886⟩,⟨Z2872,(R Z6398 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z299 u102 102),Z3988,Z7162,(R Z299 u102 102)⟩,⟨(R u82 Z1108 82),(R Z5204 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2125,Z5891,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6547,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4412 u90 90),(R Z7490 u88 88),(R Z510 u90 90)⟩,⟨Z1307,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1307,Z1307⟩,⟨Z2341,Z6064,Z2341,Z2341⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6708 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z708,Z4781,(R Z7594 u116 116),Z708⟩,⟨(R u32 Z1515 32),(R (R Z5478 u38 38) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2546 49),Z6263,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,(R Z6827 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7065 u116 116),(R u65 Z129 65)⟩,⟨(R Z966 u81 81),(R Z5102 u90 90),(R Z7767 u116 116),(R Z966 u81 81)⟩,⟨Z2004,Z5707,Z2004,Z2004⟩,⟨(R u49 Z2921 49),Z6448,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R (R Z4153 u38 38) u102 102),Z7331,Z353⟩,⟨(R Z1177 u88 88),(R Z5230 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,(R Z5976 u88 88),Z2156,Z2156⟩,⟨(R Z3119 u116 116),Z6579,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4596 u38 38) u102 102),(R Z7512 u88 88),(R u76 Z594 76)⟩,⟨Z1392,Z5360,Z1392,Z1392⟩,⟨Z2367,Z6100,Z2367,Z2367⟩,⟨(R u127 Z3263 127),Z6738,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4799 u90 90),(R Z7641 u118 118),(R u15 Z726 15)⟩,⟨(R u32 Z1617 32),Z5506,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2636 113),(R Z6296 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,Z6847,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z6895,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),Z4836,Z7672,(R u79 Z753 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5556 u38 38) u90 90) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),(R Z6350 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R Z7104 u116 116),(R u65 Z225 65)⟩,⟨Z1023,(R (R Z5158 u38 38) u102 102),(R (R Z7852 u116 116) u118 118),Z1023⟩,⟨Z2040,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2040,Z2040⟩,⟨Z2987,Z6494,Z2987,Z2987⟩⟩,⟨⟨(R Z404 u88 88),(R Z4260 u90 90),(R Z7397 u118 118),(R Z404 u88 88)⟩,⟨(R u32 Z1200 32),(R Z5288 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2187,(R Z6019 u116 116),Z2187,Z2187⟩,⟨Z3194,(R Z6624 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4661,(R Z7538 u88 88),(R u79 Z645 79)⟩,⟨(R Z1468 u31 31),Z5405,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6144,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6783,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z6956 u88 88) u116 116),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4891,Z7701,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1821 36),(R (R Z5617 u38 38) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2834 127),(R Z6378 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3868,(R Z7134 u116 116),Z275⟩,⟨Z1076,(R Z5188 u112 112),Z1076,Z1076⟩,⟨Z2089,Z5846,Z2089,Z2089⟩,⟨(R u63 Z3024 63),(R Z6528 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,Z4352,Z7444,Z459⟩,⟨(R (R Z1285 u81 81) u90 90),Z5314,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2300,Z6044,Z2300,Z2300⟩,⟨(R Z3227 u118 118),Z6672,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z690,(R (R Z4759 u38 38) u102 102),(R (R (R Z7564 u88 88) u116 116) u118 118),Z690⟩,⟨Z1500,(R Z5430 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z6243,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z6805 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z6998 u116 116),Z88⟩,⟨Z940,Z5071,(R Z7738 u116 116),Z940⟩,⟨(R Z1896 u38 38),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2878,Z6408,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z317 15),Z4004,(R Z7171 u116 116),(R u15 Z317 15)⟩,⟨Z1129,(R Z5208 u90 90),Z1129,Z1129⟩,⟨Z2134,Z5954,Z2134,Z2134⟩,⟨Z3086,(R Z6558 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4440,(R (R Z7498 u88 88) u116 116),(R u15 Z531 15)⟩,⟨Z1343,(R Z5339 u90 90),Z1343,Z1343⟩,⟨Z2345,Z6075,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z6717 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R Z4785 u90 90),Z7604,Z712⟩,⟨Z1534,Z5485,Z1534,Z1534⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6272,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3517,Z6831,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,Z7072,(R u36 Z160 36)⟩,⟨Z975,(R Z5109 u90 90),Z7781,Z975⟩,⟨Z2010,(R (R Z5793 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u113 Z2943 113),Z6455,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z372,Z4168,(R Z7340 u116 116),Z372⟩,⟨Z1183,(R (R Z5238 u38 38) u102 102),Z1183,Z1183⟩,⟨(R u108 Z2166 108),Z5988,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3136 63),(R Z6590 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4604 u38 38) u102 102),(R Z7516 u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1398,(R (R Z5385 u38 38) u102 102),Z1398,Z1398⟩,⟨(R Z2374 u38 38),Z6112,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3267 63),(R Z6746 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4806,Z7646,(R u15 Z731 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5514 u90 90),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u36 Z2664 36),Z6310,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3566,(R Z6853 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z6929 u116 116),(R u65 Z19 65)⟩,⟨Z758,Z4848,(R (R Z7685 u116 116) u118 118),Z758⟩,⟨(R u36 Z1770 36),(R Z5565 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2774 u38 38),(R Z6358 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,Z7111,(R u65 Z233 65)⟩,⟨Z1051,(R (R Z5162 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2050,(R (R Z5815 u38 38) u102 102),Z2050,Z2050⟩,⟨Z2994,Z6503,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z415 1),Z4301,(R Z7404 u88 88),(R u1 Z415 1)⟩,⟨Z1235,(R Z5294 u112 112),Z1235,Z1235⟩,⟨(R u108 Z2217 108),(R Z6024 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3200,Z6639,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R Z7546 u88 88),(R u79 Z656 79)⟩,⟨Z1479,Z5411,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z6156,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z6792,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z6971,(R u1 Z42 1)⟩,⟨(R u82 Z909 82),(R Z4899 u112 112),(R Z7715 u116 116),(R u82 Z909 82)⟩,⟨(R u36 Z1828 36),(R (R Z5623 u38 38) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2846 127),(R Z6387 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z285,Z3880,(R Z7142 u116 116),Z285⟩,⟨Z1084,Z5192,Z1084,Z1084⟩,⟨Z2105,Z5851,Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4368,Z7452,(R Z483 u12 12)⟩,⟨Z1291,Z5320,Z1291,Z1291⟩,⟨Z2326,Z6051,Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R Z6696 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,Z4768,Z7568,Z695⟩,⟨(R u32 Z1504 32),Z5449,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2534 113),Z6250,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,Z6818,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7007 u118 118),(R u1 Z104 1)⟩,⟨Z949,Z5085,(R Z7752 u118 118),Z949⟩,⟨(R Z1919 u102 102),(R Z5683 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2906 u116 116) u118 118),Z6416,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4028,(R Z7308 u88 88),(R u79 Z334 79)⟩,⟨(R Z1153 u31 31),Z5215,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2142,Z5960,Z2142,Z2142⟩,⟨(R Z3095 u44 44),(R Z6563 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4468,(R Z7502 u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,Z5346,Z1369,Z1369⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z6722,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,Z4791,(R (R Z7630 u116 116) u118 118),Z716⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5495 u112 112),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2596 49),(R Z6282 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,(R Z6836 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3769,(R Z7085 u88 88),(R u76 Z175 76)⟩,⟨Z979,(R Z5114 u90 90),(R Z7795 u116 116),Z979⟩,⟨Z2019,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6464,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z378,Z4188,(R Z7350 u116 116),Z378⟩,⟨(R u32 Z1187 32),Z5245,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2171,Z5994,Z2171,Z2171⟩,⟨(R u127 Z3153 127),(R Z6596 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4611 u38 38) u102 102),(R Z7521 u88 88),(R u76 Z605 76)⟩,⟨(R u32 Z1407 32),(R (R Z5389 u38 38) u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2393,Z6120,Z2393,Z2393⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6766,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4811,Z7651,(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6316,Z2669,Z2669⟩,⟨Z3578,(R Z6866 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z6944 u118 118),(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z4871 u38 38) u102 102),Z7690,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1809,(R (R Z5573 u90 90) u112 112),Z1809,Z1809⟩,⟨(R Z2778 u38 38),(R Z6364 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3854,Z7118,Z244⟩,⟨Z1058,Z5171,Z1058,Z1058⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5820,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z3005,Z6512,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),Z4312,(R Z7410 u88 88),(R u65 Z440 65)⟩,⟨Z1259,(R Z5303 u112 112),Z1259,Z1259⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨Z3213,(R Z6647 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R Z4712 u112 112),(R Z7551 u88 88),(R u79 Z660 79)⟩,⟨Z1490,Z5415,Z1490,Z1490⟩,⟨(R u49 Z2510 49),(R Z6163 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z6796 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3690,(R Z6979 u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5057,(R Z7727 u116 116),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1837 36),Z5636,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2852 127),(R (R Z6392 u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3884,(R Z7156 u118 118),(R Z295 u102 102)⟩,⟨Z1091,Z5196,Z1091,Z1091⟩,⟨Z2116,Z5867,Z2116,Z2116⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R Z4392 u90 90),(R (R Z7486 u116 116) u118 118),Z492⟩,⟨Z1298,Z5325,Z1298,Z1298⟩,⟨Z2330,Z6059,Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R (R Z4775 u38 38) u102 102),Z7578,Z704⟩,⟨(R u32 Z1511 32),(R (R Z5473 u38 38) u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2541,Z6255,Z2541,Z2541⟩,⟨Z3464,Z6822,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R (R Z7034 u116 116) u118 118),(R u65 Z118 65)⟩,⟨Z960,Z5090,Z7758,Z960⟩,⟨Z1977,(R Z5702 u112 112),Z1977,Z1977⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6438 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4044,(R Z7314 u88 88),(R u79 Z343 79)⟩,⟨Z1168,(R Z5222 u90 90),Z1168,Z1168⟩,⟨Z2146,Z5971,Z2146,Z2146⟩,⟨(R u108 Z3107 108),Z6568,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R Z7508 u88 88),(R u79 Z555 79)⟩,⟨Z1382,Z5351,Z1382,Z1382⟩,⟨Z2358,(R Z6094 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6733,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,(R Z4795 u112 112),Z7634,Z720⟩,⟨(R (R Z1552 u90 90) u96 96),Z5502,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6288 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3546,Z6842,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3797,(R Z7091 u88 88),(R u76 Z184 76)⟩,⟨Z989,(R Z5123 u112 112),Z7829,Z989⟩,⟨Z2028,(R (R Z5802 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2961,Z6480,Z2961,Z2961⟩⟩,⟨⟨Z386,Z4224,(R Z7367 u116 116),Z386⟩,⟨(R u32 Z1191 32),(R (R Z5277 u38 38) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2175 108),Z6000,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4616 u38 38) u102 102),(R Z7525 u88 88),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1428 76),Z5395,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6130,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),Z6771,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R Z7657 u116 116),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5526 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6326,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3586,Z6873,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z6883 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z4829 u38 38) u102 102),Z7669,(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6343 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,Z7096,(R u1 Z201 1)⟩,⟨Z1004,Z5136,Z7839,Z1004⟩,⟨(R u36 Z2037 36),(R (R Z5808 u38 38) u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2981,(R Z6488 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R Z400 u88 88),Z4248,(R Z7392 u116 116),(R Z400 u88 88)⟩,⟨(R u32 Z1197 32),(R (R Z5283 u38 38) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2180,Z6015,Z2180,Z2180⟩,⟨Z3183,(R Z6619 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z621 15),Z4640,(R Z7532 u88 88),(R u15 Z621 15)⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6139,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z6778,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z6950 u88 88),(R u65 Z32 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4880,Z7696,(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),(R Z5585 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6374 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3863,Z7130,(R Z271 u38 38)⟩,⟨(R Z1072 u81 81),(R Z5179 u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2083,Z5840,Z2083,Z2083⟩,⟨(R Z3015 u90 90),(R Z6524 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4340,Z7437,(R u65 Z450 65)⟩,⟨Z1280,Z5311,Z1280,Z1280⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6040,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3224 u118 118),(R Z6664 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z685,Z4732,(R (R Z7561 u88 88) u116 116),Z685⟩,⟨Z1496,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2525 113),Z6235,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R Z6802 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3704,(R Z6990 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z935,(R (R Z5064 u38 38) u102 102),Z7734,Z935⟩,⟨(R Z1892 u38 38),Z5650,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2874,(R Z6399 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z300,Z3992,(R Z7167 u116 116),Z300⟩,⟨Z1110,Z5205,Z1110,Z1110⟩,⟨Z2130,Z5915,Z2130,Z2130⟩,⟨Z3071,Z6548,Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4419 u90 90),(R Z7491 u88 88),Z512⟩,⟨(R Z1310 u18 18),(R Z5333 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2342,Z6067,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6710 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,Z4782,(R Z7595 u118 118),Z709⟩,⟨(R u32 Z1516 32),(R (R Z5479 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2547 49),Z6264,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z6828,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7066 u118 118),(R u65 Z130 65)⟩,⟨(R Z967 u81 81),(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z7768 u118 118),(R Z967 u81 81)⟩,⟨Z2006,(R (R Z5789 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u49 Z2927 49),Z6450,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z365,(R (R Z4155 u38 38) u102 102),Z7332,Z365⟩,⟨(R Z1179 u88 88),(R (R Z5231 u90 90) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2163 108),Z5980,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4597 u38 38) u102 102),(R Z7513 u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1393,Z5361,Z1393,Z1393⟩,⟨(R Z2369 u38 38),Z6106,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3264,Z6739,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),Z4800,Z7642,(R u15 Z727 15)⟩,⟨(R u32 Z1623 32),Z5507,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2645 u116 116),Z6304,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3561,Z6848,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,Z6900,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z4840 u38 38) u102 102),(R Z7675 u116 116),(R u79 Z754 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2750 u118 118),(R Z6352 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z7107,(R u65 Z226 65)⟩,⟨Z1025,(R (R Z5159 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u36 Z2047 36),(R (R (R Z5812 u38 38) u102 102) u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2989,Z6495,Z2989,Z2989⟩⟩,⟨⟨(R Z405 u88 88),Z4264,(R Z7399 u88 88),(R Z405 u88 88)⟩,⟨Z1201,Z5289,Z1201,Z1201⟩,⟨(R Z2210 u44 44),(R Z6020 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3195,Z6628,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z4664,(R Z7539 u88 88),(R u79 Z646 79)⟩,⟨(R Z1470 u31 31),Z5406,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z6784,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R (R Z6957 u88 88) u118 118),(R u1 Z37 1)⟩,⟨(R u82 Z902 82),Z4895,(R Z7702 u116 116),(R u82 Z902 82)⟩,⟨(R u36 Z1822 36),(R (R Z5618 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2837 127),(R Z6379 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z276,Z3874,(R Z7135 u118 118),Z276⟩,⟨Z1078,(R Z5189 u112 112),Z1078,Z1078⟩,⟨Z2095,(R Z5847 u112 112),Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z6530,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,(R Z4356 u112 112),Z7449,Z478⟩,⟨(R (R Z1286 u81 81) u90 90),Z5315,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2303,(R Z6046 u88 88),Z2303,Z2303⟩,⟨(R Z3228 u118 118),(R Z6691 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z691,(R Z4764 u112 112),(R (R Z7565 u88 88) u116 116),Z691⟩,⟨(R u32 Z1501 32),(R Z5439 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2530 113),Z6244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3430,(R Z6815 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z6999 u118 118),(R u1 Z91 1)⟩,⟨Z941,Z5072,(R Z7739 u118 118),Z941⟩,⟨Z1911,(R (R Z5677 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2880,Z6410,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4016 u38 38) u102 102),Z7296,(R u15 Z320 15)⟩,⟨Z1130,Z5209,Z1130,Z1130⟩,⟨Z2135,Z5955,Z2135,Z2135⟩,⟨(R Z3092 u44 44),(R Z6559 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4456 u112 112),(R (R Z7499 u88 88) u118 118),(R Z536 u12 12)⟩,⟨(R Z1363 u31 31),(R (R Z5343 u38 38) u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2347,Z6076,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6719,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,Z4786,(R Z7615 u116 116),Z713⟩,⟨Z1535,Z5486,Z1535,Z1535⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6278,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3519,Z6832,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,(R Z7079 u116 116),(R Z162 u12 12)⟩,⟨Z976,(R Z5110 u90 90),(R Z7791 u116 116),Z976⟩,⟨Z2013,(R (R Z5795 u38 38) u102 102),Z2013,Z2013⟩,⟨(R u113 Z2946 113),Z6456,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z375,(R Z4176 u112 112),(R Z7341 u118 118),Z375⟩,⟨(R u32 Z1184 32),Z5240,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2168,Z5990,Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z6591 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4605 u38 38) u102 102) u112 112),(R Z7518 u88 88),(R u76 Z602 76)⟩,⟨(R u32 Z1399 32),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2380,(R Z6114 u88 88),Z2380,Z2380⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6747,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4807,Z7648,(R u15 Z732 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5515 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2665,Z6311,Z2665,Z2665⟩,⟨Z3572,(R Z6854 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z6932 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R Z4868 u38 38) u102 102),(R Z7686 u116 116),(R u15 Z760 15)⟩,⟨Z1783,(R (R Z5568 u90 90) u112 112),Z1783,Z1783⟩,⟨Z2775,(R Z6360 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3842,Z7112,(R u65 Z237 65)⟩,⟨Z1052,(R (R Z5163 u38 38) u102 102),Z1052,Z1052⟩,⟨(R Z2054 u38 38),(R (R Z5816 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2997,Z6504,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z426 1),Z4303,(R Z7407 u88 88),(R u1 Z426 1)⟩,⟨Z1236,Z5295,Z1236,Z1236⟩,⟨(R u108 Z2218 108),Z6026,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3201,Z6640,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R Z7548 u88 88),(R u79 Z657 79)⟩,⟨Z1480,(R Z5412 u112 112),Z1480,Z1480⟩,⟨Z2478,(R Z6158 u116 116),Z2478,Z2478⟩,⟨Z3352,(R Z6793 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z6972,(R u1 Z44 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z4900 u112 112),(R Z7716 u118 118),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u36 Z1830 36),(R (R Z5624 u38 38) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2847 127),(R Z6388 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z287,Z3881,Z7144,Z287⟩,⟨Z1085,Z5193,Z1085,Z1085⟩,⟨Z2108,(R Z5858 u112 112),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z484,(R Z4372 u90 90),(R Z7458 u116 116),Z484⟩,⟨Z1292,Z5321,Z1292,Z1292⟩,⟨Z2327,Z6052,Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z6698,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,Z4769,Z7571,Z697⟩,⟨Z1506,(R Z5450 u112 112),Z1506,Z1506⟩,⟨(R u113 Z2535 113),Z6251,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z6819,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7019 u116 116),(R u65 Z115 65)⟩,⟨Z950,Z5086,Z7753,Z950⟩,⟨(R Z1920 u102 102),Z5697,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6423,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4032,(R Z7309 u88 88),(R u79 Z335 79)⟩,⟨(R Z1154 u31 31),(R Z5218 u112 112),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2143,Z5966,Z2143,Z2143⟩,⟨(R Z3096 u44 44),(R Z6564 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4480 u38 38) u102 102),(R Z7503 u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1370,(R Z5348 u112 112),Z1370,Z1370⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z6728 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,Z4792,(R Z7631 u116 116),Z717⟩,⟨(R (R Z1548 u90 90) u96 96),Z5496,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6284 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z6837 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3773,(R Z7086 u88 88),(R u76 Z178 76)⟩,⟨Z980,Z5115,Z7802,Z980⟩,⟨Z2024,(R (R Z5799 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u113 Z2955 113),Z6466,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z379,(R Z4200 u90 90),Z7356,Z379⟩,⟨Z1188,(R (R Z5249 u38 38) u102 102),Z1188,Z1188⟩,⟨Z2172,Z5995,Z2172,Z2172⟩,⟨(R u127 Z3154 127),Z6600,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4612 u38 38) u102 102),(R Z7522 u88 88),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1409,Z5391,Z1409,Z1409⟩,⟨(R (R Z2395 u102 102) u112 112),Z6124,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),Z6767,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4812,Z7653,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6319,Z2700,Z2700⟩,⟨Z3579,(R Z6867 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z6946 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4872 u38 38) u102 102) u112 112),Z7691,(R u15 Z767 15)⟩,⟨Z1810,(R Z5574 u90 90),Z1810,Z1810⟩,⟨(R Z2779 u38 38),(R Z6367 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3858,(R Z7125 u116 116),Z247⟩,⟨Z1063,Z5172,Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5824 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3008,Z6518,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z441 65),(R Z4316 u90 90),Z7422,(R u65 Z441 65)⟩,⟨Z1260,(R Z5307 u112 112),Z1260,Z1260⟩,⟨Z2241,Z6031,Z2241,Z2241⟩,⟨Z3215,(R Z6648 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z669,(R Z4716 u112 112),(R Z7553 u88 88),Z669⟩,⟨Z1492,Z5416,Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R Z6164 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,(R Z6797 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R Z6980 u118 118),(R u65 Z65 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5058,(R (R Z7730 u116 116) u118 118),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R u36 Z1839 36) u44 44),Z5640,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2855,(R (R Z6394 u88 88) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z296 u102 102),Z3885,Z7157,(R Z296 u102 102)⟩,⟨Z1092,(R (R Z5199 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2119,(R Z5869 u112 112),Z2119,Z2119⟩,⟨(R u127 Z3057 127),Z6543,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4400 u90 90),(R Z7487 u116 116),(R u76 Z496 76)⟩,⟨Z1300,Z5326,Z1300,Z1300⟩,⟨Z2331,Z6060,Z2331,Z2331⟩,⟨(R u63 Z3239 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,Z4776,(R Z7586 u118 118),Z705⟩,⟨(R u32 Z1512 32),(R (R Z5474 u38 38) u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,Z6823,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7054 u88 88),(R u65 Z126 65)⟩,⟨Z961,(R (R Z5093 u38 38) u102 102),(R Z7763 u116 116),Z961⟩,⟨Z1978,(R Z5703 u112 112),Z1978,Z1978⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6440 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4124,(R (R Z7317 u88 88) u116 116),(R u79 Z344 79)⟩,⟨Z1171,(R Z5223 u90 90),Z1171,Z1171⟩,⟨Z2153,Z5972,Z2153,Z2153⟩,⟨(R u108 Z3109 108),Z6571,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4589 u38 38) u102 102),(R (R Z7509 u88 88) u116 116),(R u79 Z556 79)⟩,⟨Z1388,(R (R Z5354 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2360,(R Z6095 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z6734 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,Z4796,Z7636,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5503 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6290,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3547,Z6844,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3799,(R (R Z7092 u88 88) u116 116),(R Z190 u100 100)⟩,⟨Z990,Z5126,(R (R Z7830 u116 116) u118 118),Z990⟩,⟨Z2029,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2029,Z2029⟩,⟨Z2965,(R Z6482 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z390,Z4228,(R Z7374 u116 116),Z390⟩,⟨Z1192,(R (R Z5278 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u108 Z2176 108),Z6003,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4617 u38 38) u102 102),(R Z7527 u88 88),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1429,Z5396,Z1429,Z1429⟩,⟨(R (R Z2400 u102 102) u112 112),Z6131,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),Z6773,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4819 u90 90),(R Z7658 u118 118),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6328,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z6878 u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R Z6887 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4834 u112 112),(R Z7670 u116 116),(R u79 Z751 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5554 u38 38) u90 90) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R Z6344 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,Z7097,(R u1 Z213 1)⟩,⟨(R u82 Z1010 82),Z5137,(R Z7841 u116 116),(R u82 Z1010 82)⟩,⟨Z2038,(R (R Z5809 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2984,Z6490,Z2984,Z2984⟩⟩,⟨⟨(R Z402 u88 88),Z4252,(R (R Z7395 u116 116) u118 118),(R Z402 u88 88)⟩,⟨Z1198,(R (R Z5284 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2181,Z6016,Z2181,Z2181⟩,⟨Z3184,(R Z6620 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),Z4644,(R Z7535 u88 88),(R u15 Z622 15)⟩,⟨Z1452,Z5402,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6140,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R Z6779 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3661,(R Z6952 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4885 u112 112),Z7698,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5589 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R Z6375 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3864,Z7131,(R Z272 u38 38)⟩,⟨(R Z1074 u81 81),Z5182,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2084,(R Z5843 u112 112),Z2084,Z2084⟩,⟨(R Z3016 u90 90),(R Z6526 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4344,(R Z7441 u116 116),(R u65 Z452 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5312,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6042,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3225 u118 118),(R Z6667 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z688,Z4753,(R (R Z7562 u88 88) u118 118),Z688⟩,⟨Z1497,(R (R Z5427 u90 90) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R Z6238 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R Z6803 u88 88) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z6992,(R u65 Z70 65)⟩,⟨Z937,Z5066,Z7735,Z937⟩,⟨(R Z1893 u38 38),(R (R Z5673 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2875,(R Z6400 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z308 15),(R Z3996 u90 90),Z7169,(R u15 Z308 15)⟩,⟨(R u82 Z1119 82),Z5206,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2131,Z5939,Z2131,Z2131⟩,⟨Z3073,Z6555,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),(R Z4420 u90 90),(R Z7494 u88 88),(R u15 Z524 15)⟩,⟨(R Z1313 u18 18),(R (R Z5336 u90 90) u112 112),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2343,Z6068,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6712 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4783,Z7596,Z710⟩,⟨Z1517,(R (R Z5480 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u49 Z2549 49),Z6267,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z6829,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7067,Z139⟩,⟨(R Z969 u81 81),(R Z5107 u90 90),(R Z7773 u116 116),(R Z969 u81 81)⟩,⟨Z2007,(R (R Z5791 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2932 49),Z6452,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,(R (R Z4156 u38 38) u102 102),Z7336,Z366⟩,⟨(R Z1180 u88 88),(R Z5232 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2164 108),Z5986,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3127 63),Z6587,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4600 u38 38) u102 102),(R Z7514 u88 88),(R u76 Z599 76)⟩,⟨Z1394,(R (R Z5382 u38 38) u102 102),Z1394,Z1394⟩,⟨(R Z2370 u38 38),Z6108,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3265 63),Z6742,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4804 u38 38) u102 102),Z7643,(R u15 Z728 15)⟩,⟨(R u32 Z1624 32),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u36 Z2653 36),Z6306,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3563,Z6849,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z6918 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z755 79),(R Z4845 u112 112),Z7677,(R u79 Z755 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2762,(R Z6354 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7108,(R u65 Z227 65)⟩,⟨Z1046,(R (R Z5160 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u36 Z2048 36),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2990,Z6496,Z2990,Z2990⟩⟩,⟨⟨Z406,Z4284,(R Z7400 u88 88),Z406⟩,⟨(R u32 Z1202 32),Z5290,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2212 u44 44),(R Z6022 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,Z6631,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4680 u112 112),(R (R Z7543 u88 88) u116 116),(R u79 Z647 79)⟩,⟨(R Z1471 u31 31),Z5407,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2475 u44 44),Z6148,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3326,(R Z6790 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R Z6958 u88 88),(R u1 Z39 1)⟩,⟨(R u82 Z903 82),Z4897,(R Z7703 u118 118),(R u82 Z903 82)⟩,⟨(R u36 Z1824 36),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2840 127),(R Z6380 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z281,Z3875,Z7136,Z281⟩,⟨Z1079,Z5190,Z1079,Z1079⟩,⟨Z2096,(R Z5848 u112 112),Z2096,Z2096⟩,⟨(R u63 Z3031 63),Z6532,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4360,(R Z7450 u116 116),(R Z480 u12 12)⟩,⟨(R Z1287 u81 81),(R (R Z5318 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2312,(R Z6047 u88 88),Z2312,Z2312⟩,⟨(R Z3229 u118 118),(R Z6692 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z692,Z4765,(R (R Z7566 u88 88) u118 118),Z692⟩,⟨(R u32 Z1502 32),Z5440,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2531 113),Z6246,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z6816 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,Z7000,(R u1 Z92 1)⟩,⟨Z943,(R Z5074 u90 90),Z7740,Z943⟩,⟨Z1912,(R (R Z5678 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2883,Z6411,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),Z4020,(R Z7304 u116 116),(R u79 Z328 79)⟩,⟨Z1132,Z5210,Z1132,Z1132⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨Z3093,(R Z6560 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4460,(R Z7500 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1364 u31 31),Z5344,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2348,Z6079,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6720,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z4787,Z7617,Z714⟩,⟨Z1536,Z5491,Z1536,Z1536⟩,⟨Z2594,Z6279,Z2594,Z2594⟩,⟨Z3521,Z6833,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3765,(R Z7083 u88 88),(R u76 Z172 76)⟩,⟨Z977,(R (R Z5111 u90 90) u112 112),Z7793,Z977⟩,⟨Z2015,(R (R Z5796 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6460,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z376,Z4180,Z7343,Z376⟩,⟨Z1185,(R Z5243 u112 112),Z1185,Z1185⟩,⟨Z2169,Z5991,Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R Z6592 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R Z4608 u38 38) u102 102) u112 112),(R (R Z7519 u88 88) u116 116),(R u76 Z603 76)⟩,⟨(R u32 Z1401 32),(R (R Z5387 u38 38) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2381,(R Z6115 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3269 63),Z6764,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4809 u112 112),(R Z7649 u116 116),(R u15 Z734 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5516 u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u36 Z2666 36),Z6312,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3574,Z6855,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z6934,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z4869 u38 38) u102 102),(R Z7687 u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1791,(R Z5569 u90 90),Z1791,Z1791⟩,⟨(R Z2776 u38 38),(R Z6362 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R Z7115 u116 116),(R u65 Z238 65)⟩,⟨Z1053,(R (R Z5164 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2066,Z5818,Z2066,Z2066⟩,⟨Z3002,Z6507,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),Z4304,(R (R Z7408 u88 88) u116 116),(R u65 Z434 65)⟩,⟨Z1248,Z5296,Z1248,Z1248⟩,⟨(R u108 Z2223 108),Z6027,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3209,(R Z6643 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R Z4696 u112 112),(R (R Z7549 u88 88) u116 116),(R u79 Z658 79)⟩,⟨Z1481,(R Z5413 u112 112),Z1481,Z1481⟩,⟨(R Z2479 u44 44),(R Z6159 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3372,(R Z6794 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,Z6973,(R u65 Z62 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z4901,(R Z7720 u116 116),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z1831 36),(R Z5628 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2849 127),(R (R Z6390 u88 88) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z290,Z3882,(R Z7149 u116 116),Z290⟩,⟨Z1086,(R Z5194 u90 90),Z1086,Z1086⟩,⟨Z2109,(R Z5863 u112 112),Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4376 u90 90),(R Z7472 u118 118),(R u76 Z486 76)⟩,⟨Z1294,(R Z5323 u112 112),Z1294,Z1294⟩,⟨Z2328,Z6054,Z2328,Z2328⟩,⟨(R u63 Z3235 63),Z6700,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R Z4770 u90 90),(R Z7575 u116 116),Z702⟩,⟨Z1507,Z5451,Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z6252,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z6820,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,Z7021,(R u65 Z116 65)⟩,⟨Z951,Z5087,Z7755,Z951⟩,⟨(R Z1922 u102 102),(R Z5698 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6434,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4036 u112 112),(R Z7310 u88 88),(R u79 Z340 79)⟩,⟨(R Z1155 u31 31),Z5219,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2144,Z5967,Z2144,Z2144⟩,⟨(R Z3097 u44 44),Z6566,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4500 u112 112),(R Z7505 u88 88),(R u79 Z550 79)⟩,⟨Z1371,Z5349,Z1371,Z1371⟩,⟨Z2354,(R Z6090 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R Z6729 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,Z4793,(R Z7632 u118 118),Z718⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5499 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6286 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,Z6839,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z179,Z3774,(R Z7088 u88 88),Z179⟩,⟨Z987,(R (R Z5118 u38 38) u102 102),(R Z7816 u116 116),Z987⟩,⟨Z2025,(R (R Z5800 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u113 Z2956 113),Z6472,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,Z4204,(R Z7359 u116 116),Z380⟩,⟨Z1189,(R Z5254 u112 112),Z1189,Z1189⟩,⟨(R u108 Z2173 108),Z5996,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3162 127),Z6603,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4613 u38 38) u102 102),(R Z7523 u88 88),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 Z1412 32),(R Z5393 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6126,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6768,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4813 u90 90),Z7654,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6320,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3581,Z6870,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z6947 u88 88),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4873 u38 38) u102 102),Z7693,(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1812 u100 100),(R (R Z5577 u90 90) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6368 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z261,Z3859,(R Z7126 u118 118),Z261⟩,⟨Z1064,Z5173,Z1064,Z1064⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5828 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3012,Z6520,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),Z4320,Z7423,(R u65 Z446 65)⟩,⟨Z1273,(R Z5308 u112 112),Z1273,Z1273⟩,⟨(R u108 Z2271 108),Z6032,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3216,Z6659,Z3216,Z3216⟩⟩,⟨⟨Z671,(R Z4720 u112 112),(R (R Z7554 u88 88) u116 116),Z671⟩,⟨Z1493,Z5417,Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6166,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z6798 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,Z6982,(R u65 Z66 65)⟩,⟨Z917,(R Z5059 u90 90),(R Z7731 u116 116),Z917⟩,⟨(R (R u36 Z1843 36) u44 44),Z5641,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2859,(R (R Z6395 u88 88) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R Z297 u102 102),Z3886,Z7159,(R Z297 u102 102)⟩,⟨Z1096,Z5200,Z1096,Z1096⟩,⟨Z2121,(R Z5871 u112 112),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6544,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4404 u90 90),(R Z7488 u118 118),(R u76 Z498 76)⟩,⟨Z1301,(R Z5327 u90 90),Z1301,Z1301⟩,⟨Z2339,Z6062,Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z6706 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4777,Z7587,Z706⟩,⟨(R u32 Z1513 32),(R (R Z5475 u38 38) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2543 49),Z6259,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z6825,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7058,(R u65 Z127 65)⟩,⟨(R Z964 u81 81),Z5099,Z7765,(R Z964 u81 81)⟩,⟨Z2001,(R Z5704 u112 112),Z2001,Z2001⟩,⟨Z2912,(R Z6444 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4132,(R Z7319 u88 88),(R u79 Z346 79)⟩,⟨Z1174,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1174,Z1174⟩,⟨Z2154,(R Z5974 u88 88),Z2154,Z2154⟩,⟨(R u108 Z3113 108),Z6572,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4592 u38 38) u102 102),(R (R Z7510 u88 88) u118 118),(R u79 Z557 79)⟩,⟨Z1389,Z5356,Z1389,Z1389⟩,⟨Z2361,(R Z6096 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3261 127),Z6735,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,Z4797,Z7637,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5504 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6292,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z6845 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3810,(R (R Z7093 u88 88) u118 118),Z194⟩,⟨Z995,(R (R Z5129 u38 38) u102 102),(R Z7831 u116 116),Z995⟩,⟨Z2030,(R (R Z5804 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2972,(R Z6483 u116 116),Z2972,Z2972⟩⟩,⟨⟨Z392,Z4232,(R Z7380 u116 116),Z392⟩,⟨(R u32 Z1193 32),(R (R Z5280 u38 38) u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2177 108),Z6004,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3166 127),Z6615,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4620 u38 38) u102 102),(R (R Z7528 u88 88) u116 116),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1430 76),Z5398,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6132,Z2401,Z2401⟩,⟨(R u127 Z3295 127),Z6775,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4822 u90 90) u112 112),Z7659,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5529 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6336,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3591,Z6880,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z6891,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),Z4835,(R Z7671 u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6348,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7100,(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5157 u38 38) u102 102),(R Z7850 u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2039,(R (R Z5810 u38 38) u102 102),Z2039,Z2039⟩,⟨Z2986,Z6492,Z2986,Z2986⟩⟩,⟨⟨(R Z403 u88 88),Z4256,(R Z7396 u116 116),(R Z403 u88 88)⟩,⟨(R u32 Z1199 32),Z5285,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2182,(R Z6018 u116 116),Z2182,Z2182⟩,⟨Z3189,(R Z6623 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R (R Z7536 u88 88) u116 116),(R u15 Z634 15)⟩,⟨Z1464,(R Z5404 u112 112),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6143,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6782,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z6955 u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4886,Z7699,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1819 36),Z5592,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2826 63),(R Z6376 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3866,Z7133,(R Z273 u38 38)⟩,⟨(R Z1075 u81 81),(R Z5183 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2086,Z5844,Z2086,Z2086⟩,⟨(R Z3017 u90 90),(R Z6527 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z455,Z4348,Z7443,Z455⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5313 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨Z3226,(R Z6668 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z689,(R Z4754 u90 90),(R Z7563 u88 88),Z689⟩,⟨Z1499,(R Z5428 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6242,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R (R Z6804 u88 88) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3716,Z6995,(R u82 (R u65 Z71 65) 82)⟩,⟨Z939,Z5070,Z7737,Z939⟩,⟨(R Z1894 u38 38),(R (R Z5675 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2877,Z6404,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R (R Z7170 u116 116) u118 118),(R u15 Z309 15)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5207,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2133,(R Z5943 u116 116),Z2133,Z2133⟩,⟨Z3082,Z6556,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4436 u38 38) u102 102),(R Z7497 u88 88),(R u15 Z525 15)⟩,⟨Z1341,(R Z5337 u90 90),Z1341,Z1341⟩,⟨Z2344,Z6071,Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6715,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,Z4784,Z7598,Z711⟩,⟨Z1519,(R Z5484 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2575 113),Z6268,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,Z6830,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7068 u88 88),Z141⟩,⟨Z970,(R Z5108 u90 90),(R Z7779 u116 116),Z970⟩,⟨Z2009,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2009,Z2009⟩,⟨(R u113 Z2940 113),Z6454,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z369,Z4160,Z7339,Z369⟩,⟨Z1181,(R Z5234 u90 90),Z1181,Z1181⟩,⟨(R u108 Z2165 108),Z5987,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3128 63),Z6588,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4601 u38 38) u102 102),(R Z7515 u88 88),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u32 Z1395 32),(R (R Z5383 u38 38) u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2371,Z6110,Z2371,Z2371⟩,⟨(R u63 Z3266 63),(R Z6745 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4805,Z7645,(R u15 Z730 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5513 u90 90),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u36 Z2659 36),Z6308,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3564,Z6852,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z6921,(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4846,(R Z7682 u116 116),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5562 u90 90) u112 112),Z1765,Z1765⟩,⟨Z2768,(R Z6356 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7109,(R u65 Z232 65)⟩,⟨Z1048,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1048,Z1048⟩,⟨(R u36 Z2049 36),(R (R Z5814 u38 38) u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2992,Z6500,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4292,(R Z7401 u88 88),(R u1 Z414 1)⟩,⟨Z1205,Z5292,Z1205,Z1205⟩,⟨(R Z2214 u44 44),(R Z6023 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,Z6632,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4684,(R Z7545 u88 88),(R u79 Z648 79)⟩,⟨Z1478,(R Z5408 u112 112),Z1478,Z1478⟩,⟨(R Z2476 u44 44),Z6155,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,(R Z6791 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,Z6970,(R u1 Z40 1)⟩,⟨(R u82 Z906 82),(R Z4898 u112 112),(R Z7709 u116 116),(R u82 Z906 82)⟩,⟨(R u36 Z1825 36),(R (R Z5622 u38 38) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2841 127),(R Z6386 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3879,Z7138,Z284⟩,⟨Z1080,Z5191,Z1080,Z1080⟩,⟨Z2104,(R Z5849 u112 112),Z2104,Z2104⟩,⟨(R u63 Z3036 63),Z6534,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4364,(R Z7451 u118 118),(R Z481 u12 12)⟩,⟨Z1289,Z5319,Z1289,Z1289⟩,⟨Z2318,(R Z6048 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z6695 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z4767,Z7567,Z694⟩,⟨(R u32 Z1503 32),Z5441,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2532 113),Z6248,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z6817,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R Z7006 u116 116),(R u1 Z102 1)⟩,⟨Z948,(R (R Z5079 u38 38) u102 102),(R Z7751 u116 116),Z948⟩,⟨(R Z1918 u102 102),(R (R Z5679 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2884,Z6412,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z331 79),Z4024,(R Z7307 u88 88),(R u79 Z331 79)⟩,⟨Z1142,(R (R Z5213 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2141,Z5959,Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z6562 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4464,(R Z7501 u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1366 u31 31),Z5345,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2349,Z6080,Z2349,Z2349⟩,⟨(R u127 Z3254 127),Z6721,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,(R (R Z4790 u38 38) u102 102),(R Z7627 u116 116),Z715⟩,⟨Z1546,Z5493,Z1546,Z1546⟩,⟨(R u49 Z2595 49),Z6280,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,Z6835,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z173,Z3767,(R Z7084 u88 88),Z173⟩,⟨Z978,(R Z5112 u90 90),(R (R Z7794 u116 116) u118 118),Z978⟩,⟨Z2016,(R (R Z5797 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6463,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z377,Z4184,Z7346,Z377⟩,⟨Z1186,Z5244,Z1186,Z1186⟩,⟨Z2170,Z5992,Z2170,Z2170⟩,⟨(R u127 Z3152 127),(R Z6595 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4609 u38 38) u102 102),(R (R Z7520 u88 88) u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u32 Z1405 32),(R (R Z5388 u38 38) u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2384,(R Z6116 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z6765 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4810,(R Z7650 u118 118),(R u15 Z735 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5517 u90 90) u112 112),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u36 Z2667 36),Z6315,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3575,Z6862,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z6935,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R (R Z4870 u38 38) u102 102),Z7688,(R u15 Z762 15)⟩,⟨Z1808,(R Z5571 u90 90),Z1808,Z1808⟩,⟨(R Z2777 u38 38),(R Z6363 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z7117,(R u65 Z239 65)⟩,⟨Z1057,Z5166,Z1057,Z1057⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5819 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z3003,Z6510,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),Z4308,(R (R Z7409 u88 88) u118 118),(R u65 Z437 65)⟩,⟨Z1256,Z5297,Z1256,Z1256⟩,⟨(R u108 Z2224 108),Z6028,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3210,(R Z6644 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R (R Z7550 u88 88) u118 118),(R u79 Z659 79)⟩,⟨Z1482,(R Z5414 u112 112),Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R Z6160 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z6795 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,Z6975,(R u65 Z63 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4902,Z7722,(R u82 (R Z913 u81 81) 82)⟩,⟨(R u36 Z1834 36),Z5630,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2850 127),(R (R Z6391 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z294,Z3883,(R Z7155 u116 116),Z294⟩,⟨Z1090,Z5195,Z1090,Z1090⟩,⟨Z2110,(R Z5865 u112 112),Z2110,Z2110⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4388 u38 38) u90 90) u102 102),Z7473,(R u76 Z489 76)⟩,⟨Z1295,Z5324,Z1295,Z1295⟩,⟨Z2329,Z6056,Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,Z4772,Z7577,Z703⟩,⟨Z1510,Z5453,Z1510,Z1510⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6254,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3460,Z6821,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,Z7026,(R u65 Z117 65)⟩,⟨Z952,(R Z5088 u90 90),(R Z7756 u116 116),Z952⟩,⟨Z1923,Z5701,Z1923,Z1923⟩,⟨(R (R Z2909 u88 88) u118 118),Z6436,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4040,(R Z7313 u88 88),(R u79 Z341 79)⟩,⟨Z1167,Z5220,Z1167,Z1167⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R u108 Z3100 108),Z6567,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4504,(R Z7506 u88 88),(R u79 Z551 79)⟩,⟨Z1381,Z5350,Z1381,Z1381⟩,⟨Z2355,(R Z6092 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z6732,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,Z4794,Z7633,Z719⟩,⟨(R Z1550 u96 96),Z5500,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2610 49),(R Z6287 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,Z6841,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3794,(R Z7089 u88 88),(R u76 Z181 76)⟩,⟨Z988,Z5120,(R Z7820 u116 116),Z988⟩,⟨Z2027,(R (R Z5801 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2958 113),Z6479,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z383,Z4208,Z7361,Z383⟩,⟨(R u32 Z1190 32),Z5255,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2174 108),Z5999,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3163 127),Z6604,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4615 u38 38) u102 102),(R Z7524 u88 88),(R u76 Z608 76)⟩,⟨(R Z1418 u12 12),Z5394,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2397 u112 112),Z6128,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6769,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4814 u90 90),Z7656,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5525 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z6323,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,(R Z6871 u116 116),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z6948 u88 88),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4874 u38 38) u102 102),(R Z7694 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1813 u100 100),(R (R Z5581 u90 90) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2811 63),(R Z6371 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z268,Z3860,Z7127,Z268⟩,⟨(R Z1070 u81 81),(R Z5174 u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5833 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3013 u90 90),(R Z6522 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4324,(R Z7432 u118 118),(R u65 Z447 65)⟩,⟨Z1274,(R Z5309 u112 112),Z1274,Z1274⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6038,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3219,Z6660,Z3219,Z3219⟩⟩,⟨⟨Z679,Z4724,(R (R Z7555 u88 88) u118 118),Z679⟩,⟨Z1494,(R Z5418 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6168,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z6799 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3701,Z6983,(R u82 (R u65 Z67 65) 82)⟩,⟨Z922,Z5060,(R Z7732 u118 118),Z922⟩,⟨Z1885,(R Z5647 u112 112),Z1885,Z1885⟩,⟨Z2871,(R (R Z6396 u88 88) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u102 102),Z3980,(R Z7160 u116 116),(R Z298 u102 102)⟩,⟨(R u82 Z1107 82),Z5202,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2122,Z5872,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6546,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4408 u90 90) u112 112),(R Z7489 u88 88),(R u76 Z500 76)⟩,⟨Z1304,(R Z5328 u90 90),Z1304,Z1304⟩,⟨Z2340,Z6063,Z2340,Z2340⟩,⟨(R u63 Z3242 63),(R Z6707 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,(R Z4780 u112 112),Z7590,Z707⟩,⟨(R u32 Z1514 32),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2544 49),Z6260,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z6826 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7062,(R u65 Z128 65)⟩,⟨(R Z965 u81 81),Z5101,(R (R Z7766 u116 116) u118 118),(R Z965 u81 81)⟩,⟨Z2002,Z5706,Z2002,Z2002⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R Z4136 u90 90),(R Z7329 u116 116),Z349⟩,⟨(R Z1176 u88 88),(R Z5228 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,(R Z5975 u88 88),Z2155,Z2155⟩,⟨(R u108 Z3116 108),Z6576,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4593 u38 38) u102 102),(R Z7511 u88 88),(R u76 Z593 76)⟩,⟨Z1390,(R Z5359 u112 112),Z1390,Z1390⟩,⟨Z2364,Z6098,Z2364,Z2364⟩,⟨(R u127 Z3262 127),Z6737,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z723,Z4798,(R Z7640 u116 116),Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6294 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R Z6846 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3813,(R Z7094 u88 88),(R u1 Z195 1)⟩,⟨(R u82 Z998 82),(R Z5134 u112 112),(R Z7832 u118 118),(R u82 Z998 82)⟩,⟨(R u36 Z2035 36),(R (R Z5806 u38 38) u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,(R Z6486 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z394,Z4236,(R Z7385 u116 116),Z394⟩,⟨Z1194,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1194,Z1194⟩,⟨(R u108 Z2178 108),Z6007,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3175,Z6616,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z612 76),Z4628,(R (R Z7529 u88 88) u118 118),(R u76 Z612 76)⟩,⟨(R u76 Z1440 76),(R Z5399 u112 112),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6135,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6776 u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4823 u90 90),(R Z7664 u116 116),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6338 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R (R Z6881 u116 116) u118 118),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34506 ok34506)
