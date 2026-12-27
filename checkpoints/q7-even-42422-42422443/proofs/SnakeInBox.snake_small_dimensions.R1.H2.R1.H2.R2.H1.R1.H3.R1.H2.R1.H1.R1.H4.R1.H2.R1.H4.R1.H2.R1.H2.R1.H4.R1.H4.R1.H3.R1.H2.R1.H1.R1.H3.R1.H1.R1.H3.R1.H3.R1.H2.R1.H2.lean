import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 123159932829786) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 1098987168514752524) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 9002947964452679057476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 9664266256) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672361) (lf 105015306240048) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711868629) (lf 9002956945263654748180) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 1237139) (lf 8855211866882985787432) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 765686710691774472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695248) (lf 882806686598234160) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3219847)) (node (node (lf 270359) (lf 119858445107246) (lf 270359) (lf 270359)) (node (lf 15503777927) (lf 81371108376588) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899561) (lf 1098976173398786098) (lf 136904835899561) (lf 136904835899561)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 1135030259721961544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410819158163) (lf 127550597431308) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 9003056051943247773766) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1187857) (lf 8265123208911926280208) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 891820491177246788) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003542139083) (lf 8560118003799113007142) (lf 138003542139083) (lf 138003542139083)) (lf 114852565098911132447113276)) (node (node (lf 1319061) (lf 954855485617012776) (lf 1319061) (lf 1319061)) (node (lf 33539064504349) (lf 7231952413996934955016) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 891820483057057840) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 1564815) (lf 15033172020) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 97859890708492) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 891813888537444408) (lf 16846250155) (lf 16846250155)) (lf 3490121))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 105012488142856) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 6936777493816350752788) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1099005860212736104) (lf 16577650871) (lf 16577650871))) (node (node (lf 114359947894920) (lf 774704902646890524) (lf 114359947894920) (lf 114359947894920)) (node (lf 11363716799950966136852) (lf 801715503818178568) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133398294557) (lf 1098969576329019430) (lf 51133398294557) (lf 51133398294557)) (lf 1056887)) (node (node (lf 12550643867) (lf 100067101294636) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429847708) (lf 7674728314962298044424) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443580645) (lf 990906273405468720) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 15369347241) (lf 12214403126) (lf 15369347241) (lf 15369347241)) (node (lf 7315529797) (lf 945853783786012684) (lf 7315529797) (lf 7315529797)) (node (lf 16040911023) (lf 7674728343549600366652) (lf 16040911023) (lf 16040911023)) (lf 3539291))) (node (node (node (lf 11342520455) (lf 774698305577123856) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 105013293449236) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 7748515297854340235284) (lf 16443416725) (lf 16443416725)) (lf 17249018101)) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 7231790284410349322248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 8560172049193664806954) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 85837127663780156267462668) (lf 9150548925446248644652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 9002956938666584981512) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9002839868166017318962) (lf 16577781927) (lf 16577781927)) (lf 3408175)) (node (node (lf 100617059360903) (lf 1008908577555415098) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040730767) (lf 990895278289027084) (lf 16040730767) (lf 16040730767)) (node (lf 140753663541456) (lf 9003056046445689634876) (lf 140753663541456) (lf 140753663541456)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 131956428636256) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 111057922768908) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528305913909) (lf 9002956971651933814852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 80999653353768227677749252) (lf 123154966773776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 108864469516336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711950549) (lf 9003056024455457079316) (lf 16711950549) (lf 16711950549)) (lf 16846315707)) (node (node (lf 12282159251) (lf 92363808997416) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 882780298319101960) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450596896) (lf 990893079265738800) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3350935)) (node (node (lf 778267) (lf 138550143057966) (lf 778267) (lf 778267)) (node (lf 40136939708425) (lf 846767993437601804) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 846777892263657528) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 548916) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 9298276023513268551766) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 747678909252026388) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 1044946171472969802) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398537) (lf 9150666003643397701648) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864371) (lf 107764958199876) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020867820241098) (lf 7305793449980110340134) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 139105067049149)) (node (node (lf 1319049) (lf 9150539916047970631720) (lf 1319049) (lf 1319049)) (node (lf 68723570860061) (lf 8560117987306438590472) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 990899676335603760) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 6509830173) (lf 116553870278708) (lf 6509830173) (lf 6509830173)) (node (lf 129207314768011) (lf 108856349163532) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584194605) (lf 8560226100085774745656) (lf 7584194605) (lf 7584194605)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 702640711539064848) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350157) (lf 12818186252) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544200348022960848916) (lf 7231952420594004721684) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13872528070710259515496)) (node (node (lf 5570453523) (lf 8855220867485170778140) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 891787497707765768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 936842186350526506) (lf 68725987057749) (lf 68725987057749)) (lf 115457138689183988937637950)) (node (node (lf 12550627467) (lf 8264979109117012951084) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 882780301003620360) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 990907372917112880) (lf 2007269) (lf 2007269)) (lf 3227943)) (node (node (lf 125355869667460) (lf 123157516910646) (lf 125355869667460) (lf 125355869667460)) (node (lf 7315529741) (lf 882806686598234124) (lf 7315529741) (lf 7315529741)) (node (lf 62129722695729) (lf 882808888305942588) (lf 62129722695729) (lf 62129722695729)) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 9297933711458680799248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 860288695038050342) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 9002893894868871446548) (lf 134704470204565) (lf 134704470204565)) (lf 16712114361)) (node (node (lf 10182981046450943836164) (lf 1008892084880998428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 8559955857719852957704) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890928797) (lf 9002902914162754109482) (lf 123709890928797) (lf 123709890928797)) (lf 8658034801)) (node (node (lf 121508719730843) (lf 9150666019036560490540) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926681115941660810297348) (lf 1044909887589253128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 7305793456577180106802) (lf 66527500755017) (lf 66527500755017)) (lf 3162419)) (node (node (lf 1035923583082487942) (lf 14630469704) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16040648847) (lf 891820483057057804) (lf 16040648847) (lf 16040648847)) (node (lf 7852679251) (lf 8117459212916736180292) (lf 7852679251) (lf 7852679251)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 138554572243056) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430928) (lf 1044949469739221004) (lf 131956429430928) (lf 131956429430928)) (node (lf 139104933028083) (lf 1044942872938086468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 954842291477479440) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 891817741525762098) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354475983060) (lf 846767993437683750) (lf 136354475983060) (lf 136354475983060)) (lf 9298289549712696230074)) (node (node (lf 14429905047) (lf 11274879016) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 74774038839304) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821457) (lf 882808885621522480) (lf 17248821457) (lf 17248821457)) (lf 3211529)) (node (node (lf 1319063) (lf 12482723892) (lf 1319063) (lf 1319063)) (node (lf 57729796874309) (lf 1044926379994693644) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 7674728341350577111096) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 1220741) (lf 589859) (lf 1220741) (lf 1220741)) (node (lf 837765199746654346) (lf 860278797419986952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8929206034056095482002) (lf 882786895388868628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 990906274479308880) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072136) (lf 756690504137375772) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538930286613) (lf 1044946177043005514) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126020317460381850) (lf 8560181054193896308774) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 139104664395965)) (node (node (lf 1269787) (lf 9298167911833444024360) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 7305757404690416893960) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 936857579513495600) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227925)) (node (node (lf 15100813469) (lf 981901273039798324) (lf 15100813469) (lf 15100813469)) (node (lf 5436432397) (lf 120952453464076) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 8560280143281303289912) (lf 7584210991) (lf 7584210991)) (lf 3408215))) (node (node (node (lf 1122313) (lf 756683905725431824) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410572) (lf 107764957872140) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16443416787) (lf 828743702544842772) (lf 16443416787) (lf 16443416787)) (lf 13872528070710125199416)) (node (node (lf 14161191059) (lf 1008892084880834588) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 990866690986311688) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 7231925411090868355114) (lf 68725987057693) (lf 68725987057693)) (lf 2105535)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 891787500258377736) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 120953527566384) (lf 6912794663) (lf 6912794663)) (lf 3506473)) (node (node (lf 88858040197222780681601030) (lf 1008906378532159542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315628045) (lf 990893079265738764) (lf 7315628045) (lf 7315628045)) (node (lf 111225344864161882050265136) (lf 891816087560699964) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3539297))) (node (node (node (lf 11476787339) (lf 79169669464080) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1044940128051331110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 9002902902068126203924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712016057)) (node (node (lf 10182981059645553156100) (lf 8043735265026314502172) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 136901614297257) (lf 6789149491433807593480) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 1098971775352274986) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17249050865)) (node (node (lf 121508719730837) (lf 954858784151732270) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 828743699054886924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 8117450195821876772914) (lf 66527500509225) (lf 66527500509225)) (lf 3424565)) (node (node (lf 31339370061863) (lf 16912449608) (lf 31339370061863) (lf 31339370061863)) (node (lf 130855843971214) (lf 990899676335603724) (lf 130855843971214) (lf 130855843971214)) (node (lf 16846332147) (lf 7674755369545411149892) (lf 16846332147) (lf 16846332147)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 774698305241579536) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 1117009263874179144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033618214931) (lf 1098993765584617484) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664461525) (lf 936857581392625734) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171595) (lf 1134986279256653840) (lf 1171595) (lf 1171595)) (node (lf 133603213598867) (lf 891817741928415288) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 91266713255974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329235005)) (node (node (lf 12416376969) (lf 123156577386536) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150619963546) (lf 7305712368694143107080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876611) (lf 990895278289027120) (lf 876611) (lf 876611)) (lf 3326217)) (node (node (lf 1269903) (lf 589876) (lf 1269903) (lf 1269903)) (node (lf 12101532530700077023300) (lf 882798990016725004) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7181262891) (lf 882806689282687032) (lf 7181262891) (lf 7181262891)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 14631329882) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422538) (lf 860288693024784392) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995624981) (lf 1044916484390125588) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 8560280157574954451026) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 8855193845887406506012) (lf 87970662170760) (lf 87970662170760)) (node (lf 11363716799950966136882) (lf 134153237332076) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057755) (lf 8560226090190170095654) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606779068)) (node (node (lf 6107144219) (lf 11543150636) (lf 6107144219) (lf 6107144219)) (node (lf 139100905906333) (lf 846751503984590856) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258181) (lf 936859778536783920) (lf 7047258181) (lf 7047258181)) (lf 3375389)) (node (node (lf 319523) (lf 1008926169741606964) (lf 319523) (lf 319523)) (node (lf 7315628107) (lf 828760191729549324) (lf 7315628107) (lf 7315628107)) (node (lf 16175194287) (lf 9003056044246666379320) (lf 16175194287) (lf 16175194287)) (lf 3539287))) (node (node (node (lf 9740061023700435124228) (lf 8855193839290336739344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189349415) (lf 127556167467020) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482325) (lf 9002857866071852417044) (lf 16443482325) (lf 16443482325)) (lf 16712130793)) (node (node (lf 14161240211) (lf 10469572636) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 6124985639985762959368) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 846770195682263082) (lf 8389369885) (lf 8389369885)) (lf 2023663)) (node (node (lf 51131384569877) (lf 1008900880974020652) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 936823496532164616) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 134148204101680) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 96218610196615) (lf 123157785346106) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040730827) (lf 882808885621522444) (lf 16040730827) (lf 16040730827)) (node (lf 132507192074449) (lf 9002956967253887303740) (lf 132507192074449) (lf 132507192074449)) (lf 3178857))) (node (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 860288695306485802) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 936830093601931284) (lf 16577650887) (lf 16577650887)) (lf 8389615707)) (node (node (lf 14295474325) (lf 774711498374479912) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 765686706665242632) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 936846584397054000) (lf 794719) (lf 794719)) (lf 1157563659344281824)) (node (node (lf 990895282853224602) (lf 102266258800686) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 98531217821732469624815622) (lf 909808493555515404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 8560181060790966075442) (lf 132506789404841) (lf 132506789404841)) (lf 3424567)) (node (node (lf 57728185999399) (lf 136353669906516) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965257) (lf 936857579513495564) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 9002920942854914785348) (lf 16577880243) (lf 16577880243)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 131956025983066) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 936859778536783884) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8117513256112264724548) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 116557896908816) (lf 1946296333) (lf 1946296333)) (node (lf 62125695672337) (lf 105015708942384) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761493) (lf 8560280123490093989908) (lf 1761493) (lf 1761493)) (lf 16980599003)) (node (node (lf 1237127) (lf 95668786282536) (lf 1237127) (lf 1237127)) (node (lf 103916399648939) (lf 801715503818473480) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 891813885987192880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260675)) (node (node (lf 270351) (lf 123156980039726) (lf 270351) (lf 270351)) (node (lf 1035945575395639430) (lf 1098959680723648524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 7231970454783723536440) (lf 136905372803241) (lf 136905372803241)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1135043453861691464) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 1099005860212703244) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980628) (lf 1098987168515063878) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175837705) (lf 9298140877041540218896) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 909834889686761540) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733373595) (lf 828753598149492774) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792886373586534460)) (node (node (lf 1220745) (lf 1080956277062434856) (lf 1220745) (lf 1220745)) (node (lf 68723570860085) (lf 7305739390291907379208) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 909834881834975280) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 855771900466610318) (lf 16107044916) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15772377291) (lf 101158828245004) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 9002902921859335503928) (lf 15772246187) (lf 15772246187)) (lf 3539273))) (node (node (node (lf 13355786375) (lf 6420169578360718196752) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 105013292728332) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 7231925398996240449556) (lf 51132995510293) (lf 51132995510293)) (lf 9150697582724241866934)) (node (node (lf 1204243) (lf 783712100559470620) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 828737101985054728) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 828755793683021866) (lf 8389369947) (lf 8389369947)) (lf 1056879)) (node (node (lf 14698127515) (lf 8264961094718503436332) (lf 14698127515) (lf 14698127515)) (node (lf 138551150084252) (lf 7748515291257270468616) (lf 138551150084252) (lf 138551150084252)) (node (lf 15638241477) (lf 1044949469739221040) (lf 15638241477) (lf 15638241477)) (lf 3522845)) (node (node (lf 15369314437) (lf 116560447045686) (lf 15369314437) (lf 15369314437)) (node (lf 5436383245) (lf 97863783038988) (lf 5436383245) (lf 5436383245)) (node (lf 1958063) (lf 7748515319844572790844) (lf 1958063) (lf 1958063)) (lf 3318163))) (node (node (node (lf 9731907717) (lf 8264916043329066860560) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 860280998456541222) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 8117450179329202356244) (lf 134705007206597) (lf 134705007206597)) (lf 141303956283577)) (node (node (lf 29139004465157) (lf 136349911810076) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 7305577260705321746440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 882798992701292586) (lf 121510733455517) (lf 121510733455517)) (lf 8658067577)) (node (node (lf 85837127663781805736230924) (lf 8855446056262632734764) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704851525) (lf 8560280116893024223240) (lf 5704851525) (lf 5704851525)) (node (lf 15503777959) (lf 7231970451485188653106) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 127005875364007) (lf 8855419042361449857082) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040681671) (lf 1044938474622779404) (lf 16040681671) (lf 16040681671)) (node (lf 1153054011731804368) (lf 1098981670956924988) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 136354475212896) (lf 11342766217) (lf 11342766217)) (node (lf 16175079633) (lf 1098989367538040844) (lf 16175079633) (lf 16175079633)) (node (lf 68727329169461) (lf 8560280149878373056580) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 131951059927056) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 12818677808) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 1098959680724369428) (lf 1843413) (lf 1843413)) (lf 16846250203)) (node (node (lf 14429642899) (lf 1008898681950601256) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 891787497708060680) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305041) (lf 1044936275599491120) (lf 15101305041) (lf 15101305041)) (lf 3482023)) (node (node (lf 188431) (lf 1080959575597318190) (lf 188431) (lf 188431)) (node (lf 57729796874311) (lf 882796790993436684) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 9002857885863061717048) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 1597492) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 9298276025712291807322) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 765693303735009300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 1098989367538319434) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 9298239956233342550032) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 1098986074036666436) (lf 33538661834773) (lf 33538661834773)) (node (lf 990912328639266970) (lf 7674728331454972461094) (lf 990912328639266970) (lf 990912328639266970)) (lf 141304224719069)) (node (node (lf 1515681) (lf 9298113868637915480104) (lf 1515681) (lf 1515681)) (node (lf 33538661785629) (lf 828737105475076104) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990891) (lf 1044942872669356080) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 6509830161) (lf 123151745351732) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 111055640854540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501029) (lf 936849884811231288) (lf 8389501029) (lf 8389501029)) (lf 3391829))) (node (node (node (lf 13355901063) (lf 8855139796094808195088) (lf 13355901063) (lf 13355901063)) (node (lf 59927477755949) (lf 105015306240012) (lf 59927477755949) (lf 59927477755949)) (node (lf 12544308438262509879316) (lf 7674674278363839266836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13872528070710259515448)) (node (node (lf 10134659219) (lf 9150368772665060474908) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 909801896485683208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 1044928579018031146) (lf 53332555767837) (lf 53332555767837)) (lf 2105595)) (node (node (lf 14698111115) (lf 11543314476) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9002893888271801679880) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 115455969345584) (lf 1876165) (lf 1876165)) (lf 3309863)) (node (node (lf 15302197380) (lf 131953610063926) (lf 15302197380) (lf 15302197380)) (node (lf 7315628101) (lf 891813885987192844) (lf 7315628101) (lf 7315628101)) (node (lf 62129722499121) (lf 9002893916859104002108) (lf 62129722499121) (lf 62129722499121)) (lf 3473761))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 860290894061338662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 7674737328758622568468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018089)) (node (node (lf 10182981059645553156114) (lf 1080949679992668188) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524279136297) (lf 666607518889443336) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218653) (lf 990885383758381098) (lf 139103322218653) (lf 139103322218653)) (lf 8658034785)) (node (node (lf 103914654638229) (lf 9298239971626505338924) (lf 103914654638229) (lf 103914654638229)) (node (lf 125358554259650) (lf 9003056017858387312648) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642313) (lf 7453367409167124955186) (lf 66528037642313) (lf 66528037642313)) (lf 3309875)) (node (node (lf 1035927981128999046) (lf 15033172040) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130855844004038) (lf 909834881834975244) (lf 130855844004038) (lf 130855844004038)) (node (lf 7852679219) (lf 8560181070686570725444) (lf 7852679219) (lf 7852679219)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 138555109113976) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 114356457701388) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 9003056050843736145988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745239183) (lf 1008885487811231760) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 1044940128856637490) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 882796790993518630) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 10134659209) (lf 116559507521576) (lf 10134659209) (lf 10134659209)) (node (lf 7010609527555859234970) (lf 1098953083654111240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101206689) (lf 891816085010481200) (lf 15101206689) (lf 15101206689)) (lf 3227913)) (node (node (lf 1319055) (lf 954865381221548084) (lf 1319055) (lf 1319055)) (node (lf 44535120437257) (lf 91266713174028) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 7748515317645549535288) (lf 7449976939) (lf 7449976939)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 1597512) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064430763) (lf 860280996443275272) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1744981) (lf 936830091722620948) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1044949470007853136) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849055752) (lf 7822176177757792567324) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325524332597) (lf 111063493083210) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 891803992932794406) (lf 1810525) (lf 1810525)) (lf 1153060609606975708)) (node (node (lf 1946378259) (lf 9298239969427482083368) (lf 1946378259) (lf 1946378259)) (node (lf 103916399599773) (lf 7674692286165279014920) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 945864778902454320) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 1319057) (lf 1008922871206674484) (lf 1319057) (lf 1319057)) (node (lf 6241738821) (lf 127550328537100) (lf 6241738821) (lf 6241738821)) (node (lf 16175194347) (lf 990893080339775544) (lf 16175194347) (lf 16175194347)) (lf 3424599))) (node (node (node (lf 40133315338247) (lf 92368640737296) (lf 40133315338247) (lf 40133315338247)) (node (lf 12684992683) (lf 108864469516300) (lf 12684992683) (lf 12684992683)) (node (lf 14295916693) (lf 9002839851673342902292) (lf 14295916693) (lf 14295916693)) (lf 136905775554793)) (node (node (lf 12013723795) (lf 1134992876326256668) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1044909887320064008) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 7231952432688632627242) (lf 8389369941) (lf 8389369941)) (lf 2056439)) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (node (lf 581699) (lf 9002902895471056437256) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1098999263142838320) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 88859811084653856798556166) (lf 12482838586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249052440094292082700) (lf 1044936275599491084) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111225898279995991998988336) (lf 909830486070214716) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3162467))) (node (node (node (lf 13624270987) (lf 954842291477315600) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365801) (lf 105014501408806) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248573974) (lf 909808495837659156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445854497302812360888)) (node (node (lf 10537312403) (lf 9150539909450900865052) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 7231871349203642138632) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 828760191729549360) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050849)) (node (node (lf 846764701413228692) (lf 1008901980485484590) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630279) (lf 846758097832804364) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 8560172053591711318066) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506485)) (node (node (lf 26940786663433) (lf 119860995244116) (lf 26940786663433) (lf 26940786663433)) (node (lf 130855441318030) (lf 1044942872669356044) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443662547) (lf 8117477227315245695044) (lf 16443662547) (lf 16443662547)) (lf 3375481)))) (node (node (node (node (lf 873778601320824964) (lf 13087408144) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1400875) (lf 1135023662652096584) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1044956066809085964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513108) (lf 9002947965552190685254) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222791) (lf 8043735258429244735504) (lf 11745222791) (lf 11745222791)) (node (lf 102266796662930) (lf 909832140437930040) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439179) (lf 1098969576328527910) (lf 121510733439179) (lf 121510733439179)) (lf 68726792364093)) (node (node (lf 1237129) (lf 131952670539816) (lf 1237129) (lf 1237129)) (node (lf 9224227823600260169882) (lf 8560090965708674318344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1044938474622779440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765)) (node (node (lf 1564827) (lf 14227767348) (lf 1564827) (lf 1564827)) (node (lf 12101424440460528091144) (lf 936842186350477324) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943819) (lf 9002893914660080746552) (lf 16040943819) (lf 16040943819)) (lf 3375433))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 860290892048072712) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 81371108605972) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 9003002015344788996178) (lf 16577880247) (lf 16577880247))) (node (node (lf 114358941237384) (lf 9150341751067296202780) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025198314593337364) (lf 666607512983797768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555816989) (lf 936839989206581286) (lf 53332555816989) (lf 53332555816989)) (lf 1139548161054572732)) (node (node (lf 6107389979) (lf 954857684640104492) (lf 6107389979) (lf 6107389979)) (node (lf 103916332482716) (lf 9002857859474782650376) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852630117) (lf 990902974870536240) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 352291) (lf 1135026961187029044) (lf 352291) (lf 352291)) (node (lf 6241738765) (lf 882803388063301644) (lf 6241738765) (lf 6241738765)) (node (lf 1958123) (lf 1098979471933669432) (lf 1958123) (lf 1958123)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 6420241635954756255760) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189316623) (lf 12818677772) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832803989) (lf 7305793440084505690132) (lf 14832803989) (lf 14832803989)) (lf 136905775456441)) (node (node (lf 14161436819) (lf 116558702215196) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 666607514862911496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890978005) (lf 7305793452179133595690) (lf 123709890978005) (lf 123709890978005)) (lf 2023615)) (node (node (lf 85837127537679366701088780) (lf 1080958476085690412) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 9002947931467330224136) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 6936804531906789441586) (lf 16040911047) (lf 16040911047)) (lf 3457325)) (node (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027415695) (lf 909830483788398604) (lf 14027415695) (lf 14027415695)) (node (lf 141303419314385) (lf 8560280145480326545468) (lf 141303419314385) (lf 141303419314385)) (lf 3211625))) (node (node (node (lf 909820593553129611) (lf 8855256889685120040976) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 62125695688745) (lf 882810541734133802) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 9002947938064399990804) (lf 14430036119) (lf 14430036119)) (lf 8389615675)) (node (node (lf 954848892909928580) (lf 6715389554328785485864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 7231889363602151653384) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1044932977064558640) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 990895282651873428) (lf 11677532206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504384708614) (lf 936830091722391564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915945) (lf 909824988512075826) (lf 136904835915945) (lf 136904835915945)) (lf 3522871)) (node (node (lf 57727112241161) (lf 138552693194836) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 990900775847247884) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 8117504248913009967172) (lf 16846315731) (lf 16846315731)) (lf 3473785))))) (node (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 89464347826477860678582280) (lf 136354072559706) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 53331750363153) (lf 990902974870536204) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867093) (lf 8560235113882099269700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3020038157) (lf 117657408552976) (lf 3020038157) (lf 3020038157)) (node (lf 62125695639569) (lf 105015977410608) (lf 62125695639569) (lf 62125695639569)) (node (lf 1843415) (lf 9003001981259928535060) (lf 1843415) (lf 1843415)) (lf 16980598971)) (node (node (lf 1499287) (lf 783718698971414568) (lf 1499287) (lf 1499287)) (node (lf 103916399648923) (lf 828737101985349640) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 909828284765110320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391)) (node (node (lf 221207) (lf 131953073193006) (lf 221207) (lf 221207)) (node (lf 44535120453701) (lf 91262686642188) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465828) (lf 7305757431078695960632) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 9150666041026793046100) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 134148204101644) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 936859780415881290) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 44531361882121) (lf 8855446040869469945872) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286643) (lf 936856487451033668) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139035) (lf 7231970444888118886438) (lf 138003542139035) (lf 138003542139035)) (lf 139105067245789)) (node (node (lf 1515669) (lf 8265096200508301541416) (lf 1515669) (lf 1515669)) (node (lf 33539064438813) (lf 7453313342881852227592) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 936856480001851440) (lf 1925351) (lf 1925351)) (lf 3408145)) (node (node (lf 1318945) (lf 16643981364) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 103358119936012) (lf 14698504331) (lf 14698504331)) (node (lf 1126030764498567338) (lf 8117477220718175928376) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 702640710196887568) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 105014500835340) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 8560090972305744085012) (lf 64327672045589) (lf 64327672045589)) (lf 2039929)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 846751500762972168) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 846770192460939306) (lf 6241869853) (lf 6241869853)) (lf 1007735)) (node (node (lf 12550627475) (lf 9150404810258172526636) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 8117450172732132589576) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 114356457701424) (lf 1908965) (lf 1908965)) (lf 3162407)) (node (node (lf 11544100996) (lf 117659958689846) (lf 11544100996) (lf 11544100996)) (node (lf 7315628113) (lf 1098976173398310924) (lf 7315628113) (lf 7315628113)) (node (lf 1974385) (lf 8117450201319434911804) (lf 1974385) (lf 1974385)) (lf 3375457))) (node (node (node (lf 11342520453) (lf 8855211853688846254096) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971407) (lf 105014500917286) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 8560172037099036901396) (lf 121510330671253) (lf 121510330671253)) (lf 16712114409)) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 7674512142180183867400) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 9002893906963499352106) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 103914386186389) (lf 9150593961442522431532) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778593349) (lf 990866692060708872) (lf 6778593349) (lf 6778593349)) (node (lf 9076870068535266164902) (lf 846774593728774194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211569)) (node (node (lf 819750800968704134) (lf 14227767368) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13624729743) (lf 103361341259788) (lf 13624729743) (lf 13624729743)) (node (lf 140753663492304) (lf 7453376426261984362564) (lf 140753663492304) (lf 140753663492304)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 138553498501216) (lf 15637749927) (lf 15637749927)) (node (lf 15101206673) (lf 945870276460675084) (lf 15101206673) (lf 15101206673)) (node (lf 112434528969722038816768052) (lf 990899677409542212) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154255887) (lf 136349106503696) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 860288695843356722) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040021) (lf 801731996492890150) (lf 2040021) (lf 2040021)) (lf 16846250171)) (node (node (lf 12282159239) (lf 100066832859176) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 936823494652854280) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 101162317971504) (lf 17248821469) (lf 17248821469)) (lf 3383707)) (node (node (lf 778263) (lf 12214255668) (lf 778263) (lf 778263)) (node (lf 44535120453641) (lf 891803990382395404) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465768) (lf 7305793459875714990136) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195205))) (node (node (node (lf 1122437) (lf 13087719478) (lf 1122437) (lf 1122437)) (node (lf 102816082649227) (lf 9298276037806919712880) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 828743699055116308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896983) (lf 8560235120479169036368) (lf 7986896983) (lf 7986896983))) (node (node (lf 82209907429028706310520840) (lf 756690502795198492) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325524299827) (lf 108864469827654) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126020867820241050) (lf 8560172046994641551398) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 141304224719037)) (node (node (lf 1515657) (lf 8265123222106065813544) (lf 1515657) (lf 1515657)) (node (lf 68723570810925) (lf 9002839845076273135624) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925315) (lf 107759387836464) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 1319069) (lf 131948912115764) (lf 1319069) (lf 1319069)) (node (lf 5436432453) (lf 114354578391052) (lf 5436432453) (lf 5436432453)) (node (lf 8389500973) (lf 9002947957855609290808) (lf 8389500973) (lf 8389500973)) (lf 3424597))) (node (node (node (lf 13356032135) (lf 6346436645261274316816) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 105015708942348) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509764628) (lf 7748461254658811691028) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 13872496543863466164280)) (node (node (lf 10403094675) (lf 10469408796) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 936823494652559368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389402717) (lf 93465736511530) (lf 8389402717) (lf 8389402717)) (lf 2105591)) (node (node (lf 14698373275) (lf 116559775957036) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 7674737322161552801800) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1098993765584617520) (lf 7047274567) (lf 7047274567)) (lf 3326247)) (node (node (lf 15302230148) (lf 136351656640566) (lf 15302230148) (lf 15302230148)) (node (lf 6241689613) (lf 909828284765110284) (lf 6241689613) (lf 6241689613)) (node (lf 62129454063665) (lf 7674737350748855124028) (lf 62129454063665) (lf 62129454063665)) (lf 3490145))) (node (node (node (lf 2885787659) (lf 7895990169053459496976) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 882810541465698342) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 8560181044298291658772) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 10182981059645083369476) (lf 1116978477548503068) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 9002677715489687502856) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053717661) (lf 1044928579286925354) (lf 139103053717661) (lf 139103053717661)) (lf 8657969249)) (node (node (lf 121506840682645) (lf 9298276000423524368428) (lf 121506840682645) (lf 121506840682645)) (node (lf 116561454579844) (lf 1098953083654602760) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642281) (lf 7674728338052042227762) (lf 66528037642281) (lf 66528037642281)) (lf 3375413)) (node (node (lf 1035927981531652230) (lf 16107044936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362766901390) (lf 936856480001851404) (lf 114362766901390) (lf 114362766901390)) (node (lf 7718199347) (lf 891820485607211076) (lf 7718199347) (lf 7718199347)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1008922871206674504) (lf 15637881001) (lf 15637881001)) (node (lf 50033618231379) (lf 1098992666072973324) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 1098986069003436100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 1080943082922901520) (lf 1187983) (lf 1187983)) (node (lf 102816619585683) (lf 105015306715186) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 891803990382477350) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366109)) (node (node (lf 12416376981) (lf 117659019165736) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029098) (lf 6936777487219280986120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214430625952) (lf 936852081955274800) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3260681)) (node (node (lf 1564833) (lf 1008908577555300404) (lf 1564833) (lf 1564833)) (node (lf 57729259970569) (lf 93461709930508) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 8117450199120411656248) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 1613957) (lf 14228676692) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438154) (lf 105012487651336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132995625029) (lf 945837291111579668) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 9003056057440805912656) (lf 16712130775) (lf 16712130775))) (node (node (lf 114908697059465) (lf 8043537106642709839900) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 120959097733212) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817045) (lf 8560199068592405823526) (lf 53332555817045) (lf 53332555817045)) (lf 1153060609606975676)) (node (node (lf 1946378251) (lf 9298275998224501112872) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021037) (lf 8117414143935113560072) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 1044943972181000240) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 1843361) (lf 1080980466318344244) (lf 1843361) (lf 1843361)) (node (lf 7315480645) (lf 7248150540) (lf 7315480645) (lf 7315480645)) (node (lf 16175194343) (lf 9003002001051137835064) (lf 16175194343) (lf 16175194343)) (lf 3473751))) (node (node (node (lf 40133315338245) (lf 756683907067609104) (lf 40133315338245) (lf 40133315338245)) (node (lf 12617883818) (lf 111063492804620) (lf 12617883818) (lf 12617883818)) (node (lf 121510330785941) (lf 7231970434992514236436) (lf 121510330785941) (lf 121510330785941)) (lf 16712130805)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 74774038544392) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 7305739408983605051434) (lf 6241820701) (lf 6241820701)) (lf 2056431)) (node (node (lf 33537050976269) (lf 136350985551916) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 909801898767892488) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 127550597431344) (lf 16577798375) (lf 16577798375)) (lf 3195179)) (node (node (lf 88859811120682653817520134) (lf 116560715481146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285802479628) (lf 101162317971468) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279995991730552880) (lf 8560226102284798001212) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309923))) (node (node (node (lf 11476885643) (lf 1008885487811067920) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365777) (lf 1098983323579875366) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134471) (lf 9002920916466635718676) (lf 14430134471) (lf 14430134471)) (lf 2056315)) (node (node (lf 14295408787) (lf 8265123215508996046876) (lf 14295408787) (lf 14295408787)) (node (lf 16711622825) (lf 747672312182259720) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 846774590507466800) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249018097)) (node (node (lf 990879889489084564) (lf 1135002771930906670) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687899719) (lf 882786895388639244) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751456828358694338600) (lf 882803390747803698) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359031)) (node (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 107759387836428) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 8560199085085080240196) (lf 16443662515) (lf 16443662515)) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 1080987063388209224) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 120953527566348) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863588) (lf 990900776921169990) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171591) (lf 8265096187314162008080) (lf 1171591) (lf 1171591)) (node (lf 133053390700723) (lf 1044940129259290680) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003542139091) (lf 7231925408891845099558) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658288700)) (node (node (lf 1515671) (lf 136350717116456) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 801715507710803976) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 103361341259824) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 1237135) (lf 14362001460) (lf 1237135) (lf 1237135)) (node (lf 12101532530700077023240) (lf 1044928579017981964) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943787) (lf 7674737348549831868472) (lf 16040943787) (lf 16040943787)) (lf 3424585))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350187) (lf 882810539452432392) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734814781461) (lf 1098959680723877908) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1044956067077619804) (lf 16577781975) (lf 16577781975))) (node (node (lf 114359947894926) (lf 9297915703657241051164) (lf 114359947894926) (lf 114359947894926)) (node (lf 11363716797751741530132) (lf 747672307484426248) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6241869909) (lf 990883184735125542) (lf 6241869909) (lf 6241869909)) (lf 1153060609204125884)) (node (node (lf 10537361555) (lf 1080958476085526572) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198956) (lf 7305793433487435923464) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315693637) (lf 111057922768944) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 417827) (lf 1080987063388209204) (lf 417827) (lf 417827)) (node (lf 7315480589) (lf 891810587452260364) (lf 7315480589) (lf 7315480589)) (node (lf 16040943791) (lf 7305793462074738245692) (lf 16040943791) (lf 16040943791)) (lf 3391835))) (node (node (node (lf 9740205152082650513412) (lf 774698304234946576) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122169870) (lf 134153237331980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416773) (lf 7453367392674450538516) (lf 16443416773) (lf 16443416773)) (lf 16712130745)) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 6567707497755597504520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 7453367404769078444074) (lf 139103322218715) (lf 139103322218715)) (lf 1958079)) (node (node (lf 85837127663781805736280084) (lf 9150539918246993887276) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 8117513223126915891208) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 7231952437086679138354) (lf 16040911015) (lf 16040911015)) (lf 3506477)) (node (node (lf 100616656707719) (lf 136351925076026) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040730823) (lf 936852081955274764) (lf 16040730823) (lf 16040730823)) (node (lf 140753663541480) (lf 990895279363031100) (lf 140753663541480) (lf 140753663541480)) (lf 3309929))) (node (node (node (lf 1140957195) (lf 102264245534736) (lf 1140957195) (lf 1140957195)) (node (lf 62125695688721) (lf 1044940128319766570) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 8117513229723985657876) (lf 135804116066455) (lf 135804116066455)) (lf 8255135803)) (node (node (lf 1237015) (lf 6862963506918730334248) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 7305676339897124077576) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 97863783039024) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 990895282853224596) (lf 116559910174766) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 15503909063) (lf 945837291111350284) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803301) (lf 990889781804892210) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 31339370061833) (lf 123159664394326) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096337) (lf 1044943972181000204) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 8560226106682844512324) (lf 16846315699) (lf 16846315699)) (lf 3506553))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786848227336) (lf 138553095848026) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 62127843385361) (lf 1044946171204288524) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867061) (lf 945863681135755332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020136461) (lf 119856431841296) (lf 3020136461) (lf 3020136461)) (node (lf 11216124826914795126824) (lf 107764957872176) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2040023) (lf 1044916484659019796) (lf 2040023) (lf 2040023)) (lf 16846315739)) (node (node (lf 1761431) (lf 11274715176) (lf 1761431) (lf 1761431)) (node (lf 138001394393267) (lf 846751500763267080) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 936849882931986480) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293443)) (node (node (lf 221199) (lf 136351119769646) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 828753594659684364) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 8560136028093227171896) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 426019) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 9298239993616737894484) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361344659) (lf 747678905225494548) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 990902975944425546) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 9298167898639304491024) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 1044942878508122180) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407790235) (lf 846767996659007526) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245757)) (node (node (lf 12416458889) (lf 8855392010868080934952) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860077) (lf 7674674271766769500168) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 945863679390810160) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 2214830097) (lf 16912449588) (lf 2214830097) (lf 2214830097)) (node (lf 15772246155) (lf 107756703318028) (lf 15772246155) (lf 15772246155)) (node (lf 8389533805) (lf 909828287046959160) (lf 8389533805) (lf 8389533805)) (lf 3277139))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 105014769303564) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 6936804515414115024916) (lf 64327135043605) (lf 64327135043605)) (lf 66528306077753)) (node (node (lf 5570207763) (lf 783712101901647900) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 882780298318807048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 882798990016774186) (lf 6510321749) (lf 6510321749)) (lf 974959)) (node (node (lf 14698111123) (lf 102266124582956) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 8560172030501967134728) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1098992666072973360) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 15302230184) (lf 119858981978166) (lf 15302230184) (lf 15302230184)) (node (lf 6241787917) (lf 846777889042399244) (lf 6241787917) (lf 6241787917)) (node (lf 62129722695761) (lf 8560172059089269456956) (lf 62129722695761) (lf 62129722695761)) (lf 3408225))) (node (node (node (lf 11342585993) (lf 9150359758868735950864) (lf 11342585993) (lf 11342585993)) (node (lf 131403384938639) (lf 860285396503117862) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 882786898073387028) (lf 134705007206549) (lf 134705007206549)) (lf 136905641238713)) (node (node (lf 10182836931262867980292) (lf 954848888547246108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 7748299118475156291592) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218709) (lf 8560181056392919564330) (lf 139103322218709) (lf 139103322218709)) (lf 8658067553)) (node (node (lf 121506572230805) (lf 9298167914032467279916) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899512325) (lf 9003001974662858768392) (lf 4899512325) (lf 4899512325)) (node (lf 1908841) (lf 9002857882564526833714) (lf 1908841) (lf 1908841)) (lf 3244337)) (node (node (lf 1035927981531660455) (lf 14362001480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16040681615) (lf 1098981670956531724) (lf 16040681615) (lf 16040681615)) (node (lf 1990771) (lf 7674737355146901635140) (lf 1990771) (lf 1990771)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 136355548954736) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948497) (lf 990906273405468684) (lf 16174948497) (lf 16174948497)) (node (lf 112434676543674628493180980) (lf 9003002007648207601732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (node (lf 30240126951443) (lf 882810542271004722) (lf 30240126951443) (lf 30240126951443)) (node (lf 2040033) (lf 828753594659766310) (lf 2040033) (lf 2040033)) (lf 16846119099)) (node (node (lf 14429642887) (lf 102265856147496) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 1044909887320358920) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 1098979471933243440) (lf 15101304993) (lf 15101304993)) (lf 3178761)) (node (node (lf 1319067) (lf 1080963973643681844) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 936839987327189004) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449384) (lf 7453367412465659838520) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 13087752250) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 105012487356424) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 846758097833033748) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 945870278205522000) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 92369446043676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412501) (lf 990902981514461258) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126020867820175514) (lf 882796793678037030) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 141304224522429)) (node (node (lf 828750302433935496) (lf 9298140890235679752232) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570810909) (lf 7231970428395444469768) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 1098986069003108400) (lf 1990851) (lf 1990851)) (lf 3195157)) (node (node (lf 10805813393) (lf 138546787188788) (lf 10805813393) (lf 10805813393)) (node (lf 7315529803) (lf 115454224236556) (lf 7315529803) (lf 7315529803)) (node (lf 1957999) (lf 9002956965054864048184) (lf 1957999) (lf 1957999)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 6420223621556246741008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 105015977410572) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 8117396136133673811988) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259417144)) (node (node (lf 12013707411) (lf 954848888547082268) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 945830694041518088) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 1098971775351783466) (lf 6510321693) (lf 6510321693)) (lf 2105583)) (node (node (lf 8043618171440365453450) (lf 117659287601196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8560181037701221892104) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1044956066809086000) (lf 7047274535) (lf 7047274535)) (lf 3408169)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 7315431437) (lf 936849882931986444) (lf 7315431437) (lf 7315431437)) (node (lf 111225898279995991999184976) (lf 8560181066288524214332) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3514795))) (node (node (node (lf 5033271307) (lf 9664102416) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 990896932522786854) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672326) (lf 891794097328144404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018041)) (node (node (lf 83418980840616371454885892) (lf 1134992876326420508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639145) (lf 6567788562548890320904) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 9003056036550084984874) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249050873)) (node (node (lf 121508719763613) (lf 11677368366) (lf 121508719763613) (lf 121508719763613)) (node (lf 125357547602052) (lf 81367081844748) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129453998121) (lf 7748515314347014651954) (lf 62129453998121) (lf 62129453998121)) (lf 3391797)) (node (node (lf 1384489) (lf 16643981384) (lf 1384489) (lf 1384489)) (node (lf 130855844003982) (lf 945863679390810124) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577896691) (lf 9002902928456405270596) (lf 16577896691) (lf 16577896691)) (lf 3309941)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 1080980466318344264) (lf 15637749897) (lf 15637749897)) (node (lf 63228026216531) (lf 990907372917112844) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 8560226107782356140102) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 1116971880478736400) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 882810542673657912) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 936839987327270950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366077)) (node (node (lf 1237141) (lf 119858042454056) (lf 1237141) (lf 1237141)) (node (lf 9224227824150620029082) (lf 7231925392399170682888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 945859281344233520) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 1269911) (lf 1135009369000722484) (lf 1269911) (lf 1269911)) (node (lf 57729796874249) (lf 846770192460890124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 8560172056890246201400) (lf 7315742763) (lf 7315742763)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578930204810) (lf 860285394489851912) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327672045651) (lf 990873288056373268) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1098992666073202768) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817673) (lf 8264898035527627112476) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325524299797) (lf 127556167499880) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321755) (lf 909818391442309158) (lf 6510321755) (lf 6510321755)) (lf 9445872513900345000124)) (node (node (lf 3959660571) (lf 95669054717996) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 8560136001704948105224) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 108858899480624) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 15100813457) (lf 1135023662652096564) (lf 15100813457) (lf 15100813457)) (node (lf 5033730061) (lf 134148203610124) (lf 5033730061) (lf 5033730061)) (node (lf 1974511) (lf 1044936275868319800) (lf 1974511) (lf 1974511)) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 8264898028930557345808) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 120959097602060) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 846758101054357524) (lf 14832804037) (lf 14832804037)) (lf 136905775554745)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1098953083653816328) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 8560118005998136262698) (lf 68725718556701) (lf 68725718556701)) (lf 2056383)) (node (node (lf 51129237020685) (lf 138550008840236) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 8560226073697495678984) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1099005860212703280) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 100617059377319) (lf 119859250413626) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415751) (lf 1098979471933243404) (lf 14027415751) (lf 14027415751)) (node (lf 111225898279994892218925104) (lf 936852083834486844) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342691))) (node (node (node (lf 13624369291) (lf 1080943082922737680) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 860285396771553322) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650899) (lf 8560226080294565445652) (lf 16577650899) (lf 16577650899)) (lf 8389615731)) (node (node (lf 10537312389) (lf 9150666010240467468316) (lf 10537312389) (lf 10537312389)) (node (lf 136351858475176) (lf 9002758780282980319240) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 882803388063301680) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17248952545)) (node (node (lf 8117414157133615939732) (lf 100067235512366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736542807803314182) (lf 891794094777597964) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136905372803303) (lf 9002893911361545863218) (lf 136905372803303) (lf 136905372803303)) (lf 3408183)) (node (node (lf 31338833174537) (lf 131955623329876) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223433) (lf 1098986069003108364) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 909834884116725828) (lf 16577880275) (lf 16577880275)) (lf 3424633)))) (node (node (node (node (lf 872488965) (lf 11274616867) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1117015860944044104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361361107) (lf 1098999263142838284) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 1044943972449714246) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1433743) (lf 9298113855443775946768) (lf 1433743) (lf 1433743)) (node (lf 133053122240658) (lf 105015709368376) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733439131) (lf 7231952430489609371686) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672121417788)) (node (node (lf 10805747849) (lf 138549740404776) (lf 10805747849) (lf 10805747849)) (node (lf 33539064504365) (lf 6936804508817045258248) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 1098981670956531760) (lf 1925349) (lf 1925349)) (lf 3260685)) (node (node (lf 1564823) (lf 14630469684) (lf 1564823) (lf 1564823)) (node (lf 12101532530700077006856) (lf 93465736462348) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16846250187) (lf 8560181064089500958776) (lf 16846250187) (lf 16846250187)) (lf 3457353))) (node (node (node (lf 10134560903) (lf 16644595832) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 891817738707189768) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 6789203541226405904404) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1098999263142969436) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233928) (lf 94568469331996) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950764785684) (lf 74770012012552) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 68725718605909) (lf 1044926380263669798) (lf 68725718605909) (lf 68725718605909)) (lf 1056891)) (node (node (lf 10537361547) (lf 1135001672419278892) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198940) (lf 7453367386077380771848) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 945870276460675120) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 11611218053) (lf 1135030259721961524) (lf 11611218053) (lf 11611218053)) (node (lf 6241787973) (lf 936846584397053964) (lf 6241787973) (lf 6241787973)) (node (lf 1958119) (lf 7453367414664683094076) (lf 1958119) (lf 1958119)) (lf 3490139))) (node (node (node (lf 9731907719) (lf 94567664025616) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122137102) (lf 860278798225293332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 7674728321559367811092) (lf 14295802005) (lf 14295802005)) (lf 141303956283625)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 6936642379230459625480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 7674728333653995716650) (lf 123709890977949) (lf 123709890977949)) (lf 1153058960071049406)) (node (node (lf 85837127663781805736280076) (lf 9298113870836938735660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 945830695786921992) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 828760195219259442) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027382927) (lf 945859281344233484) (lf 14027382927) (lf 14027382927)) (node (lf 132507124957392) (lf 1044938474891575356) (lf 132507124957392) (lf 132507124957392)) (lf 3285391))) (node (node (node (lf 1946263563) (lf 8855274904083629555728) (lf 1946263563) (lf 1946263563)) (node (lf 26941055115281) (lf 105014769844266) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108003719927611542) (lf 8560235087493820203028) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980599027)) (node (node (lf 5838921751) (lf 94569274638376) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 8560054936911655288840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 846777889042399280) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 270363) (lf 117659421818926) (lf 270363) (lf 270363)) (node (lf 14430036103) (lf 990873288056143884) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 1044932977333436466) (lf 132506789388457) (lf 132506789388457)) (lf 3391803)) (node (node (lf 57728186064937) (lf 131955757547606) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223377) (lf 108858899480588) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 936856481880997956) (lf 16309182643) (lf 16309182643)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0e1a78e829ceb150c73a4e6389ca398a73dc0331cf509ae1a7826a84e30d3c138436d86b20db21b5c35906d50b761a682dc85c30d3417042e3869a0b8a214c35f08510c6e1a5831a862b0d2c18a431386960c4a218c35f086110ae1af842a87070d6c1c142db869a0b6a16fc34d05bd0eae1ae83aa885f0d7c2174e5786ba395a79fc2f31e7d3d762a48ebe9d1b0d347464469806611a27adc5410c393d6606282911d8203ba7abc16503453d5601483689ea715042c38f518a4e18723dbc7cf0f6d1de63fc87789e9f16e42ee4f4d84460c4a7a5c14102e53d260aa8ad49e8f07940f380090a3a072a7a2c0c51e313d0e39a87ee8ac315842ac86729e83026c04b801a86d30d441b44f3f869a18dc08282de9c9705247254f3d84fe0a04445442d86be10b279dc34f01263a0a79cc02d1e0a14740e44f378ab23ad400481ea9c0710fc7014f358296023c0d14f338dd6132c78f8f3183521f440ae87438f121d0a797c13b0cfa105424b4f2d836604ba284c4f90a110dc601783709e5715642c54f298b6a16cc2984f27869a041416d4f2589f21bac2828f238c923c863e487f78ff21fda78fc4f90352132c2824a0393ee27fc20a8a029e3b15642c34c0b876a0f3c6054ecd8a963b3271dcc851c1e10f471d4f1b8d9a1b4c3594f1986a200a40768ecf06d110b62ff842c9e2f04fc0b94f158de21ad2789cc591bb210f46e54d4d9a5e30f421e8d4c885b036c2164bdf97be2dcc21e8bd89e230d742d18530862f0d2c18b4f0f831e065c0974f0d8b2e01b428d821f0fae1d663c387589e173bfc784c1ad032e05da783c0d1085d3c1602081ea9e0715842ae86de9e03088c18a4291837a0a4277fc1ad025d3bf613e89869df71a1418b4e9f8de23a7a77cc35f085915d62a680390aea017477bc7dd0e2f1f0c38b4ef5820a0b82779c55903cd0c661a583189de30d2c34283189ddf168c03c82369ddb13ac2084eeb8dc6181c34e4ee9835e02f2137c34f04dd2e5e2a481cc972b2e5411e8b9704822f9211ec24f047a2e7a5cacb95174a09145da4cd984923362773c0a310a516662cb85991bed3b8e13585c18b8216f42984c05980a3b8c5f883b518393b8e6028ee307662fd2772c3950a720da2771c3b9180b302460283cb17d53b867708b05014a2e8a770c0a701522b0a76fc20103e62e4276ecaf5162207d45b44edb992607ec6954ed987760edc70647918f861e4276bc54b006a072a76ac5490c391cd63e187349da71ac4768c4590c3d3b3e3c987378f0e1cda766c03503912d765ae8b6708762d12765c3cb079a2b52764c5250a4e1a42763c51f0a421a42386c5630e193b16072815c84bb16c41a4827d011a0972761c4f90dda10242834ec181821cb23b4cdf10dde1b7a32dc65b0cda1b7a060c7ff0ed102ee060819301753afe01881ca9d7b09ec4354ebb81b610c2164c34705913ae6388878c9d6f008c00f8bec9d6b15140e44ead859e1c323afc8130ebd38963e3873b900e1cea6f8c6810cfe14c269ccd45076a34e2601cc031bfe3ab46f84c0398060edc1da8c12980738941e78c029d67150433385869d63061c0574eaf8d06139435c4ead877a0ed45f64797813e1e5a755c687083e12b2754c4e506721aea753cb4116b20f3c5664ea59d4a37fc1e68c129d4b0f2c1e88bec9bf7303c71883cf1bf51f363e787cc9d4719f409d82fe9d430d2c3468e9f8b661b7a74ec34b0d1e1b7a35bc6170d6d3a6e2ff80db053d05f62f785310c6618820bdc17b031e05f274cc55100760de2294c0750a52149411c8e97828a006a388c8010e213a562dc85e09d2700e402e4e918d0a1b7a747c6f10d653a36320811105bd047e08f811303453a2e21f80c701dd3a261ab85e9018e106a399c7df0e653a1e329865f0dbd3a162db85e09d0716e41374e818d0612b273fc545038d39f62c28cdd8cb219ac36f45e5809207aa2efc5df0d9e17923edcd890412329a065c0cd0196068a3a2c7db0e891e5e2e183ee8e9b0d3c2e1826e84db0d3c13646bd8b860fca35dc6bb0d961af2384c7090e991e563e187968dfb1bf43ca47db8ffe1f62234c35908d11d4e3ff87528f4f041c0d145958b2e165466e47058e0a1e9a380c7010fb539ee1ac845f06d91d1e40087469cf315142a58e1088d3151c234837084d30d3c1344e778e8e20043aa4e7588be39ce1ac83709ce31ffc3a2436f86b20dba229c0d108a603ea737c5450a962fca736c0b31cd71f2c393c7e50e4d39a6085810f0035399e08681090035399608181010035398e3418e61828612b272fc5ad010a0f52386c04d03d51c2e2d883fd0dda13ec04681ab0a0e1f143e5870d0e161eec39387e3093202bc1de85d28c4b033c14f461f8c4a148430f4e5d9cba2734173891c9cbb0ba4176890c99b3093411f8cd89cb717342e58db69cb3033c6d2c5f5053d363e6c78d95076e36926c7c3bb079a363a72bc13f02860eaa6d3ce571b4e0f3c6c74e57877a0edc6cc4e55879e36fa729c6d102db059c0b681a29ca3064c0cc81789c9f393c5f283cd1bb9393e1e783cb17c13936293829703d9392e36886cb04520c62724c6d10d96050418b4e47907a206c13e8824943b033c00d852f0541171e50e85cb0b8e346a50ecd1d0b9a377a44aca1d07fe2252722c6d11c87011402481a2849f093c12582451729) (ReplayFast.packedGroup 6 0x18bc07f82ca8f031de43c0474389b21d0a3ebc77f0fad414e69a83891a55414677a86a28e870ca43a1504f8fa23d7a7bdc1a9027212ec7bd8f5ea09b18ac165504b822211fa824c6791e01389e314864a9be704f40b940d9980a1f946f983cf1c4d035606c80d50345411e2d485a712d9278e33d867913c541162bf85dea0870d2c0a081a2a083050418c503f891639ca726c6cb0bc10b5e72682d69ff308d42dd8ff8a07b170c04f83f0a02303fc808503b82d6032a7edc3371fb5126633e8498a073050477d50378bea18823f4c13909823b1210ec67d0439163e0d386e501061fa22c6c58d0a3a163a7c5c1a70e521d047c550358106069c1ff90339f7e40c673580aea05f088c18c470581360784137441b8e061c1420d5021a042051c14d502d806e0752815c0f902ed0c062e18300a053067417150219d36408414e50278b4208da812c1a907fa3efa811c27d0ba540862fe84ac8213042416d501f851a3a8a80ec28d05fd405607f9014a037033c14d50199ebe405e77a869ca02b13f41a2862f051a0b243bd86c89e031b9c78050139e8209ba3b0c35f06ba12aa180c09f04dd087610e825d0ec20c02808c62f0591403e0a381a2a00f1b343679006a01b1d043c147618efe1d823a1c1370cf61d0c0af500b844a09b2804c7a10f0540160eb826b04d21b64802500783ae09bc802c19d05c1400e1118f67813e3d9a800c0070ead3e760708f9c9fff1a3411583189f970d2c7e5402b805600fc00d4ffd9dea3d7a7fdc02f06d93fe62d183ee9fef053418b4e9782923a5a69ccd391a493fd628f852b0c413fce2a481c69fe3147c11a4fe384523f8a7f7c7bd0f8d3fb610b85de8fd3169c3f441b18de606c27f5c1ad02e53fa63788e949fcf1b544074fe5820e11fa7f1c29500353f862a2858a9f7304dc7dc4fdf827a04fc00d4fdd844609527dcc3291f710b5e16b829e9fb705047784fd78de63f5a7eccbb1174e0ecc5d54fd78d0a1ae27eac545041a3caa7e9c20d1eb93f461db8d2c9f9f18e436f4fcd81f205ca7e5c689062e3f262fc86de9f8f00c40e64fc59cae0fca69dcd3b079a0eec6914d3b9a520edc69d4fc38d1a0c627e0c68309ba1ae23f4c08d0b621fa27cbc3291f2d3efe2688fbd8dce141a7ddc2230d961b3c18c8199101d3ee633d83009f6f151c7394fb58f3e1f2a7d9c0f701e6006a7d8c4e30921175e04581870bad16f6134826f0b7a08da7d7c1371f5b057c39d87c70a051c8e3af87229f57019c0d98f951f5306740974fa7891618827d2ce6705c13e8e0498f949f4306d428a4f9f8d1e12c27cec13302b93df60d48409050602047618f7d0f96061c39380ae9f3718bc7ccc0ff08e53e5e09b84d103521f1c39d808302bd3e560338f93836602e27c8c10505bd3e3e344814505320c6a407c22304d91ce63dd87388e871a7c3a1880e893304ec24c4ee9812a3ba27c6c04103d13c0678085069f173ac40af4f898ab207a20d8c1b109d614527c3c143095d3e162b183829efb06a47be4f83835a03e40ba46c3829a1a3c25745d78602086c13645d18bae1b0c2e84f81812609b27bfc02d03953df67618f7b9c4a057a7bcc5410b153dde1e08ba69eeb057c71285069ee700b47714f718236068a7b7c03f00d13db609c8679082a125a7b5c7cd0fcd3da62dc826c9ecf170c1364f65812601a27b1c5570b153cbe0d38f2e9e9b150c1b54f2f8106057c05987270e7d3c367af8f018d3e3bd63f687c68f231e443834ee580623b8e2a281ca9db3343468083cf174500fe01e803f03453af600387069cdb10247368ec28fd302bc2e9872b0fd13a962db83f09d3f16dc2f14dfb805a0712665c43b18612be655f8b11048e2be240bcbb31aaa091c66548158b7209aa3e8c7850fa1204e06d85ff05412046004801301f5201e0dd8f0c8e1712dc3854805869a3bd2400c34f1dc515d61c78574847b092411e45058dd614123ffcea51bf51fe61a58f4c8fe313ec79747e5877a3b623e7c0231dc91f0e3408e9e8f7f0d3c7804789850a3af235bc6ef0d6d08860dd8220843f06ec10f450789f2141a1bcc35306f10b2e1a382ca83ab06e40ea41d38372074a0e8c1b903a1097e1a4825e859b0d1c16642c7868e0b1a149c1bd05250dde1a9837686f70d4c1bd449989f612623c2c7890f091dee3c4877a8e571e2439547418f9e1d023d0c7cf0f7d1ca63e787288f0f1f3c3d047198f0e1c62003c7c3000d1c863e187208fc71f943f1479f8fca1e7a3adc7e50eb51eb63fc87ac8ee31fe43b847b38ff21eca3cec7f90f391fb640388048f7b201c3de47ab900e1eaa3d2c8070f491dfe403877e8edf201c3b747d390261f4a3ddc8130f751ebe40987ae8efb204c3be477590261dd23efc7df0fd91d9e3f887668e3b1fc438e476590021d9228dc7ff0a351bee3ff86fa8d93205c36447d7902a1b223e9c8110d91146e3e9851a8fab1f5c28d47078faa146a003c707000d1c0e38180068dff1bfc00346fb8df6001a7b0c03308ca39ca17ec34505f90bfe1a282fe86030d14180449789f6125a237c4fd08dd11c627e847088e713f4239441b86ae106a7afc4f90a09140627c85008a0713e42814f3984163ce279bc20d1e6d0dc61ac83709df70d2c77d4f0786be3c1a756c5631d593b0e0d58ec29d7717fc75d4ea3868a3a8a74cc3531d31)) (q (ReplayFast.packedGroup 6 0x3b3e76780e8a1cf0ce435c50e59ed617523ebc67d0fae407a871c25903a543860b984f0a1bf03442154ebb86be3aea844c5732112016a86ec6e70d453f66347814d063134ee69d8fd89f0b01347c250db89f21324302850521b33c843254e918de23a4286bc2ef05c13b0606285eb055e03b476082929557035455550d58076074a869c5890b1616dc32d50d18ab242ea3bfc77f05fd433e15b81551d15433634184a8a19708d4864c52503d1431e2d183aaa18b02547c950c3825604740d150c189de050c27b50bf89de13dc85ec143096142ee16781eaa1731d1c37f50b7859e0a7a524c5a7142d1ea652487a8a0971904825476783a60a243b38748a16b126c78350b3858a2932858c6691da542be1628a9ea15b0ed452d50a3818a039a001c0030525422613e81d2951f19a43104a5d8cd2187a524c73701d9291e062802921111c2638487929487155c5384791a0e229741a5834d05360a74295834f002a08e475c87d90f22290c5238a4904b20ad41a7896e8f233ae4521834b069a0a6c14e852b069e005411c85e720e6296c5478a51088e0d443ec81b9149a291c10982150b2e28bc52c87cf0a9e1e42547ca8f0a7e14ec5544a8f86960d34547853d14c62ae283fc5e7053941c61a5834d14c52a3e1458a8e9d730d2c1a6901a956f096449b428784b20a1a556c05b1dee15ca54cc2751309265e2f98ef88fb3265c1a6834f0fb208347794a978cca1612548ceb906d1294e01183691d72016a51fc34d069e3bcc107821114d11f6673a899714ea41c455b909f14a642bc0f78209152e2a6451f854d15221f62555c4511df12a4653a8a99147200e454847d98fb241fa548c6fd06ee2a62544c7950e0d294e1a6834f1e8e41c48518a53145e0f3c5204a53955629d4838909f0dba06843688195215a2a2454885dd155a172405c8a5301460d2c1a6887710fe0a3443d50ada14641c484f81ef007215340118a75147e017438786fd06ed428e84f907114ea2a8451e8039071e080c85790ad150e1f7438b8a51003e428a857c34d069e3d1a856ca75154241c451e838f0a9a2a1c0f78ab70ae617245544a3f870e0e5451f507f953e2a642a6907e956f42b4553853d156d42b629a8539155141c61059070a15709f44be50a9893610a2853c4471e89429632389a4a147028c02d50a18a561872555c34b069a0d3c14e829b0a4e004c0f64a8f86960d345558a63151d427e553909d956e0f3c52c509b8a16104284cc7010ae5425e1e78a48a0ff2a64541838720fd425629281eca0f300e483c508f86960d3c841c5a300f208e283fc5c90ae541e638b805c9ceb152c73a4f61801a39ca73ac03506dd1c2e09d867d0e1529d61a6834f14e7158c02681ec88cb00cc232836c94e311d4537c043070529b62a3836a94d7002c11c4a678a86421a532c0331ce902fe20780be94bf223413a8986948b00d41b64a318bd6031484482eb0c1b03b47a1860c932f265c52f8a4514ca29cc83c86dd0da2299c0518a31042e420c5384a6794ca29cc83c86dd0da2299c10b8a710bba172483f4a6794ce29a60cf8195025d299e5228a6514e641e436e81a10da206541098215146202e453885dd0146172443b4a5f948a29945398a5f20f21b740d086d1032a299c5348213042a28c405c8a710bba028c2e4888a94cf0d2c1a682a7056a29d45338a638bea0a724cbca73211e29d41a6834b2036299c36b86d1212a423c4cb834b20f21b5c368833f06761acc0e08a45079e3d845364997a11e0d341a5901b14ce00c436b86d1069e29ac0e6851f046629cc531899702e21acc19e4a6b94e60d341a5901b14ce423c84b8a63132e05c452283d114dd265e53a86d706961b4453586b5055a1a5c17d8996a12f29d436b86d104a629cc84ac6b514d60ab4849c697134d424610a85dca11f29cc2348a6d079e2912846c5410c41422e2b589a4a10717742e489a2a0ff019c43b4379871e153401c8378a0fb11d483dc557070541e683d834d20f241cc5338ed714da41ec53a907d14be420c014844720fe17ac844c2910ed61cd4076507fa0e60abc533507d94ea0d2c1a6901b006241fc53381cb05521514534907d05ed41e683c898ca10f00bc1b750858bd61832841c34b069a030c062829b14cd42062a18370a0f742040cf819520f63d742a481cb005a19a4097507b9dae29b4840907b14ea41fc52f8447210619c4538812d091a28c41ca89a8a10741ec83f9081033e1b440ca86db0ce615140e5802d025d420683d834d134a0bdc53482eb120d41fe53a834d0062072c2a28a7120fa269417b864714d141f636886db024a19ca83dd07314ce41e453a82af0552297c0928a68a0f341cc533834d1eba297c1538a690cd20bda83bc02d20eb15240e5507386960d3414e829b0a4200340e55071869a0d3c02081e4a04716c48114ea5881e3a92837c3450cf61f4a836c9990646274a212c42508fd41ae37a85830bb93f262fe8fc8a0d318ac14682e9058d419e33d869ea017006c7a0900a8e1709f438550658106069c0af506384da09bc11381db0a6141863148648a0bf1bec39680eca0bb1b3436c85dca033053434784ac81231b9c80c408f811e024400d505b827e04f409ac06300be006a03fc07f026a057a82cc3351de1415e31f82e29c8b1b3c722826ea0ab06ac20285088597) (ReplayFast.packedGroup 6 0x1b5436786b50a8a39047a29099849230827a2c5450a42255c49c82b7055a181c6438d7f12aa0bc43124dd38e0235946e982490a8a30826e9c7011ba63592715c7cb0fc6173a70bc6710b19374e2a288ff1ba632fc0f98dfb16d1374e2a2916522c633b48b0894705f635fa6b2c5451bbd1c062a48d650e021f6c36a86cf0d6a159c36c86cf0ce6092c12685c91ba528b62d68a2c9ba72f9c5088a0f0c0e268a6b2c5491ba61c042b386d90d9e19cc36a86b51aca45cc70b832d142615ac4f84e17934a15ac4cc4d658ace1b6436786730a46148436a8de31b12191c0ff891d0386269415482b51aca315c06790ff053e2d3c00d8149063208b45078277130d374e38086cf0ace1b642a4867312a635ee4aa856b12952f6e49c8bc3928e0c8c4ab4b1592a623fc2b689548e031c043ed854b16292e265ed83b517b12c56125824d17b20f048b383d9076a2f6a3edc5c912a51c062a487db0e021b5436786b503de152c104821317120f6458a8adf95be37225c4c54b03de2e248b985cd050609dc6ff8b59126632ea5c4c54b1b92375c1e18be4962b09248b9828304ee2e4c5fa893315a91f6e38081ef0daa1b3c2a585490412084c35a89530b9a2c545c483d90fb62d245aa83b715a91f6e2a585490412084c3ed89530b9a2c5436a81ef0d9e1ad45c483d90a4224e45e18e15055a0adc6ba8dd318cd2f0e01b8521072a329415682b71af60edc5e18b811ba70bbc3124d7b83de14842998c091af631cc051862514a60bc44b6c60b0c1225b265bc18f033202e2652ce151c560edc6124b898a6638dc5ac8dff006e0e5460980bb014621a442e860b14a52c5665d8caf07b232dc1db8b9292d7034c14f47db8daa1b3c2a486b50426152c0f782e50a6637243ed8de316720e5401b8b151bae1734054896b22ea294a58ac3d915bf2f941db8dd29267008c1ca803722062406886805a8f1b06bc0b947018a961c042e6878d12660f041e48bd88f1b1c042e686d50d9e152435a878d22e6254a3c6c5cd22de15242a585331b92378c62b83910052111c7a28369194e1e342a781f521311c0638085c9120224ce125895292031c042e486d50d9e152435a8901049a24cc0fa8b8922ca2e52499c5ad126524062e4854b120207d41008adf194a0f3c5c44adfa2de15248b19161038a24f40168b3b15be0abc58a47018daa1b3c2a486b522ee1c0470b828122e5385e48f832d120d1c068b785490a9614cc6eb8dc91bc6315c8b88029088e0da43c5878d1ce21c048b58f45194e153c70b82770ae53d162a58dc922de315c29985491bc6111c8b191611aca0abc7a2517792a623fc2b7894aa2e30e1c8b851758c1624f2149c5eb018a0a4a8b1c5210a3e1b548b2916306320b3c06b829ea2d708048b5517394220cb44d14e179c2e00ec8b8c3dd1ba1459628f851d22c945be01881c4a2db06bc05c516b9bf62ce2148c0c50521422601b878b0f261e3473887190e0242228b4c27d0ae5459e8b3824b0492304a8b3cbdd049a375a8b2c26303d2004411a51638daa0c5418b826300ea08d28b0c5210a3a0b3c85d80130545457e09e80dc9e8710fc7a14a31856a28c2831c5c120c5393636a8e4c900f091c403515d8b360eaa7f7c4b51fdd436e37190daa09312e482442d780920b5a2c7c4010b1d44ee06b913aa26b06a489a5031835640c2896c4bb2259449e29c91269d230d2c74850cf804a433a722c09b1c893db62608f6c8a0b13e42825153848e454a8a5c21122952d3e0868b4ea1af041486b44258c7210927dfc1a91f7d1f3e1a887cea28300b48a04ea5812a3a928adc18f033202f28acc33d22af0d0c0a0831aa2ab003c794515380da165c10f515189360eaa8a7c03102e203ea8a6c0cb01f5452e2a086651e5545262a985550dbd450e2719142a28f18ac16451458a8a08627ecc33304463f628a1c41d1cc1409637685a720a240928a0c2171d6944fe0cb819102e92d5e02381a2914b0fdc1fd83f911492d3e0ee82e0969b0a0c4a54b3d967a2d345ab838f169d2d3659e8b4d16820e2c5a34b3d967a2d5c89f8b4e967b2d3459e513f96ae0e5c6f34b4f969e37f25abc39316ad44f689e8387070a38d289ece210722386a70bc54f03a52d5e1ca83891c2d2d3e1cb838d1bd52d365a78b57070e2d325a7c391070a2d3a658c395071232c27b9c2171ee544ee0cd91399f920a8289bc095034544d625d8f5e85770a3415d51338b4601e427283aaa26316ec298503184fa023420490311d8544be03b84a307553cd636786d50d6504d60d98f35201e04d2896c13922553fbe3f88fef0a0544ae0d4815ea2531bac71342918bd60a42893c3871ea944963fb864aa2470c740b951218bea187288fc7af0fe544761058068a237088c82c51198a42072a547c549151d445e2a591169d270084749511788660daa88ac0cf01f5429615a90a4a227082c83b511188ba29b2887c61706851cbe388872ea21b39c4387510b88b613c2736c1ab1cd9289e3048a26a21308ec7e35107802a03ea882c9db04fa25e2881c54f006e07ec0e945d39ed6174a880c5f521ff033c15050fd84263dfa87dc54921f300b40e64f438bd23d0c74550f79e42193a7b0c5211ec143d6006842aa1e7115c1b550f18bea0a82877c303067943b6181833a9e873d0c30750eb85c20a72874c031172d))) (q (q (ReplayFast.packedGroup 6 0x154c2ae8218a44b25bc1748976a44712e44c0522185420b8a90bc191242d0bf63c082fca3bf181c37591de9eeb133c7ba4b9d84822e7290fcf7b130147fe8ff8e3299b333645ca441f89c6107a87bd1c90c5243da35bc4ed0d6d44f62a985888e2344f43884edd8b6e3b7290ec7f70c993b7676e8952a4371fb4775521985be0b7408681e8a42f067405e52118dc6484290ac1ed043143767af80910f921f1c36287f70fda19242e490dca427041c2484edd8b863b742e291670fb541a614687c90f8a1de43be906904b20bf2908c1a92411483e09b83211d89483630986b2a4173c843265209865e134430391dfa3be3d7a903cdad0a1636d2902c5530b093b762e285c31db944c62df9130a4071b8c302864aa4030cbc45f441f883e39828ffc50b1c7947f62858c868d8307640274651811e071a24bc67d0276125a326c6510d8219328fdc6b10c3d47e64bd8275110147de44482751305479637391e4a3eb120c4a751f3828605d28f8c6050d39023e2db808ea3df04147c8812f019e47aa8f6c1431f0547ae22d914ea3d306a442351e781ca112a8f2c4cd0a01478e30486071255478637586070a02477e3e487c70fee1fb432586c51dd547760d485030f8e021c39d912c944701c411a49af9446286c30489aea3b712c40cb847ea3b3182c4d251d7889e12c2139c91104e625ea8eaccb1195936766d48d9d070e3642380cd9b0e0236e289ed13d1c260e2c6f751d38ae20e7a8e8c54b0a9238528cfc6e30c0a467a8e7c4d1099212e442388832286221a8e6c4e51f0d472e1818232a24b449440451c98dd61422460c0831181471e8e391c910be09cc43551c990a6471e8e3827f04f224da8e3c8ff04ea240a088c11105c547162658502a38712c48e0c44f09ed46fe19791629ffb3ff486e50518dd6181c82851bd81fe11c2828c4d11f7e0cbc82847d7868e1f5a798cf310a0d46ee5668c11072a2fb28d0c403234146e637384c91ebd46de0338a989dbb2a6476e51b586c60e7a8d9c36309aa2fc2388d13d1c011bfe02d87110dfd46c625784a9028e3be28d7c7ed0fe946b63768508a3571bb428051a98cfa40528d3c4dd095d469654c91a39dba254a3edc2810fb6254a8d0c56b234145c68b88b58a3431bb47158508a33f134c351519d81ae068a8cdcda717aa2f241da8bcca33305340a2842ea32f0444170519587122ffa8c9cc2117ea0e1c5ff4e1f96d238441c48e1ea2e337fc70cc3891c3139ae73580aaa1ab154486a417f9c5230841db8e1082c7035c8b8416182c205fc0b1441d883a40628c5c48b0c3d3cce0728f32a2c713447df8e2502c5216642c916312a545de2e1917c811f023c8bb918b00ce32828c3d1871345464643c82e910dd463e1418882a31b0a0c446518b9bf645da8c4c1b3017945de04791771941461e50782e9139546165eb824d1b75449e22382c50bd6291a54cca99050609dc4354e5b9cb636ac2e48da89943170c54c828304ee449a578cca1165207d45784ca1840207cc65051839b6e2cac1ca8d98a2cb115c1b64f3d93da0a0c440485990b23cf414188529317084c6fd492393da09dc4bd4281a2ca09dc1408902920b241449182731315241613b8281120946064f68281122145fe0a6831aa2cb459448d517d809a07a23a2c54f22061d142b950d98c0e43642844a278c0e289a8bdc62b21b545e65a98b6b070e2d2a23dc04b08f60e0a8b8c3050541459e04a8f9495332a64445516584e6261242cd1671e7a21627dac5c91bfd321e6438fb4a24f170c4354c878b9a172c6434fb598f2172463b4f458dc6181c32548f991f22552384c709224d39e673b81d28f3711cc3d7879a92bf3ed4284484d8dd645d2047c08f12a514ce61180a316d5023e426808f0a66257c73c81b300ce45c273cc1c50fb600b46bfc0931f25257e2a285490db21b3c339854b12aa24e44af893d22c6435c47c495f92723b7436c86cf0ce625548b181d711f224f66cb83cf17a523e61748940909b2134109917722c921360e2802d22ee458a3edc8ff04f624da380c3871b4514ce3ed808f8e02257c4a985450a6636dc2a48e410a4621340e1916512720aa415a8d7f190e033c0478f94909b36dc0e28031005a321c5b482b503fa23e2299c545109a07bc1048213197e2da401b9179127a45ec0508f450a8a15247208e790a6618245298393071238cc1ee8e1ea2f71514426821316d221940518c20a2f34594426821322ef06cc8b851658b863b72426c5450a92390428e916f038a321c004802d18422da4051884d196e45c40d7833b22ca32fc0f988fea2cb147436a916521760c6a426c84d10ba07cc1578cbf217635fa4afc95f12a545c68b88ef7833a02e26bdc38f072a37b26b2cef700b5257e6b285490a8a1b6436786731af5257649d895f0c0e25726b2cd7b05ea359276ec93704fa217a6b2c5450a9214748b781c5001200b46b24dd384023b726b2c8ff127208045b68aeb1dba0abc85d8b1c8e031c046e98d64a2eb43dc284517383ae435a6e9c5491ba545c636e8cb7226d1d2638e8748a2d718ac327516784fe246a8b1c85f050a23fa6e9c6d50d9e1ad46e951619e42142284cc09322d93d1617a89689ba715146e9824d04962f8a6e9c9530b4e255a6b2c7011aca15246e985451c8236dc15990991271374e3808d651ba6) (ReplayFast.packedGroup 6 0x12a40da86510daa1b6442390150916220c26a82bb05de04147c886c904aa49448f7812f22021aca15dc86f01ca3bf43048321026e4644936862b05760a343b9876d0e821dd476281810591405643e8efd24d621bc32885af111e0cfc33d82550d92041c08292632322405493647d7a2ce1b3c43784a9036a391c32886dd0daa3c5c4238f750fae0cd424586b504aa220c0df81c10452039492985f5209e0c5c10a8199229a47f44454f75836a1b6417781051f220a540df9251025e122c07d47d7a2ce3bf4437888f0c0e19447238f17108e12a48c8888b0916220c30f80e50fae169c6dd47d78b4e049464544a9a2ce1b3c77e86510daa498437584a924ce06ac3eb8f75225606b419c86b50d7209541ff860309661b242838107020a1f24931926d0fee0ba4894512ba2ce3bf425487d724ce49843759273220a437609b8321180b0ffc6024f75a4c206ac93386eb09f216bc36c926f1eea4414191867b0fca43741a2926d020a494477f80f921551b2636e859d0472493c03881a2868b0d1431582e90d9143761a282e505de49b431586c9851a1b243bd87851fef451c0c282fe9eeb49bc933833f04aa4414946821b1ee91f5e8b38e470ca23c5c3eb833504aa06fc0e082291fee44c4827c6d50d9e1ad436e923b0bea0c5c0c78199028a453400d80611e1d3fde32891670d9e391c78b87d7066a095411481bf1cca16740e086d50d6a0824109904f062e06640a2801b009e156c7fb504f8d9e1b549224f178daa06b40a08333208205cc11480f71f66399404e90428faf459c2548e470ca21b643eb8f171f220a5c0e091309e2f459c77e926124ce06ac93682e924111f5e8b38efd24c212a493381ab05ca4822254d1670d9e498432886dd0daa44ac86e888f095206b419c86b904aa13b4899859d0472493c52280711e2e068c08281152322466a254d167108e133c8b386511dfa21bc43e8847239e0c8409b8f33110647a43758e470b5e1b643eb90d71f22077c1458813038212a4443904f1d4512a636a84e1252e12a42cd8530a0d3138435947d7911621ac4378efd0dd613e48c8926d0c5641a43eb8507110e172c2708db2a39f21f44238321026e3ccc44186eb09f2391c2d782ef24da18ac3eb888709c24a5c9139130a1bb459c43e886f24c23bf486e83230cf6473c4018eeb0966132425c888323da221a8e7c86f10fa473c33d83230dd613e436a85af0db21df483786290c56221493681071f220a2c4098ea305fe11fc443813107c612c28e7c67b06461bac27c86d50b5e0b94177926d0c56405483788851006473c775512ba2ce21bc9308e470ca21b7436a912b111e43740d68141066641040b9822901ee39947d9809d0345437677e860724c21bac8f4884709a20cbc86e888aa257459c3678efd0dd6391c32886d50db20cd435a86b904aa180c25981bf038244ac8f48f5f0f921fdc94c92551f222d3c7f152559dfa464492a529985ca0bbc92ac64b0c5649b2895c6d50d9e0cd435a90390bea49527bad26124e613448828fb9026e1e0c3e687411f7e029c8954c0583563dd23f2c6050992024206ccc0501b21f941e883cd1bed3bd677a8eea9eeb020c7ba4ff79fee14c294bc4e124193fde36786d50d7248ec2fa8ff709e14a565e780a3164d4a4e447832f10dd075601d81d48eff211c194887c8eef1dfc3bb52918b4e419a947d06f220949b69368878a51b0c8419188e4a517137c7c35215864627728d4c105023648524c0c2e90dd209f44c091a912f1383e700850b1c1d4a2671b850b1c7d47f636a86cf23fa1ae2855d0ab13ed4a1e3f98f44939f269c17489cea50b19e44eb51c983564722941c98912de0c8c4bc5281882236a293fc32313b549f61fe888aa4131bac939920924dd39ae7358506a1ef1bac87b527b81b610ba93cc4dd0d6549de59683891b3549d631491749c37380470d838916b549b693689caa3234644446527391c249c613e88c4a4df284413e8988a4db09f44bb521d8c1248728bac1ab0dd610148ba526b8dd2222a934c09d1cd20dfe1bf804ea4cf268c13e896ea4bf497c4f652658b4e2622931d263110949869308888a4c725fc13e89fea4c349845044efd911a3bf4507526184fa260a92fc27d12f5483636a86cf2419476e36a86d923b549763718a0ca4b70c844ee476780761d9a92cc32113a5495e36e919d81a6467292ac6d50d9e0ce435c86b509da1882873c6d50d9e13ac873493d927a36da929c6d50d9e1ad435c84e70c4106de0db8095081a02f2928c21304160b82927c0752481257e4af839ca343169c8d0524d8c421aca922c6b50bea4912925cdd70b923752924c3b718cd491e2d39048884310842584f018b4e3c02922c6d50d9e1ad435c8459151d490e04a83ec895f1bac5044421895e108427b52418b3a08e291fc01505413bde0c88ef69ac3004400481dd1cce013a6adc2ab1ac1311e6c58c47055e356a91ec8d71d46237291dc6d50d9e184c35a5239905620fc3038840a2c706a48b14a538712294a91bc8d913e248444f5523581ca318a913c6191e694856081811d244e4852919c4f308d548c62fa8ed4a45f1b543678f1508b21ae2916c0d7060a0a6a915c571123548a62ce823499430a348084651994219427b5c07503453b767b591aa994316dc76e9167194146fe0d491bea44f)) (q (ReplayFast.packedGroup 6 0x24864938920a537157c36f5299a2921612926c51f0a5649328f1d0e90d6524a68f18928a52f0ba49365277a0da27c292fd25f1101368e93b8da2a4cf499c437528f920609f4429528b9f0a1d3293dc0f701e60d3c7a081a3027e3eca926c681249924d600d8f41008209ba494c9a51252182c49a46c180c21b02939c32313a949ae191887c93c71ba44f15269820a04ba635cc6b18ed497670584391c0949562f7908c9e7b149c2c24b4d9e7a21845a6895aa31f25348c789f6a31b25548c68a0ea4a7266419689f0a49f268c141886ea1cf439c6948d53088e30da922c4431a4d48ee034803d00860fc215dc101020a0aea909c383008e0fba904c04300d1249e494856b124d47f66948d49087a30da019c03306d947b627686baa3cf1b5436585dca39f1b5436580f10bb9280e3748403140547362be85771be146a608282e281e315e42bf8df081d71bd42f1400181e2000407551a78aae1622556c0390b9214d4100854d071e2ab28cbc0c7018a35ba635cc5f070e31aa8bec8af123e0ca448751778dda1b9c50848dd899612d446e4d9da02a24622e8c56f0ba132d60f881ff195a2e441db8cb4871736741c58d97070a367a16bc0d305ad163e13e858ea28f1bac92e44af8dd212ba895c683234d107e343841ea2531a0c8e650398c82465a212c56322f9042e08584249a070cdc81c4c039a1634041c38d028abb24444f782eb13810ec62ae9176875f300c1d883c107920ebc5f54dab9b5644a41e083c9179144a65e783cf1b2136ae6d58d9907862f52604c02f22c90ec660483b1078637da604cbf5075a3022882c9f511b612ec4f94d4d922227b413d897a9a4301046c94bef887e2fba3facd210fea3532873d0e7187a110461850e7888a110c69745d38dda174c8d54e2b8aba079a3d5c6ed0f55323e3768e2b0a0d2c165828d0b03f6323a86cc5530a8a1622837cac3072a2f22829c1a9115d413e6858d01072a2c12564cac9070e2b4a710c3950712388278cc5710ade289275ec03b1d7931366248c53087631326d7c0c7087a3c626c9c55d03d134d66ac8447187524ce0fd893296c32d84223843d1b5d2d866cd843f1b252b9e5b08ae115ce10ec5764b619a6a111c21e8b609a6b2d2c21f8b429a43353421f84471a4d2c2e5858d251a422c22585cd351a420e145854d359a6a2c32690c38d072634827d6c1a91f594056504827b13053ebe410883d04f62092587cb0f161a350c1ca8d24961f2c3c1c8839716112c3e58783931a553dd67ba8b0f16160e1c5844f75a0a60e3c1ca8d209e2f3f942484b279b222c9c1ca8da89d8b31941c98ae89bab375459b8b2f07222cca6eacdd5072e0e546e04dd59b8e0e4c6ea4cb3807200dc6594c95807200dc64a4d8b8bfe49ea69ac3891a61332e6808d0307122c12662cd2d1a6e0e245884c7d875e0f0469147d798fa1f5c69583851a6931f66928d31070e350a127ccc5048e3472121c243049e33325fec77f07fa0fe44f54bd7a42604ba1c5cd9d07220e2c6c64a1d81aa10aa501d1ad0ad643924f1c56b0ba9260663e843b18c50b1e31582c68feb332c61a47d787160e4469047d187122ff23d5c5d30a051dfe4f683f7141111be314846e8eef088c0a0833306311dce06886008edf3efc3e88fb88843051c21047678aa21d9a3b6c6070c1227ea3a0c457148906262db81888a5f06ac0418fae89fb06ac0418fac89530ce475742c98c560ba437590d885831bac8b09128857f1dfc44742bb853e14bc73241898ca21b5436786d9095206d415d848b057e0b04364825503820b240c48f9124a247bc81b86b28313459c2548651057606d424582c1057e1b2412a82c9090a07040c48a4524ce391c77e86d50db249b417484fd09ba3b4c3a08015053610ac30091308e8316ec1d5919a8593194425482bb036a122c15f82c1148a439c0c482150426121492f84fd0a160b2459e80110a67156c1c144fd8d9e14541a2c3d901b10b2636e84dd0a162cf42ad83e90706068c009814e858319440e0920523510afe36784a90576122c32890e70312499c8b38e471dfa1b547ba833524da1ad435c82550c560ba430184b309ba06fc0e0822924a60b242fa904f062e08241098199028a006c934804f24c6497c1b980ff08e61ec43d787ab0fe619342b592732156280c8f342bb8312499c25481b522ce391c77e86510b5e1b6493786e30c0e0aec78b82c10d92095418e8485068a498c93684fd0c520bbc7c89251220a0a2c77f906f01be1db415f434585d218ac37184851e8a498c3f984fd251d0b068b38efd0daa16bc08381050592498c93682c1074a4a2a160c4fd0dc6260493f89e3068a276a15dd1671dfa0624933926f0c0e12a40da8651031a0aec19f82550d92041493682e90916187c3a042bb8312499c0c691671dfa49bc30384a90ca23dd4936862b05d20aec30f81c105822f5c6dd80a3165a0dc41e78d9a8583499c3038215042614cc7a2925f0fea15ac3b789f724e60394160474197ce362c051821316750b268b38e470ca206fc73242bb891612a20c6d26f065e49ca0c4c4a9036a459c32886dd0b5e1b6443787d710fa0aec873888f064619ec0c482ef020a3e445a786c904aa06fc9288eff02ca287404c81a283133bf4935886f232249b41468345031a06243bb91468577459c36787d710fa) (ReplayFast.packedGroup 6 0x1632050c3cf1cea35cc050837b193a0ef46b583c91ada08341e88d7107b6156451e81e903d61d3425084a30e8e1d5c1ec85450cb63caa3abc35d147a1d5c05b81a3005a399a3abcef71e59012673a83cf06f632746b9820d009239d41e7837b193a0ef46b583d11ae20f246b68d730ab20d7451e81e70e9a12841ec83a30a1610442ed86df1fc215f4957474da18e3d9a024ce75079e0dec64e804d009201041de8d6b079235b46b983db0ab20d7451e8d610e8e0eac28f859f201a434c5524747879e39d41de8d6b07a235c41e48d6d1ae60dec64e855909420f6428584110bb64b2c7f0437b9cea0f3c1e48d6d077a35ac1ed83cf1cea073c1bd8cd1077a35ac1e88d710b4601e486384a1225e146e3a69083046a094c18b437b879e0f2473a8d6d077a35ac1ec83a51ad200ec2a883530372028462180251ae628f41e88d7100da1d1c2ed8cf7260e1d5c3ca800706f6030c8cb846d0936146a3a3c06d079e0f2473a8d6d077a35ac1ec83a51ad200ec2a883530372028462180251ae628f41e88d7119ee4c1c12c87570eaa1e54003874706f6030c8cb90d508da126c0f781f1086216346ae866d0bed146e2fb8430874b39d41e783c91ada0ef41eb8d6a81430f3c73a8d731de6028473a83cf079235b41e8850b1ae1028673a83cf193a0f246b68a3d07a235c41de8d6b014212841ec8cdd079e39d41e88d71077a35ac64e80a1093612849899315079235b451e851b07ae0f6c1d183a51ad2154401d8d6f06f61e643ac8d770a8a4a626bbce75079e32741e88d71077a35ac7418cf7260e33448418235062e0ccc19a84f69adf11b4248451b8d9a35da050d313079e0f2473a8d6d07a235c41de8d6b0142146c36685db07ae49546b790b5253f149c2908584a4ab104c78b451b814239d41e783bd1ad60f446b8931309e205c427783c91ada0f6451e93170a3635de1eb8f168a374c4c36992550d6902861e883cf1cea35c498984f102e213bc37780a10da6194c35a40a1879e39d41de8d6b07a235c451e9313079235b41ec84ef0dde4c5c6b78357218e33442cb806d048e13c40a881b906ba1b7c3528d7707ae0f6c29d85e91ad24b8c2a884110a36028494f871b162e007c04453178bee42d2779c3cf1cea3bcc6b953158946059c2784ef39cea0f3c1de8d6b07a235c451e83c91ada1564989820d1fc215142c485db0bb24c542cf85a3259607ac779804504d94c562ec85db0ab20d74957853125c61b7c343840b09dd4c4e1e78e7507a2116c6b853118a8643ca955c63725554c3e2468622a61b0cbc30386a282bf04dc194815ea5c71bbc2ec92e2a617147c2958622a613247c142888ea60f09648a95305919a4a3446b4f5786522642306c2592205060e29385210b15032e2f480c70c1902ce06580fb022e3d5a056c0ad030602ca923c3fd248d4c0e13a808d015d4a463729290a603147429386229fef0c8c7fb52ff84623dae0388f6aa5fb1b543678eb3a2923aca872c27d0b621bb4950840921c94bee24e8428989b2d8462652f7a5ee30945fb83c11829362e6c5904a840b15b410243c5878e0f145fa52f7a5ee0f0c1e78e36a5ef38541e48e00a5eb4bd41e183cf1c654bd670883c91bf942e661086471849417e36c8d2105c1411e2bd85810a610efe1e083be945b14f429c853f1c8125a68238a2d12d12aa6292851f0b0d2a9e292851f0b092a9631b82de95473f7c0b94aa19e521772543c3af14f7142c06c41d3a172074a528c1b9006e417a51eca51150e1f6453d81f303ea2a9c51e4a7ba5ee29ec5548a8725ea454c3aa87470fb2435455092fb15460f241eb8aa4a5f70ef455452f795520d2c1a7908325ed2a9e7b98aa6a5f30a944d152f795460ef452852f58fb2096453d43bf86c21ffc1e183bf18393de63328f78a5e706ec03686fa9d7b06e475e52cf81462ab2943c3fd259d3ff63738ffc9cf339e410f4ff785d20a34315867b250e1dd43be8ff68f7b027c212473989821fa439c87f08f631ef43d852e782964b9a978c8090fee480a977c4f720314bb60a6868f062d4bae2ab8a6ea5d3150430d4a499492286a973c14700354b960cc83e509614b8e8e686dea5c30fac1f686d925bf067423f52dd833212c296dc68309613e7e0a68f9ea5b31a1c3458530a5af16dc1f752d580ee0eaa783c5550c7214c222ac4551e0d4b4e22a90b4a5a300d42a581cca59f1bb42834f8d9efe14747c6511d805a010488e52cd8c22185489852cb869a18dc36f50c780f2431a964c57d0aee14c2963c6350ce5145637b85b70a2a064c1f84cdb9c8607b257dccdb19c20e3c57d48c1810a2302962c4850c85409e1859026a01b149428f858a9f733f2414e49af826e3ee48069064935326bc8ec89a90c0e2862961c011012e07ac74151d98c0a47622fbc5fb0bee1b7a960c253257f085473f4f638ce23d8a95ec5f10bde1b7a244c61d0912188a95dc20f1e554ae633391faa56f0dac2a18f4ea56b069c198808102bd4ace2a48622a5631a1418d4e958dea3a5280bc6e70992182c33d90170a014abe31986310a614ab62dc906aa5570bcc40251738c6e45ca954c40b254f16dc37b85e2a5431bb495052a5874a0fca951c6ef0d654a860d584090a114a7e82d811ea53b16dc947c6f10bc1109e21384b09ce7150c73950aba51e246a493d0ab1105)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c27785ad1f3e208c89a82390f8e09543f6831d0d39141e2e9835d0b4e20f428388c11035141e2e98c8f103a169c41e84e910761b9c83381ab0a0e1f1c3f68fcd0d39174e2e9883d0d3e0fd43d5469f8d3e3b1a3d5c35b06ba405234fc69309d21eac24984ef0d3e44d627491e510751a7e274883b099a174c41e86e7191e207483387c70fda1a7c7e6c31d204606640c98fcc8f5720e4274883b099a1b9c83385010f8e1fb434f835f06ba3e7c41783231055174e2e985c509d220ec76384b30f56414c8b38fae8ba713a441d8ec709661eac89a9053104a16c42e951f384ee174a89ac35b06ba0fd492147aba0a620942d885c51036391c0d584090f5513a69898c8f103a3b1c274883523e620e41ad835d06be20f42d3850b25c2490c41b881b082a1004717506786ba0d7c33d9134991f0d6c8338c8f1d4a20f2833d28b107606a437384d902a21a4c1ac835d06be206c1ff80d90a0e13cc3e38f9f0e7648ac4174c8fa51620ec0d486e709b205443499053104a0d641ad835d06be16c42d383fd250e323c3e387ed1066419c4178f9f09e638741c38e0ca6270d6c1ae85b708160faa91cc48d24714b8e26e924aa59f20d4907882aa5170d641ae8a86a4ab1bac280524b86ba0d7c8664f979f2e3efa5b3cc1f16ce028c6a9522b8106057a416c35b06be18ac314882d209620da3b0c761107147ce26f8760a0cf0ca48335189835602c439387cb2541414e2e19052a26b20bc33c8f9f1071414e1ad835d013e0fca71cce39087a320a811c35b06ba16dc1f950158b6e0faa3b0c1430ec137a67058b45071e37a2763c35906ba036274bc09f0d7936a6878881301ae3a026cec51d0a4e15dc5504cb9826e06a437591350f921f143e387f70efa1cec751815d054e0abc7134cb58bf610a2558c03302e91ef672e89068f6b06b482147578f7a09b22f2c1ad23e502de05b85e50eae1ef47b4870d036e2964021835b0f6a44743ab4aaf87ae03623abc0b70bca010c79d875694b33e1418045e58bca02da3dac34f0366018c3d3812d00ea408c7c845e5869e010c1ad802d2412024c0d9928b0f4e4b9c3da830107621c342f281b71bf63dfc4078ec7090e29623dac04306b600b41a7920901264a2c0d987a725ce416c6fd8f7f0a920c047b385e504a61ed435d4a598df21b7a4a4c48309ed02de05b879b80861d5e01680688a5312e448b440f86663d2a1ddc40f0bbd06de2af864114dd02de29484251d2e0eec05b81b70f3635343ab8985130610341fc8cb88f3702dc37584ff036e025474b81b30a5201441b9835b1a9a1d5c4c28bfd23120e743cd88c50f3e25244bf41b7816e0eec04a8e97036614a4028837306b609ec6a68757036e40542578bfd196a0e743cd81a90f3e27fc47089498f963ba482d850107ae39d43d384b314b22abc51e40b787763a5c05b8948877742841eb840d07ea025474b81b30a5202dc02883731b52353448d891d0eae367425790c9073a1e6c829879f122a04fc3e587a70a022ac41dd8a58a31306a4864c6ed0ad6257a6d4d0a1081a0fd474b81b3016e010c028837306b6353448e87571b3a12bc4af839d20a61e7c82d8fb302ea1f2c25985008f3718a43ab895f073a06043cd4cb9997207c40968da89293283c13d8986928725247fb89429f3306a425d8f309d2f103c29485de996b15c44af4ab3896e133c26388f08f6b120c2784529816e43542c640b7a19202da1cdc3cf076e2aca05bd0d5214202d405b804306b600b43ed87b50da21bbc1cd81190a52068c12a8fdf1d2e0cfa1cdd0a1084a0e6c1eb8e75196a466a3dad189025a41dc339439ba1aa42841fa842500a20dcc955890d1a9a121c48a862f1f321ed43cf839b091a244a294c529034546262af863514dd14a602185292169435620790a0955f0f341db8aaea1a71334263892a87370d8c1cd50c98aae42d62438a6ea14302548c4502381ae006a7dac9a310de0a144834f718d961802796c51f21413bce2f9842e937b184430a85308b9b26f41ff88768b97172c2e68fb48b9737f42e58e109aef24745078285111935c614289129adf0cbc4ef45c78b8e492a6b5c253131533de97a8c2125ea304497a83c117e533464be827b13ed333e4be82791105146e295851a8f131e244c2827911150bee37885e2844316e40c4400385f6000c1104c9d812609ba460c0950b6e103c1f747998ab2090a3c0c2eb13191d963788f4e8eb3100481147578ad648aa2f2c40d090a3e1481e4243820a179211ec31d172a08f412141118c8204423aacd59176e091c667474784561a3418d451b844e20021d2c323051a407c3c0901086f7230443042898eaa1d941444049879e39d41de8d6b06f601cc03b8a3d0092128c58b4049879e39d402483a51ad2028467b437b9cea0f3c67b837b193a0ef46b583d11ae2196c02483c91ada0a1c66885a3225e0f6c28d428783ea172412693070eaa1d9414344a382523dc21bdc049077a0f3c73a8d6b06ba0f246b68a3d07ae35a467b80a1162e0104105837b005a447473280b502690dee1d5874d2191028600f92ce809339d41e783bd1ad60f246b6837b193a35cc1ed8559041a0124008807903d209b42ec90d880930f3c73a8d7306f632741de8d6b079235b410683d11ae228f4050804907b2128c66e865b8b3e12841d544a3881e) (ReplayFast.packedGroup 6 0x135c34e4c03a08a3ca42f04a898c5e46f23f5c12d180503062a28a88800717ac29d86970b2e183c3f587530182000a8eec2b5019547562a08667224140ce0409032a39f0f4469651cd8dee16dc8d9c40b0bc144d61c18b3c8eb31b942d38758a26306ac05745d58dda175215dc4cf057544a639d92b496af1504311404b80962d5a7c5c0831f1543860a6868f203210b418b50ab899a4a1a848cfdf02e941e603c85a3046941a60d68f0f02e5419e04e801a8fcb06ac3f24cb989c632e2544c2151d7d0a2611f828922a50dde5448376a0c715642ab804f0035416e34186b48fa7414c2ee469f8cf212e43e987c50d3d414e36c86cf0ce5411e19c817a937b156c94d46bf8d7e13a2007c00f137936760078d9ca027003c809451b801e146a818c00f208d40ae00792d89e0f003c7834aa1801e2a82812c00f25cd2a8e0078aa2926b003c49a5023801e473a7efc00f1fbd03c600780f0a017003c8e64fe5801e4aba7f1c00f24f53e960078fa49f9b003c9664fc1801e3f8a6b0c00f1ac13ece0079130826b003c09a4faf801e416a7c6c00f20153e0e00790629ebf003c7d945c1801e1702015c00f00553ca60078f289003003c4004769801e1da20bec00f02f937c60078df09ccf003c7334e65801e3992734c00f1cd1006e007801a8a63003c2984f418ad64182798c5cf0d8e1922767c60b09921a720cdc19b0dbd1c960d4872486bf18ac1af43bf87ea0efa763c6dd25f93af634190688d83026c3604ea58bf64bea28ac20b1f19109e2058514828f051c2134e6b801e3d02731c1a91e61391e0d58e6a9bf312dc8ee4aab8be62aaa10ec13b04392eee6ba80491775367e0bd81791cae036423486ba9ae302541f74d3b881606c2682c6f31f81339e0a184e31f0532e60a181ad205513d624584f49963181c68f4ca98dce14223d8c13718091afe3d887f08d47134481246a18d461afc350441b8dd645aa070c0e101c6106a652c38900460b140ea8c8fa0f21d2a60bc4751f0928c6014853f146102fe04a80be9817195433086de836f06dc4024bab80522eaa319c6330ac92eae7678368966f12342774b23832623060cc81748bc71bd433885e29083003c344868d259120fe2a88ebc907b0ca44d3483b8b6e20e637a85dc906f06a40d38888906b06a426783ff010639aa419c6f51d091e263c490aa895712c4255868309ed20be5d58d23079e34f2416c9f71ae2220a415c82b165e0e3c6e3482b87120e1c59b48258a7e0da2411c38f1b19208637a8f4e903b4754658838f1951206e591838716511eae1c483951b3d13a631784e88ec3123c208475f88220eba392c4cb241d1c2e1ca8ce68d6f18dc170469f8dce3d7a2e9c62b05d2480a2d4c685066a3c52291cd8f17a1141e978919e89f332946058df9077a2fda224cbed08923032274c415237912565f88c170876307a226c0830a1646ca224c43b18290d7e2b882eb22e90d762db85dc86b708842ee4359864212ec65c43499a0234141da8d0c8577020c818425d841a07aa0eac55103a9056e33980ab8da61ad200cc5670bb9005e1c48bf8801f4a2c41d8017103a20cc00c8359001e133c0ad882b0156123441a84f101f60d8c91a40ab86b602ac04a835d07e616bc752883d251620ec00b881d035220cc829883f140606247d7415ba51620ec00b881d0352056c1fa84cf0a061f1c39d84e910820d741af8f9f24961384967882e802f056c1fa928b107602ac274884120a620941ad835d225220e4752883d0b6212dc00b88230b5247ca00bd053104a0d241ad80ab1d4a20f42d8928b10761bb41ae84e9108244a441c815b096e0fd428087c509f202541f98017105e19f43e9882d107e1b5419c86b709d22104055809506b60d741f98017105e44a441c928b1076056c25b83f51d4a20f437685010f8a1eec36c835f106a1fc47f28836802f06bc00b800f1a060aec821415b81560d6c1ae92428157206c274884104ba20ec0ad80ab09d61122055d0530156391c1ac835d1a75056e274884104ba20ec971883920a602ac723835d06be056c5d58495175d056e12e883b02b6414c0558e471761056e274884125c620e482980ab1c8e20f4412881b011a12cc27584e7103a20d420081a7027202bc392873b02b60394415425d815620f440d9053104a3b1c2599031103613a4420835f04ba20e4731844884bb206c226849320a62094055883d103612cc76187c50ebe097410d84ff09d22104278870b1fb620ba226c4e9108213b4224c083103902ae27488410de2414c412881b011a3b1c2599313107606ac2e990230b6e06640c9819d1066140c3e387cb0e761c9c2268839089220d4276881d010604e40ad80ab01be014402b8821212204ba226c35d06be4b6a224c4e9108220ec25985d30356140c3e487ad06c61134219835b06be20e4278852302e6141c06f86d3089211fc20a88368a4713c427488410a46003c19c81cc8a0f13a478a8840889b10cc259835d06be180c35286b1089a12c406f90e089d3323c40e869f0ec2141c76384e909c620d4305882a89d33b1c34f87610a0e13a4349923909dd1d86274883b191e207425984b90ec11a7e274883b06b60d741fa85d32486206a2e9c3f508121eac41e45078a0e3b1a296c23904a9141e28385d309d220ec37390670d26414c00b852d06ba)) (q (ReplayFast.packedGroup 6 0x8b41818343249e4b441a781cd1afe399400d85210a9208ec09080dd1cfa2ee4141918d090e123437790a90d650a0e17482829b1311445474d5f81b23bb41d74bb9a30a36241578d5f049a2ee27b2c6ad25793cee84c83429cfb39f422780d89cfb072406c86af0dbe17dc23b842922561d7a6e6cbf70c8e2fca60cc43d088e30625becb75170610ec5be4dbd8d5e1b7a639d24918e52de65ba8b81076a2de26c4cb71049a314266bd09b167931b66368443088a366a636cd95088e36d262dcbc9047e334a5e9ccd7047e2f4a571cae318ca2ba41c48c6c95c7316c1ca838715c5316e570838f18b518fe31f863b0a6135fe1a7822d061239940d142a38a560a8a66cc59f0dbd2f1e245841096633f3c78846638a56190a32bc6570cc61b7a49ac261045a4bc2141c8790506272a2b9cfb901b909de1fe887484e70374735424b8dbe0c6c7e486428493197433786de839308ec13b824903923ad40058cd9245208d411885a1201a0d2c66e41c9849208ec13b824b0bbe2bf466c91c704e600b405a81c90a3e4b7411a4273849209dc11d82731d9a4cca125c23b04ee37ec1248573047609dc766824b2661092611d82771cfe09221ddcbf5232a2b52124c23b04ee3b3412483bb15fe24d479d9331260d24d611d827707762bfc1248b308777092411d82771d9a24d45e3931326560eec9834935869e00b488e8f390392024c0f182432482147c047826d00ea08dc0a28934978f092411d827716633b348c08dd510560f5c9904aff805a0724047901304de004c7b2424b847609dc76692532301092613b823b1bf609247a786f115fe09dc983909925c50926124824b047609dc766918115fe02dc8c94aff847609dc7669252920b37344828b31070a2cba482c38d072636f22b9c90504ef08ec2b98cd920f24b4498f823b0ae6336413b8545039a002c118834b046a16842929229001208545e38fc722824b44125824917ea2b545c082b113320e4c1c48c1317fe39f41c185db263509de11d85731afe00b410981cd178e15240478aff049609246c48c2520d60acc4d1827712dd35fe6bf823b25a24cce9299331a6564c4a929c24b04922fd456a8395184135fe11d857319b241e4968931f0ae608ec491932524a515ce7ca92fd265a2f1c6bf8f4f0dea401c2b9823b25a24c4c995932f9332270417489eea65b08241804d7f9afe4bf610583009aff15cc11d92d126264cac6bf8b4c97b32f8c97e8bd88ae715cc7cac20d060115ce125824904764b445fa8573178e30847ca8f4f264a1bd49298d89072a152487c8ad49f2b09241258c210602092c124823b25a22fd466c820b04c22b541ca8f95169915ce124824b04764b4410a820904262fd46108573072a2b52991d06b2349387e07886b8963f2c7c6c183891b0935ee5618bc907122f2a57fce7504764c8a57ec6d10dba177257dce1f1af62d241c38b508e172bec57f870b15f92bfe1c3838915fd4cae995824d17c60e545ec532b9bbe0e546e44fe59fca19ca424c087010a21226e7c1170242068a415c82b1b9e36f2837d06f17a51e3665b878ca6272ce41268ac496672ccc5ee45738496092456a8c2117262fd498982770ae54ca6829906a9667029c0518b32a64f14740f553258de242e632885dc9b1309241258d89184a0acc4d24d898496092485c4bc7978e092c1248bd4978f2f1c1268d88a647336483c931ea3af13cc27b902b23ad12ae25584f0a64308ec766931f95be09345c4531d8dde1ad20bbc199032605da98dc4790dbd4c6636986cb0ce54b8e97188d8a62f3a4474e84eea62b22041ff89eaa1c3120c7c24eab829a3aac87053138ae60a0c4995307922209fc4404dcf9b9e0e5459847a7835a1e9a97ec39515890a6614c85309b9b373459983891b814bee7f28768a5e339943da52e7a57a14c2971c33113e115ce01b854f0402008c29c85729acb003495a45738e8a15cc13a8d64a5c310144d052dd80ea128a96dce4d06314b667ef81a28d371a5434d8d1ea59f05040ba52cd85d2272247cc8f9127102f60ca81a101794b2636686d90bc117a613c896e86ef17a41bb4d3386a60d5c69952b59f920a7a89ec805255615542c54d3d861e09524bfc27912fd34e61a588410dbd31f60a481450035278e2db913c875b34e463e8d3d075a34b22d8c5b104fa278a957c33f19fd3ea60c98fa8a2af0d3408281a2862b455c18a529b8aae11ea945c34f020e06b47f187a7025e01947ef52879c163fec5b152418366024c0d1468b87461a2c96e83f284e339ac1384f558332395c2dd83f09903036c2ff90b693030e1485347578a7e3d52148c2af05210ec61d88757084910de4c08437190211046304437886a10dc63449819302321279ec263248117c630d8f3d0bde17c42ec85db0dbd3cf679e861aa3e31b8c8f8462d84f2221220bc4170c5a11c2108c04104223e2293dc5270a4216227ccc1391f31492e2908586a14f14fc85350d18a4e18823e7c1f50f9d1c2638481d4a113083c86847cf872a42243e7500180da06ec01b900090b7028c42d462388b2188a800d001260d07a600481e8a14f0abc85352438a8a083475f425d8ab2097291cc5590b1122ee2b5856f117548d63e587272261226e44d84c9114548ae1458f3ea407004403451f38db241aa8dec34b0de61a144de50458c16) (ReplayFast.packedGroup 6 0x440f24e55877a39527cac4431c292e566e48b39072a377a3dec0930e16091c57d47818f7a1e044d2424f9a362c1c1ca8d10847b08f4047824f17293c8e2aa86429bf34b0c11943318662269a472c32b065a239257cc08f15f11d56047875499fb023c661ccc31a1a091c5d14ce5976a0ed45d34ba19742012467e41c98c7e3e42047c23b039239fc0474a99a0523a0a0e4c08f1f2a07246728a9899ab3c3c9348cd48393023c13a81c894bf1bac79190548393023c10a81c9011e15fc88441c9839208ec04786511f520d06106826e812f120c32192bd012d07260e4808f04eb08ec8a0423f82820cf20e4c08f19ca47e411d85830afe15e495f8fc71e1e29a47d481c9035a05d43d389230e8208fc0d692691fe1072611d865103921bdc8d941c984764b4411d81c9011e4afc2bf8fc714d2160c3288ce51f560d0436f86270bc20fd452f91f70dd647e42bc8567063a45fc24881cd068600241c1823f1fe249a40d285090f921fdc32486031d7a37e413a8085243e23126fccce503920c744238df9110d45fe11d81c9011e4afc2bf8fc714d2160c3288ce51f560d0436f820d23f211e481c823f1fe3339452f919104ea48927d5c1c904763fc27c0c5a50a610d062bf85790da603c41a04ce599ca023c11d8e7e9def3cac82b4da186c628f266bc31b0d12335a677c541257a1872672cce5011e08ec674c5451f8d339604782151f5533562ac8cda98b7238c46682e911a90d065ce834097a71104624468d8d121a348184b9d86961b7c184cea11f010b5e2d28f06849b1b4c5e9423f9af6093405fcd9916560e246d0408f817e023c11d8dfa811f316c2ef8cd5017e023c11d8213005a2e5c9948a5f05ae2e7411f823b017e00b45cb8e7507ae466c32384f885af02fc62d802d04760724047812902362bf497f830909463bdc511423f817e335462d8213005a08ec5cb9329011e297c8fc8b9d1cea0b5c323823e99ab019c05f4c5b817e023c8db4c238d620d0a600c0d508612f4e2d2863e9797034c95a43158d1e45fa11fc31517960e1c611823f19dd2f2e672823f17ed0c56600823f19d10b5e62d8bd3070e2f2c11f8cd484831bc42ee41118fa24b2a05fc23b02224c940888afd0bbe02fc04781c9047619442ee86cb238e47e48c2821906860cf4968814123020c5412082d707ae0f7c0d1816f01b1460611d92d1011e072418191832301461611d92d10222023c05f91f90bbe2bf48c081c904760d0c19e814107be430a8c1ca731d1a3e128b6c5f71df102fe088916d035e02fa4f0c9a10c0e282a4e8c9f11357266430389ee913727844e8889b13551f4e37a87d2832b06540d080b8a2db04440e4823b264a0d0a7f8c6f1068508c6118823300163bde28f81cc99db4af476a4b9d99da2e746104ced847e0934676492380960e0a140d2bd0c42147432141119cea46141a6808f153202ec4918281039246048c1811104323e141ee83d70c8236f406c4111953232dc77b80bb0502072411d82090ca204448b6833a82230d3408892b105a636f455741119fe20c0c82b81110705461673a808f153232dc05d89230502072411d918114e608648b6833b069602548614ff1801200447f881cca307023c4918a990176072411d9181068645b61ef916ca3032bec1268092a1b73c0c66d50999d36381a79dc03108a6116c2554dbd8d5236f279cd1b108512bfe8eb80d8811f023c7b34ac98c7e1b7a3e8c6d3060e0b7a13fc04503d5024e84c8ac9072a1f42047c1c90476024c7a786f104fe023c13080411e720d0c0d69157005a3f7a047c08f04762bfa79cc27f04763ce26bfcfaf094509fe0498f4f0de21b340e4823b04fe04141a1833d0606436c3da46bd89ee13cc2278f9e84ff024c7a786f10dea16e404781c9047635fc11d80931e9e1bc404786bd1d9a09fc38693070b5a2bea13fc91f04fe223a6bfc26f0326067404d834305ee3f8c77f46bd81263d3c37881c904763cea049c08f039208ec42c809303663e4c05b80631afe3bbc35e512b838a071c0049326a1b7098417146c38d8647047cf48578352069c42b509997d22fcc1c78ac6811f023c7b34fcf888610da7d1c437088e38ea211c42309dd3e0634485309ecb3f3c31e85309c8b061c41a408fa5fa023a5dcd2cd141508b60d582c8811f023c3b2808f039208ec9568f4f0d9a1b2c37b8343067a06b4181822f045a0c247228f5f265a08645eb81db126a070c0ba85311da6113c3004a1f83561f9436290da940f12fc500489fa21a016244dcff7143d0c2e25a84c9140d0a0e44d84b50972227a04bc5f708d5023e11d830b011e0a0c996821903b2025c328826c812f3ea404b8f5e84831c2c1208afa811f00b4105826b011e0732141c23b25a20c2c1a781c906760d0c342932d200a19447c0826d249e066418d82830dde4ad40678fa8850708ec8c6828317722d3273ec00f20a5357e7c7831b19af1a342984ad798022fdc1c48ad68cc714943314bb9a0de09348c1430b839208ec9688fa306162ee419b8eef1abd2ee611d81c9067a0c04116830b1f4608ec968820b03b607641308f5f0f6a44fc5a6847b19ad0c2e1808fa3265a08ec0e4833b045e0c0c1a1924f069e076c0eb8263061600c40e192fb0a6246341418f6517710c2e131826103b2075c7d1932d039208ec19d830b0612))) (q (q (ReplayFast.packedGroup 6 0xadc7a14639a10618e47884b31a11e2cc29abc907121e0c8c48f53558c2618642984d999b3236541e88bc8a5fb4bf448853538bee10a29a8c22b0a614d3e9a781f103fa2bca9a7cb0903ee324a9a6c5b920252cae5958ca303e634329a5cd01164207cc64f533da67a24429a4c3a700353d0e34b8f42a68f168434853458d4e4af43215343a67e0fc29a0c5311e46166a99fc55712454cf64f782ed1331489e9138938a52b0e8c2794fc387e202747c44ee19dc24a546834b57a29214c23b4c63f05c11cbe2e1826a8cbf3f0c29846438dbe26f432142dd8c7e0b720a7c30d029d000639780008ca7197c3298769257a2d5a99dd19d054109de2008276a6733ecc1f5533788b213da600c4f3180211aa98fc9f1065e2362319c6370b8218ca98dc9ef0ada27b2910d22107051ffe4f889eb097227a21e2c9d9064628321dfc7ff077e0f1470683c917e11afe4e48a0113fa1afc4ec46338c661da2182c2d1060a068a910cec9137944268638796a097065c8844f5182de05a40d14e09a04a12c2701c6a72291327686a87db0ca232726c7cd151a8e33e466480031a8904261a6919d021131ce36c824c979b14747a8444590b23a0c8e344379c0610dc2228e088a471b6c36886728767363c291931f07662f3262ed22126352de65bc8c73077a0f3c62e463383c618ca61acc31086a30d22ffc5ff209533ee61c8d57055e33ea99ac16305420c3412a4da59b4a17d472ec0d701a6397414e53338b360eaa8e7cc2d1a1e0abc6794bb197622e9c8e78d2897632ec41e583cd17692ec66a883cf1761336637786728b37166c66c53318a3e3dfa6c2d0e709361fd2013cd850052009c5b7532b8cd23b420d7c1af081d4ca630a87688caf16842ce8656a64f40f483c5321949a0f3c54f531f9b1e2f22910c5712442283a98dd2211235492e3778fe495930d345644c9b8602492a13dc27b11c107e60fc8d2b1aae30e45188cfa991b01e412a41f983f2309e6468c93184e28c464d45898a4a147c2c448ef899613244775313850a2222668ccd112254c361f9924ba18e4bb484152418db21b543008fb291ef347c61784471a2122ee293924a917322ec47b8571117148967d983f09b0f17041374d85974e00946184d839b0a361c1c38d82a44315bc2b5891c84f722bc13d88c499cb18fc7d2482f811e0214672882ea40341747d25109832205ca69cc6f51a71411621f91089fc704149104003855a000a7bbc32f20893b3e3738ece979706b47f14817811e205a472c8e52401067e0cf8bca8b63101c2d84a31888e28c27a0c6e91e81146e28f851a865313641944251811e094252dc0311eed28d651a8a5a8bfb17f4912468b8b761a2a360c34f24811a1e08186c0828f1a1c0a3523f86061484129851f247e08da781c1cf1e0529460108a5083a706e40e940cb887e032a864c4032191405e371930c8e730c8439c49af8646405a194c329135d1d160fd8744a60f006c14cc145053136b64e182eb13f1333e66789129897364462584471b594bf6440827912f5480e0059202a49317d49245097a12e28328ccca0d09a627d288cd1470dce284a1b4c6fb0f160da277bc5451dee162a7e7c5451e553dde88c90fe9c1310e47e78e08975b46645da8f77175946668cc8d25079e35128ccc3c9078634b284bc9a1065e237a2ffc5ff2332204a6c6d25b2609334e4f08a0c8ecf334c6c68767193d2ad62ee85b30b6a39f218cca9f147a0f3c526429985320c6251ac7d903ee07c451a4a5b8fb22a0c0f98a3894af28f452b83cb079a296a52bcab5079e295a41fd0971515165e6248bc91b3235746698c9f1b36363401280c50b2e14ec41f4d659aca072a978c6f50ce54b8e48e890d121e247c7fb8906960b2c841e78b2a95e32bc458252dd9a0e34041e18ba2903b207457952cd84b20a2282dc6bb20b613c244dc89b1441496e92d89a4a51b1864794429984560a6418b483d907a26426b7d28d1add3e067948f809fa3402c3338f149f4719c417b4acb96aa2b2c1da8ad496ab0f3c1db8b549c774b347e84e039c763e8c70184369eaf0cbc7ab51c3a38613ca966c82f076a0ef45d34fd1905e3f445da44c7899a131c4fd52c38bea4aca6cec0f10dbd1f0e2c186f115fa41746ce93290f86003a3b3c2590ecd495e2fa92189ecb3d9436f5009a0123a8a900d20112ad494e92b829aa49f1bc435c52498be60372914c76909dd489e1768954a44b0c1c14e521f860e44e2906c49d09dd47e6375860924163c7a8b5d16b128147de95e908ca3bb1b5435c4dc3888e10fc6e142d78da60b5a8ebd15702c63c9a46ec34b11b947063208490a36f0c1c12551b3a44e46ca0f3c1cf03ce3c0e3ec8f02a36748347944ea18a4a14ac3218ea0a32f26f449148dd98fa128a252c8dd2209052e293814b094a006c0a28ec880f7065c03d8e66a32b23944664325864a23328c1c4cd2305052e0a581490d21464e81292d4a30b13444734f0d8dce3c3230dd2bd0c35460e26c88b68c7b13447fe46398c722e722b2c63d0ac934862dc8d209cbb0d2c0d147819cba1e028c0c00f0d692ca6073800106c6465a593cb2716520e5c1c98d9696532c841c88b2883d3071c0e2851d03d145fe28e85270c35442601091dca0530e346f64e5597da005c566483f86a620fa5c4ce5517113fc62a3836e9f57) (ReplayFast.packedGroup 6 0x2fc1e78d7a957722044f581ab156f27bc87b89e694d7041c78382d708ee013c06e934892534af484684831e45092e1298a691f523c3c1fa90d5066a2e7466b830719da189c95a8e9b049646742428483034a24a49979191177213dc21b899b13f21db452f4929989a27e44f2884d19a6368a2fcc31706ee0d24417825314d23c3c2bc857f0bb211ec09781a5036a17e440283d7049917e61b985790afe17642ed83f50ace43542fc833f1f721a4c07886df08f2190c9a2849107ae179c2fb8e8f086612cc8cd932f23222ee42818b7909f21f2415a879d06ca0e622fccb9d19ae1b4c23c85f90c8520be41783170bb617641a483770afe15e4787865f1f523a0c12a908307e51fbe3f782b5055231023f7c7ef18b120be18b85db0bb20d241bb857f0af229a45998fa91d0611ec09781b50bb61764787865f12be09548418afe8fdf0a9c6b3465f9f964d4432f43779dca0dda29ec46121190eee0388dce86ef0ddc18b85d914d215142c5913d0aaa1e041dd8dbd17a10eee18b8545227a1e042c585571f523a0c53485d90bb643546778ed925fa2b646d1890707762472222c781233510c67018f7887a724a448343779dca0c5c80683490bb23ea474183771fc215547488ee314d609521bbc3770a8a44f21ddc607123d0dde53483170bb2176c6778fa91d06060c806834921aa1e041bb83bb0a8a3b8c2c58255001600342aa82391d3a10bc6268ccf199627921ddc31714d217642ed8cef1f523a0c0c1900d0692120c2458f231dc60954005800d04723a74218923286ef155c7f0434999d20d240d68151062e17642ed90d51e1e3ea45348eff24d21e9c0cf933f07761e042228376877706b493485db0bb23bfc0cf90691e1e29a47d487a7267e3a0c2bf81cd227e002c2858bd707e613b483c865b22b10dde6798d0d185a340466580c5214e14f45d58d0f086647da1b3c0a307a60d441c48b8d16ee2ef40628a50869333a41a490d51f523a0c1b3833b06ee23e44a58f27207215140e68303001241ec1dd8ed312724d6c56b82b516ee2dd41c48aba8c1f2fec6628d33160a34bc6498ba71862331c69382b500da423a1ddd0d51762217c1dd935b17322adc5c543bba1aa4d6c1dd83cb15a10dde18b836706860cec2ec8e9106924354047860f1e4e40e49348303036a2be42a281cd092218fc004859120f632545d880871da6113c5d48b85174e2ed45d78bb71a6615440dc853d07120dda307c3170bb23ea47418a691e1e176c86a8781232215fc0e6800d256a4ac483c882e86cf0c5c7d48e8314d23c3c1a485d90bb60d9c47c8f27207220142aa8545039a0024006907b2272197c83c83f286cf3ea4741808f047a41e471d436586ce0d9430787ef0e6a2ca40768083018a031c5e04b05879e2ea41c48abe946306d49344349862e15147e38fa91d0617145188349011e466c1eb907916092cce67792bd1a724232518cba51db1257e6f886b4862f4d0c5999293037e2eb4110831712be03cc9a68a3102e20efa518c0f901e606b496482550bc21bdc08b8a3121060eba518c6d11c92050474d8ee11e2d257e18b9343175a088494785e10dee4d641df4317a6862eb41108b33037e4a4c2bc85450ace3c3c7d48a69062e06b43d38e2e862f3ea47418a691e1e4a3c86a8dab265e464418b8253067e178466b86e10dee48c45dc840512be0dcc8b88e5501460f3c5a0495f880a06ac4af80a317362dec5c78c1504b20ad44b74317a1aa464494780a71462316c726829925b60c5c0d3822924624ad4732801b0dc21bdc027909706e610144af80a318262dec60a82b121253b8602581a30132006a5dccbb913412cce86a8b33011e4a4c47c8ee110bd2cce2a28fc7268615e496e8b33035a3bfc934847b16164cba599cb33253a0d0a6c6cf29251d2cce96e85451f8e3ea474181cd00164a4c47c8ff90479029e59980a701522b125d2c08f129502965d28d15014a2c1a518d3051b1a3d5c4e7469594621a529a3ce65009d4d0e94987811b554b8631f8804a5274b244024e2f9e1e3ea49a14de9a12e10146cc4db387ee0fec431465f9f96197a69cc4591c3d17b62f68aba9093033c89c4823862a41e47cf481b95f6024c1e883cf1bd11eae41187ab10350dee424837a9a330f0c717843d18f1309e32885e096df309c6d54ad196de2b42615c50b1761309e2858bd097f7331458483cf157d2fc6841825496574b844374b1387b6068a581c4331df2313257bc6a718152b3e22c817a95830c3c9a345ed95822af45638acf0bda0b1421e8a4695df1bd469c913895b34d2c59583cf1b6528c69a781fd14611a569a78c2703ee2c0a1bfcd1f1a3a1a5468c410f821e0dfa518c1f115b22bbc5188af696072c4c5818a3115b5091e047824696a70e145a94b6f81462fec1c48bf0960347244f74af595ea09645804b2596de02946194247987630ac1238b6e9643028c59083b7164936ce56181f3170d2c166bd80bf0ecf2c141e780a30ecd0dfe04e837e8693332c1eb83489b334a4c4234d97a63e26623b3d34b0ecd208e6cb8823164135761578d5c97ab01cc1d5407b833a01ea5e8cd9917a20f341e78db297a32f541e58bd0810f02140438846a6bf1a1419d535d82f643a435d535b917e020c42f535988b613da61fc2ad056e30fa256c4f70959423e0638a509e87)) (q (ReplayFast.packedGroup 6 0x6a000c00100b929ae735826884c7098c7c64895912a2272527c1a90a11225645384bf1141224e44a840107fa224a526d2350a0128ee409846a946b1bac3254a078a1610da0c6d267031a36624e6c911139a22024fdcf67218e3a5a21cd1fd0872491224acb5d014612522f6cab30bda44124ebc99b13aa0c8446d49cf8c7e24a204ec3ed07d602746c949cd850a27b24e2c4ed208d09ce1348199033a09ca0c9c199032605ca3b9c26b100209a436c86d51cd6033c3b943118622066c0d1483d96960e5c70941e5907a35bc9824045884a0794715804507e520f641e93049377026483349b781f2411a4d6ce351c020e545ad4929a3520bda2b2c37d0ac923d68978b12849b3a941269197093e28721f4cfb907d2494a44dc1251fd520be4d6840110e11d9e20088908623068c188933a8d2b399c17146398d0632d2307c0132175180626a84d3117912e64db84b9136117e693989fa8bef12d426489ba8bdb12f426a88f48bcf281c50645cd810602b22cbc6d30db21b6c7b244c59cba0a7a13bc2770b9912c607c8efe876f0edc1e78e28873b07841ce4451a44e23fa1cec10517963bfa06dc0db07390ea615a83a3a2f238846f7838f1c25036e06d857d0b061bd486a8487091a19941d18ebf1dc6244c534800d075216dc8b643a98fea0c5c7738ae68747036c2c186650afa0e8c37a92ab146a0ea42ec8ebf1aca1a521d4c83301b50e9e81584b087470e7406d85831dca29a47d480db0b06123424385771ef21bd486a8e831dc63b640068ccf160631342fb85d91b550e7641d80da86ef479c78a4367939e284a18bc31716f90d264cd89c305d227e218bcc1917de2fda16bcdad122509360cc81a1232d092e043935a834b22bc041885281b7036c10c81a50f02092c06d821921aa2bc48278b2720de1eac42983d71641092e06d81a50432157406d821915e224420d2d05d1009067e0d5903281b70c5c20580da82f306b4787817481b7036c1a4819f01f212440bc825502ca05c40878f5f0132295c3d341798692094c86a83170692036c0cf80f9092240e407b80f3269a06b42ec85db07ea159c2a28ee50af218e40bc84b302ce069432f932f23222ee480d81ab0a061f243ce810f1ebe01c43d383f3147a092c1b9839d049a0a9454080a3149509361b1899a849728ec54280a3149d05e60bc810f1fbd069618b80db033e03e424880f701e64d342a285db0bb23b942bc863902ce043c7af80710f4e2a7c52683bd1535067e06d81ad06920c5c2ec85db07ea159c86a8f0f1f5229a477f926917ae3a0c3d38173081e05d40cf843309da113c99f831d09663b4c27183f30742420c2a280f51dc639942bc806b2682179c0d2932f23222ee40d585030f921f143e3879d0fee1df43d2860f049609344e68a05203e2772126d14705d2273c4e2860720c1092e1b385ed073e0f3c57a896e834b165c5688881125206ac44d40f5801606fc80683aa81b70c5c2ec834901ea0d3406d8f27019e176c89c83770afe201431f822b0da6169431d933502170f6c6e740f5862e102c06d8349062e0ddc0df85790afe17642ed80f508a60954085849108b6118406c81a5067e03c435941a586963a8480c92d50349042e22985790afe176424180fb019a033c6af833f01e2042c16b80d91f023b4c30041a5a36e335a085c1a50a620f5c08541a58a5614f474783a3221503d606d834906ee06fc2bc857f04a6069424880f508b64d3406c85a31e22420c03c8eab0755069618b83770692094c06d81bf0af215fc2ec85db090603ec06681a515fe0c0431c41a5819a15e42bf85d90bb603c470f8b311e75036e1a4831706ee06fc2bf85d91f5220bc12985f904963c9c81c880524d23584126863f036a124422881a508d63aec06d83a9003506961259039062e49a40da90d506ee15fc402863f069220bc12985d9049a0e840d286271e4e0a2c7d485f91ac20c740df83f50ace12cc1d383a300360a543b38a6b156e131428187c50f8e1df439d8abb14be1bac56b82b5247a3e64731813713ad2b5e4668ad7133d2ade444886f108e221443e888706b22232535c88113d62c043e3873b11b22b5c4f44767869208ec18b83f50ace171449480bf19961d9c6bd4929956e27aa228c24b20720c5c93481b5092243541bb857f100a0d2441782530bb209341d081a50c4e3c9c145831d14d23c3c2ed83f50ace180c6778ed308a20cd4740892914d62b64262c8df1402276475187830f42131424c4ad994be2aee4718a0513ba12ec804849894d7222444689c78dd645841b24929933227bc4f588d913a627a41ac89e686cb1bac324424b8bf20ddc18b882f14d215e42bf83490bb2176c2b3824b067e03c436f89291d1e142c41783170ace176c2ec834906ee15fc2bc8fa90bf2092c19f90d501e229a436f89291d1e12cc31386931f72094c18e8f0f037e0fd45358f230922179c29585f708663af41f983a1075601ac55d932f23222ee40d585030c1e1f1c39d8365138e316c5028ad7810644b24e3ca5f0dd60ba415a8c5b1f32271a1b2c1ab0a061f1c3d287c90f3a26941b38a5f0bda0e7c1e7836515d52aee18b85db0bb229a41bb90d5105e159c1a4857f0af23ea42fc824b067e03c436f8929037e3c3c1298fb914d6124475e8f230a560fcc1d5806b0bce0fd42cb8abb15a3) (q (ReplayFast.packedGroup 6 0x4314033907700be43147fd8027025a019c51e86d1069a1b6c7b98673194902d645d908c804f428401390c5016a35fa4b6cc5b18ba24422f6c6cf0daa1ad22c4c2b716f115764de838283673cf44e741359522266205ed29f211901d65658b3e804f009c05e80750236009c0d9915b226d01d605d80279926459c03a90c5004e3dcc83b8522804f01d486280b50236121c01381350fb5009e86a8075218a046c0d99137016a121c8b380270b12196433592eb21b2066a013d0d500ea123c862811b0366017c7fd80b50246121c3228c9322ce04d450e84f10bda41dc21b8cd1004e34a46848d4f1aa630dc6a48539056a032a03ac40d218a02d42ae8105069a324c8b3805f0366124461c8e8d026a25b403a83b08abb32d486280b5023643548b38c931a1615744884cb5881a459c862811b016a32d4685c34f1ece0c0409a90c7008932d602f90c51ff602d4649916721aa0b5c6d0811b00a243548b3858d00be04d427885ed06c63174943492186c636522aec58d0aba353468642d78b1a248416b8cd11a15066e1f98077196a066a476c99b05ce270a475c685263922e645c88b111da15b44754d279c2a2db41c48e22942f15ac326492192423c6450b4d0d98b6342a4b6cd8b1d1924fe8ec896d127d33be0a68eee99af1aac352819a8f531ea47444cd585021b7a665c1cf0fb249a47878cda99931acc9af86ba996b129c1d54c39a0724aac2484a9d85ce2502541c51d21a11b0657182b1105517fe34191b08b2f17fc746447f8996398a0d7c59708fd017e02f8ee921aa4314033848d0b1a046c02f86c1036603e40d7869f192602d47d7915703461e0497187d9153a07d454146c183661b048ad80bd242e44da3edca5913f51b06862811b016a017c0338e7521aa3ebc25186c10fb62e22516ca2d1872384c29d8e10987314d429b8e14980308647c2882a95b72db415b8aea888b11146334a91a4b2236246ecd5516d207cc65f46c998720e5456d4445856e3852031c8e500c50cc64a5832b11b102560118a9080bf025402f4063866224e202fcf9300ce018c222805f11ba046c091848b0906324c73a81b320ee3dfc29086c9069a04d499d82df0d9a1b4c35a8c008d93120c7c98067088a32d47bf851d14de14840d9825500c6017c46e811b1e0a0a7418086c92619331e6958bb3196f0f3c6aa4cb59f26019c03181c4888b431422281b3196a046c1a69136996b02548628067088a12346498e75094628f4652c78126412e2641f8a3c888b32dc0cc806700c6017c6498e7503663dfc6fd851f0a42094c8c98f670a2a475c2468444876f0edc1de8df4928f251c19088be95bf2e2456f4c1b994a2fcc61083cb183532966528e11079a38f2652c3d1079e382a64ac69715f50c7e18f83248607152c84342a381f20a8c22b913e80eb0d348ab919d00e90a8e22f812e829f0c0c15191ca80eb01d40a74c5b83de316a649c12d2189316e62e931a98b31b5c35a4c47827e395c33193329883067406e89ba848b351468a8cc9048a363a617cb9d109117a62f4886e9833372c6b182af18a9304e1e08ad497f7304c63c81551bad2fde671806d17e92cfe5a48b3f077a2b1a5f0c08f12a92f0e37a8e9e977b075c1804331866246524b2c651234a0d3c36f494392862592263c4c72331286650c92b4970b023c4a6427f9ed209fc1354b7d957e07ec5c24b358332470a534ce45180910ee21d8d24937f09e44c34299802a0a6411c47cf8a721f3a45ec4c31401229e5be89a09147460c4df88bc90db18b443648a19146228426188a6937f133c49845e98bd2241a4dbc0a316f5228e26684b71145229659a80a317c117de0399224897f0a5445244b9897217dc4df84bf137108461088a688f9f008c3e7419f811e067a34fc4ed136d14f6332853c8b3b1b2c5de4003848a000a196c32d178515962df856484cb1674132435789660efa04bc6cd012d03861ab80e085031b3414044fb89f61a7a0a5c525029529a65348cd48be315042f847cf8a9e1f3a5f7c01f20012f063f58f74977b1b5490f49df8dde460225cc4b91365235e04080ac863f0cac18f88d6865b0c7c19689de8e5f44243974baf87fe49f2188c5c3013e0c42192c991064a24e25d5c08f12712e66180907884cb09945114b8d85de49a2432c4e5085d1c1638283fd07fe2192382c8630802258a312d0ff0c4a04143da41e18e0a078436c8fa4971709f443e45978d9a165a5bec1ab10dd2dde0fb8ca4966306ac8f44b2996622ca25aec08311891fbe3f78c468b9f1ba42e74b5b80624532599ccff1a1e0ab46794b31966230f41588d1e96630acc15a8c2e965333fc68782b718592c868ce829a8343068436e83ee8d7f1afc4fa453387de14cc1f640458e1a3a5c0224b199bd2365a04ec797084a0272589c16302e92296725801a912722944494b05854224a2131c1d904c522560ec8f8c85070a0c44a49cf939e0bda580c00d15ff42dc29390ba95f305ac0b2803e95e3144437c4ae785a60c1c36f4a1986960a6a50bca170ada28622adc55b14dd2b6605b830103112b5e7b38a7295a30e1c58c49ad935a20f641e839107262daa55dc60b156f49bc4474a6b90023e3c5354ab398be31dc1ca8ae4814f085470b40a5814e029254fd08300f24c1a54dc0091dc52a1631580ff08e6447c20d4a81a68e) (ReplayFast.packedGroup 6 0xbc6458b8307a2367e8b28c8498eb0f5c63a4d95808201a26c9c02725fa009c016911d18b64d344e64d3199160f3c5c14cf9879e31a267ac3d7077a31d25edd1db217a0fcc36992de86b71bdc1ad4b338a4e18fc82b8e9105412a4e26f8fb08d37291452b41af9cd206ba34bcf8901b50dfe7068b650712387216dc37f0d361a5a086c10d05b529f667a8d1f055233fa511cb33054a0acc5e2496b91c249c442347458d9a1b4c36c817c8a6b1f641a5834d069e49b4933853504b229fc53b8a7d0b920a344ed4535869a0d3c93687d910460a3451b8a95152614d42e4874490470d2c1a789788fbb425411c454d86a600e400387dd071e153410091690dfd1a2e4d38339119919be1a5818f033205045ad44c38a620c9e0ef92e0863700c488084670a924454000903682e70cb44d3869317b60c9c4c84149896e130c498400182820d2c00080f301ee34e2000c1ad02821234000848f004e104437a85b702ea4c5c32c85dc80031234243848f035a325c18d83ed0002340c27788230197296481e4001804e123c243848d192e0be43228a23207a0004367866f0dea19841f88fa9112646947fd80ca8003123424783ed035a325c511817309de1a3c243831b1f3e1a2c81e800102820d2c67c896b25560bcc08292692596052482f4cf98a4217d47e48fe507ce430a4b5c34b091a123c1f681ad192e288c0b984ef0d1e40f4013848706363e7c262896b053e0f9c006824906da3bfc62d8d0d175905ce0a0833702e5288e1f6848d090e123c0a0834b035a288c27786ef0d0a465a511c487028206b41a589230a4e3e14955848f091a325c18d868f25ca13121f6c1ad259d0c6e0a0834b085a340c18d84eb08563be434783151f0e149c4919326863710b41a5920d09de126c18d879704ca248c0258525144614ca132c3eb04ca0fb264bc1ad081d00060d6840f028206b41a58487267e40f400040cb9866341c6a38d250a7e111c15a80291d82032c67c842d1a7d00062468f4d028206b41a58487267e1994338848f02a208448a0802701b6224c8d28c331a62341c5868d471a4a325c58580210072111c15a81f70001363e7038e15087e319a2b0d3010ac12a465488c669b1731f47784d8189a64a426bfc6b119b135be76b85451ee6357a6b3c0df22450b4e36682d314311efe7f387be9acb22441ff8a1498e739d452b42e19dfa4a5c933407b80f631cc1704757888e1d5a6b1c20d24712a5e2a08a969abf163479580da9ab7009c9044d578c6e33626aacaa311992b5e7c28e8d15ad2a6e1068a9a9aa708547714bc59b0201245e24d4f8936431a6a6c545042a3d8a1b8c48d06e2147485a4d4980ee128a64ecc9d238d34ee457832f120d34ce1d189ad07ae13e2697c6f110b13346366892899271504332845916ae4ba20bec6df18163fd40be4c5991264a02629c683181530fe06d841092bf30fc6ad8c528933264424c899e8a7b14f44e28a448a7b11a429e45878d7605b47298c588a7b0ce48f68a4481e30ce42c3853d01e21606377857b0b02257a078c33901e2161c8258215042e3bfa078c3390a7a1aec0558ea923da03c4085929f08aa15142c285571e2d2f4e079915e8a7b1994078929f17a614f48234bd389da02f2055c6cd0155161e2a2858691db23b448948bb93422644453899f1fde26722c3cf7306723b94825819301e206b477f87b51be619c42c38f1d117615545824b578d561a9495e8b5695372a6c7c44a3f9c9a3c52078c0f10672411c2768f4d14ae064c51f4b13969207cc6574a3f867203c42db904709da3d3494e8a3f0a8a162c2ab83f32266095251fc5450de241ac8058fd1263a33447bf8a3f01b503c60788469162503c619c8f1501e23b92589cee514af085464949b1824a411a460c199027a418a2a1d00b23cd042e69d810a89d70034009909089532c4c0bd440d918209b20d8c5431e55042e73a810b09d606c4823840d01b212a47b38993a34a2ec24b8ca830a924b9a49dc6bb0d722a0c2a48df08cff1acc69986810cfe40c22b9d3530ae521ce5e98c52843b24ec4398971136226d410e8992821739ec08544a98de6431c75784a9066e3bba085c1b10a261bcc275810b0d721a046cf410b89d6295c0b28d2f021606c269cc9bb1b9d34ce98c86b29a5f39ec5434d2b8cd240da4b3c4d9099e259a307c5210a3a183c85b4d29804e00b410b92088ec33a6c80c9020852b009c3b04115822a412a0a4c0650082073c3ec8295003626ec0a484a29a1b19449914d0b839e1f649944a558c3e1a9c66a439b873642b452a403b8aa200ea684c6cf23b933462ec8e8723ed32d686a885280d3009c034466d8cda176c2c64ca58c0a482c8dc4c93841a085c06d4c5d9cca31721ddc0f701e6006c7ef83ba98bb08dc11a8e6b0f6917c633285f085270abc1494c5b801a004c0344c3793f63eac1d548dd9ba6237259dcb3b1b960e546f04c318d9a3dc24b1c51f1f8d256e4b1895a97d31b1c42647e99c4a1fa24adc95b07fa25624b1c3f707f2258a59fc0c70dfd251e82592ff2096410a192cbe91bca0ef46f6431f863e251c1924acb818a1bfa34dc6990d36356234bcd510d2e354a560cfc915821b7a364c6c918612a460aa8bf48dff0d4c01c86fe8077096401d8e7883a70d4c12c803b03a5019e29d85351aad017e33280bc804f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15420acc671042a40342a28f2b02a6354c00682f7139e0d340ac41538ce208542a28f2b02a6085473f86fd04a62e0433686711aa6003410a8e7f0b1a060c9648e4d070a088c582466d8ce2354c00682150a8a163433685d9030620c4806855505ee24a4564830f1fc51bf60a986030ce2353410a8d53003a003476b80c11ee625cc6968a8b1a6a2ed46668c99198a34dc29f875702ae06ec03683690f1635441e180c70dfa35146a58e990b1a19b42ec844f08da45b24b9c1530b3b085473f82550ce2354c00685450b1a403440a83850b3a273a1c2c5451aa60854338858d030645548068d4d1dae3dcc17b854d1592176c8b883932051054e3388d4d1aa6003400482151dae3dcc5208b4915aa2cc45a8815502ae054c9608b1112e62c7457f859d0b1a20c440a91490a9a176c1c28b5892e73dcc2a28b1116ca4b046a68b51042a3b5c5a48a410ce20abc4c08b590a1616343368f2b106220542ec8af50aaa45244b98dbd0cea3c344ba4aa99ea63b1c5548b56970334740aa8bb496633d2459c4aeba1e20cd48ea415982b2145c6f181551849145e16985f523aa1aac35286df1e523aca02cccaf162600dc12c80590e1e1d4c738821f0a2e438a574c6ff1bd92aee6a68dec86d30d4401c838906d12ace5fb806f1a9e37da542c0a30111154601c855103e6438a0acca8502b2055460e4a8597ca055c6ee437988da11d41bc8dec8f53031c3d449ab8bd63d62014c025004200a456349479b863c4a46ac53b0a7e372242ac989123e09e4447435f91be22bc42388e306be2352257cab31d8a2acc1cb84ae906b39d4633812d15d6353463783890ce2151410a858d1e5630a486a8215187607cc42a80a3170120c610a8fe08f7339d462a475b8eb609423bdc193128d0af641583a3056e2b8a15cc2bd1ace0ae21dcc55910010ede01389a5091e09da1dac3b7076a0ee43bd8e751c151dee1db83bd076a1dec5f947af9cee07423bdc3b7077a0ed473790f2876f301c73a83b68db714f496842818db20a02329c0270f110616379818485a71b64169410182022f4a320c0992549167636b859c8c7f009c5984097891a025a319c5410ca5179e1a6863281c3039407044318d5a10c22bfc3cf1a31035e06b933485031b6c14044fb8dce13ea185c30b0bcd15e62ab92128a9b009c00c41858d0649e20aec1871809006692f8019239a27aa071c48b13c9006632089ef11022e9492f84ff03560ffc07188d90ef627c400c89c105922662071c999110219044f783ff23921f1c3f6873b0dd6497c97e822101c6189c362862913ce120c4f28f770e4a27c474889d281c7133c440808307fe19044f786eb12f6023441a815123921f1c39d87c90fee1ecc0d5925f25fa08844188ba502ba27c44e8931f20a246fc4e38c0500fe3e742d580e501c615340c289e508e61ee20aec6eb0de217742b3857f0af218fc32789c7056a0acc0ae4641a4be12fc97e463f826204dc4e983350cbd12fe2db906a80331a4c4d5863f063a006425f92768c7f2e9431f867b13a60ccc25f80188c7f27ac44081ab099a024225fce49174a4bf43d7841f837e12fa00cc69313de497c97e8221133222044f589d10356006420f831d24ee05047e58c0307ea0b044f386410bba15fc2bc8b9c803322044f581ab0d2627444cc89ef24be4bf41108ba5150a279430f84c923721f1c3f6863f13d22aec04886c500323c9255dc2e5063a49dc9768e9d05b230e231fc34d0d2619e4767831d24ee0ac415285dd028200bc5e2857f0af23ffc31f8c2e950b22040d589ef24be4bf4110848313ce18a41ff8019138d107e44089eb03561a4c4f78a1f13ca107c3ff91de883f22044f581ab13de4bf492f841f18060fd416087b98906279a3d7d2fd03ba1b3486b477b81e217de378835c8ba73dac11a45bfa3ce1bc43598613154115ce2fb83aa8ac734ec48f455f835a4242257cae907222b821c0c9ef0dd627aa1bec9eb081227b21b8c3ad034316fc6b88797034246942df83eb0aae177a0d0c5bf07d6155c6b88797178e16fc1f585570bbe16fc1f5837d1ae21e5c0d0848f24be498c9338efd0abe158c1b990d7091649b417089271f3618243dc87af0ef61fcc6508f410ba62adc8de89da834316fc1f5837d1ae21e5c0d085630abe435c1b9925f24c6498477e926d05c212bc7cd8a850f5e15ac3e29055111506862df83ef013206740cc83eb06fa0e042ab85631ae206843cb85270a4a147417a8769043206fc1b89267003612340918927157630f462092b31816198462986850ae53106933802f01ca0a9c4b58bc500020a7261ec5250a3a180c305924b156d2aee2df83eb06e635c43cb837d24c6149428e856307de06743b4926d1f361ee43bd892724ce497c0cc85570342149c808828b188210a4629924b157630f2629cc53256530f66cd8c4b072236e25e3c5df0f112e0e180856320790a8e0d682a28783183c7bf402f970631ec645802f078231a25c1c02f18d2322c67a83cb078e3212576c5451ac50f1e28580a1804e1042017cda117060284576802f1b3e2f1c1e38c7a978f02845768cf51ff6009c5e340a1987a2e0c6448c8b014231c41e483bd18ea31ea67acd3115da322c61e8b8319f232242ef80a119ea31c267ccc8b170633e46d0cb8319164c441e88c849a6336846988c689b43) (ReplayFast.packedGroup 6 0x36a037c1231fd501ae66b90c080b71a943558f0280b30aa4842403ba0ea00348784025825a00ec5a48bf51a5a028c5fa80251b92055406f8b4900b202e47088201196a1e2c15b82ab088a47446ba8ff30cd234ac89089c5117101660358ce300b2084c5a4803b0042037c05c8e11041232bc2a780371a5a023c0f780251b922fd454880c500b61c3c38a87131ce21ccc38e902d01120b0c0378df71732326c86381c11d361d8470390cf1c2a032622c8d2a818b037c6e48a9117ea2d240108e110a9e00dc0dc8afb072e37fc064871b1ce240b416183d71bee0d5403786fb018a031c84c8d748193022403783d71bed01ae02c8213169200ec01080b91c22082465780371a5a07bc44f860c80b3084c5a48d2d01462fd2012c03b00b2094c5fa802502a2055c7068c2300b235ac5a48bf51a5a028c0478253004a054470a802710ba0abc8768d7480b301640968b4880b301640478d2c80b32fd400f805119c606ec5fb802502a202e47088059195e0824696820101463d9c7a38425059e2bec6f68d750dfe03140648c671c0e00c4229405997ea2fdc69681cf003e014467180a300b1009601282131692082465780371a5a023c0f780b91c2201ac70a90b10cd22fd470680a301ce094c45f8b97001603a43a5910304ae08c411a83371e5903a600f871700b62bec557835680d72fd451e8025004e34b404782131692082465781ef0172384405180e704a6194442e88bf103203a4035806f204e37dc1248eef10ce0cdc303886881d3007c2a780370372022438d8e710df6440c81680c304ae0b0c147814f1ae9039e00f80a3011e338c5fb860d0e920222012c025007704946334025825a00ec6ba80c517ea009405c8e111692039c12981c7038a147c29091d10016003411b82af05f20a4c3b587350f2a3a2c0778e0708660de477c40e7969200ec6ba80c5037a2fd401280b91c22338c5fb8d2d011e080405180890e3639c43068caf01ce095c2128afb15d1039e7088d2d19c639c43068caf0ea6023c012821f0a324bcc01c83b11bd900ee5fa80b90076262c0e3923f19c62fdc696808f01cd00ee5fa8025147a02e4708823b04a634b46718bf701ce00b487e83c1016e14846578119024e37b406b854f03ea068c0e9803b007e030c2cc80730035039e0dd80251c222d2410080a301121c6c738860d195e32047568e0715f62cfc6f640b99ee608546a98ed71cfe0024006801d0476054c05c8b4917ea09ec9608d2d19c62fdc05180890e3639c40738d7515fe32bc2a88aba81cf085476b80b901d238545fa8e7f04763dcc5a4827b1a5a028c6a9801d02a64b045fb80890e3e1ccc0ac80c5055e039a074c2151dae02e45fa8e7f04763dcc5a4854504f634b40518d53003a054c9608bf701121c7c3998ce302b20034004866715d635d406280e903061872074c667147a2d2411d86ad0d4e3acc074805908663e242dc91f684f7085476b80b917ea28f47b98b4902b2054c6a9800d1cfe03042a28dc9052205ec169866705a234b4051827b1aea0aac45688451626435478e42d39c1a372470a86bb088a1a6446942d1842a095473f42918172085476b8dc9147a3dcc0ac81531aa6003473f85450522145c1bf8d75055643543338bf5169234b4051884501e23b42148c0b9042a3b5c6e48bf51ee62d240ac81531cfe08ec6a9801d0012030470a84451a5a028c4288caf04ba42241618d75052226ac3b58d8f0e422acc04440b99ee60b4c56a836901720f343338ed281733dcc10a82d315aa0da49608b11148205640a98d53001a00245b684471d962d541e18b6516b202e41578b1d15fe2bd418083db042a39fc462816f06663d441688b2081734b047b98b1102a608541c28af50602230c0b783db017217a21b4cf7305a62c4410a815902a6030459c836916da2b6c2238385119a1e340c98fb51d0617a21c2c15902a6354c00e80091ee6097484482c313562c721b4c2151cfe0b4c7b9815902a615141b4427b8a2e43c48ea817b04f50da6333836916722b541c28459079b0f345b2427b84460c3c927827a870b199c81b8a5d163a03c415588ce86d310cc21e86210be62d7a169cd53001a085473f85450ce21bf483982d306d2145c87891d515d63424748858c86d3354c004800d042a1bf457f866d25820da42ce8bb486d305647b982150a8a3b5c6a98009003a19c46a6866d25820e14223853f0dfa00341698aff20e6002c3ab8c991a6e33340dc806d06d22eb471d8bb1018e16342ed859b22a2352a3abd2c10b3919b66a68d530012003410a86fd15fe32cc0ac8ed70cda378c5f288d51a3a329c6e88447014607cc529466d842a39fc12a8d530012003437e8aff1dae1d5c33692f68eaf3dcc10a8d531cfe054c0ac8d4d0012003437e8aff04aa030415b8757078620d4428866d1a89214605181f30f1520d63368cba8f1722b43c688508eaf2e4c5ff8bb503e60e2448446fd8ce208542a28f2b0ce208542a2900d139d0dfe2a282150cce2aa20a9c15302b3030441a4153842a39fc6a9801d001a3b5c2a28f731a9a19c40a9815925820e147698aeb1e563b5c7b9837f15aa2ed45fa8b9f17262ffc0f985510712323a1bfc15716ca38741bf8ceb197a35446be81bb00da07cc0518aca870b2db46128e231a4e33c46ac80a300723cac66081f31202)) (q (ReplayFast.packedGroup 6 0x10c465c439b9102221c21388890dd612dc1fb8500872f159c42983970246299c1cd846b0782120c975858d0b6e403462d920307560fcc1e6c02d13750f064468483110a18a4245888911022a4c31f83f7078221321cdc397090622142458889111a214c2b3888108260e6c1e0c2ed10dd0e6e31486eb0c9e1ff43db847103020fdc4264397a23a40340c1858d111a048c62d8a6710a604b444183c1207221e41758c4d085e0e5c1cd8c6d10e50f062db849108160ec6016923a874f04b42a0914b0ed10e6e09190d518b640340c1812d2102220c4408921072f012409685b7192631345818a43093a11dc24d86df0bb640520d4cee31dae002434b415f89a206a47df8e2502bd0e160728609005d0da6190828e862301247b5823883bf002c8834067a556019c1798637070a336430a8f3f0bea0c440ef84c30b76342a188d2ab00ce0bcc31b838519b2185479f85f5090e3e142f381e882231bbc55a406782223cfc03390f1001a2e5a088c11100ce05cc79f8813090e4aac17986370c8a0e149788369062233fc68d8d1f1a2e2c1c7c2853704064114689828f0aea43fc00e85210399019e033836985324aaa033c3690222000403192ab1e7e0bcc31b8645070a4bc41888487091a347467f8d1b1a3e2c1c2168f8500ce080c68b8d13208a15d4147801d22290e161bc92aa86d33cfc14b8549261d0446088800106860bcc955837906d2355a1bcc20d1cfd04460828f3f05e60e1436586d502220de21c2c10525560bcc31b8027067a0cec0d6911d1dfe47bc37791e286d33cfc2fa83690cc2041417980010fa20d0c7e692ca86d30cf419d82a121fe1ac41b4437f8686000419e411180920444424437980923cfc31b92cb060e0cf419d91391b7a0da60d684ea8623009c42c917323490846024831104210d5e6158bac86a30e8c64a882a869f0ab45e282b718862b741ca8c44855b0aac156802e869b012407980f702ce34e21a5c48f166d0cc60248cdc86131b4c184431b940615ac2018be8863308240e081bf03750c4e27a84f28493012412442a5809206b496c41fb912a404a0fcd05d03e301243788d9d0bb907be0fd830303f607bc6fd81fb02460a940fc81fb005a07bc0f881cb0a42035c024802702523dba0fcc1ef20ee07ea0f8c1f103de07ec01381f91a1e34046168cf3214e48245e041f5804e17a20f8c1fb025a07ec18181f5062624f40fa81f1195a0f3c5c843139b6e07c465f41f583f60c4c0fa81ff025a2e1a189c1f503fe0a946518313079e327a189c30303f50a9609681fb83f60a9418983cf11b90c4e0fd81ef062608040f98ed719590c4e0fd81ef062607d476b8af2862707bc76b8b46854b0a940fd831303ea2af2189cad3054b3b7c0fdc1fb176607ec15281ef1dae32dc76d41fb854a07bc76b8edb03f632641e78b7c85c317cc6c442a5957e07bc5888ed7079e2c22144c2090c1e072a06fc19907b60e9a05dcd25024a43a46c880df04a62fb46e082e1168202ec05182891ada0a9443742899eba43a401885490bea43fc0ac8e5881bf3d740f78cdf01be2fb46ff831316823adc05192cd051232ac12b92431bfa2ab46f38a7306320c6c1df43198092152423087451f210c4e10b91131bfa0a1c65540df99be36447ae81ef17da37fc2e58fd3042e32ac5a0803704b2037c16182c51cb235b217cc02724cd05667e081dd02b10b866928f5d042e084c7f685cb1b220b8497c8d6c85c3444c7ae821321d200c42a485f521fe056472c42d39b0e1e22132d03d20f20992168c5b7207a3f0a147c28f0f710a66013911c852714c411c868905310a46933860b091a249a147cc57079e2dca13dc0db0f1109161068f1c811312040444235804e2182118c3311331087e02485d283a7018409741bb844629aa0dcc5b70af240520cac12d161d0566115822919c9054e111831303321efa0a7c06100ca31f2093cd0718962e1208ccd3f048a10ec6a340ef944629f2073cd431a0e351c8528c32818716dc208408988ea0f5c285806b2632336485f40499cea2e2451e834f0696039c024406d8c5628d2024c0270112030c1a7834d24da01b42b387d906320314162852320e20122061c06d0ace2bf2044c06d147a0d3c096808914660e542a64089825a1b74368806d0ace17743ec82590a9e28f429c835106960d341a7819524ce208c936828d011228bc5208a3720fe201a044c6dd0da201b42b385dd147a1f64499839501461e4429a406d811201b451e834b069e2fc41cd4089947a20fc84e8027023101be0308065003501b65c48089213e28f41a887d90dba1b441a6802700de03bc08c825300921e4483883cf14323dcc5308ab9148229fc06182b5088e01b452840499496012454a41198fb2073c1a78c9d14ae4692037c06f063103be3ec834d069e07c4162926d14ae2432074c02712c901be10a806e8113427c0448b8881bf1ebc8a94089804e3ae451e83510fb20d341a7854501823f1c75f8f7304a6295c936926701d2022406f82c514ee28dc12c80a310d5037e3ec8a8d14f2037c51c40e98fb242cc52540e7a1060e6a06fc28f17dd031601382e081131f648578a9480df0d347d1406b8a1611641ee806b0922199433085dd052901ae22c850b07ae11d41ee847900d612ac1ef9111004e10443d386d714ea42fc358806f1136) (ReplayFast.packedGroup 6 0x1b7c17b8753059e120c0f7894f0ace49d44a54753822617b42768587066e114436f82f71e3604141718e7f03d233ec3b28b148dbf473c9688a3a8bdb044c49c4587835a17b42c3819304da412c0898f4b0e2608dc28f81c68b0f044c2c3823d1cfe07a40f788fe8b0f06b436f4113867203c41bb80270ed61d4c089878901ee03cc73583390bda161c0818f8c82271dac07b80f3067203c41bb853d004e042c4dd811311262c3c6a38d150f16350a089c1130b0d1e2e58681251a0e080c15989088ed70ce40788377004e042c35d85ed03260954899841107dd1d4e01383390d7603c41bb8eec8e5f04141524439887230d48fe404988c2152402481591eba43a40ce803108d2049416f81230e2a204407d801504aa1cbc10c80db00bd1cbe0cc826103da1f7477d93008e2b00c4337c0f3137519b66b283f707f62272321c02710c518963128a2111d2135c50a462591de461450d461b8a82120429845bb87be12d223bc47705d514de01380c285e300644084159a20217d472c85491eba43a401892b30cde40dc178815920b114ce047801f150911ee2ab847b035a068a26fc91904f2260a1f0c3db094501ce0398714877719ec94243ada086174a0bfc3b502fd0dc627089fa816b02d430f436d81ee03cc6818fdb0c4a01c462e435785363d8414e423f80220eea025ce570a45006673a836d047e00642058027035a122c242851106e2012c2858357091e042c0ba840f0c3e281c1d683d922760f84177882d17610f861ab80271462447479343ad94f600621b6c019035a121428883710a160d5c24781750cda2a1a11fc10b06ae0064285817b035a08fc0ba42d78bf2266a025c4ab07c2190a00cc35706da00642458ffb075a33dc085848f0c3e04b40258357090a0b5c26f8f55094636ac97b8bd51352191c8ec90a50a560d8c5158a290852105463044df8032122c7fd8a8685af00642458ffb075a33dc09682d700960d5c247810b0c3e36ac97b90a513521d4c1fc8c6a875b00642458ffb02360b5c2478aa70b1a1dec5ea8a8680330dc416b848f00322a9c2458f4d253e012c54385450ae50dc61ab836c80330d5c00c836d89be179200cc04b09160dc400c436ba1ea0db200cc36b004e006402589fa86d70dac8888bac86d71214245836b085610a400680150a560db41d583ac86d70b5c0258357091e122c085836b06e3291459e436b9352356452287f514910b5e37b8e84849b128c06d404b891614cc2858485035a1dac29b851d06d6012c1f283708097122c0d684850ed614dc28e836b0a66143408584df0096186c247917f0b76142c7c2872f049a0d5c01384b50946455c64b80db234a1fd410c82d68ed714cc24284df035a042c2868357091e065c0a0861b0012010c097876b225e19b428f82ef03951dae299850d090a042c26f81410c3600248b28a868a670d5c0d681750a661444242810b0282050c30d848b00120db45574533890a122c0d683bf15620db41b58199027e050c004851f075614ca1abc76b0f16059c1ab83bf02ce2aba1abc78b02ce1dac06c81170ed61e2c0b38143004e123c2428123024a0efc28880f71fbe0664027866d073a3584205878906ad1e2e07b80f31376148a3c3c6f70bb91dee032806105491dae07c80328ed3009c4164583804e333c2c189268eaf159c0f744f59cfa13d23a1c6e50e851d4e4da8a27144918ce3038db8816b02d437886328e93194413691a48e8b04dc17f4735917e069c42f472187ca128a38fc199225e14ac912404980921d1238dc04915f11c560248d488e2701247b5470f809225c237fc04914a905f6024817c8dfb01245ab46fb8092324a36fc0490ef517c602485f08abb01242ae430580920c121ddc04907751b760248cd48daf01245ad46d180922b0234cc04916411a5e0248ae68cdb0124623424d809209321f4c04907d105b6024816c8ccf012447a466180922bba32bc0491091193e0248af68c8701249a94633809247da218c0490861186e02492208c1f0124321460d809218ca2f3c04922d9174e024933a8b77012499f459d80924cca2cdc049233916660248f508af3012432b45758092166a2a8c0490c35153e02491968a7301246de45378092248a04bc049012d14d60248cec8a4701246e744a38092128a28cc04921b5145e02487a689eb012497d44eb8092390a025c049009513a602489bc8987012460540b3809202ca25ac049218512ae0248a1c893b012489c448980924a62240c049257911160248cda887b01247b7443b8092403a217c0492299047e024811e878301248a443a780922aaa1cdc0492075035602480d480570124015403f809200fa1cbc0491d0d0bae02486de834701240d14211825a01445338c5b024604a408d82eb0cd619643328487091a123c442888311120e5c443842b086e084402485770afa16dc9144211896a2204445927b080646ac3e487b309d221e495582111e7d0e5e441856711020e5c445927b08061bb477c8437096614043e4879d23690e5e024857d0aee40ac36f85d910650bae024811b10a6159c028888d0b1a060c80683970c0615047bc83a71e52155c43c8c9305d619343fe87cd0f0e0e6c21783c11111109e02486f1084d10be024854109121bdc213c68322910f06024856711021bac1fb8a4f23ca46d4423888f1106))) (q (q (ReplayFast.packedGroup 6 0x644a881ab11fe12241fa81c68137023c5c2809b09120fd4047873512aa23fc5c28ba5038f15c40e390f723e9122642c8489184e1bdc0478db31749122642c865109be178c26f82e50912159c42c808f184e34bc37b895512ae217c4a881ab21ee32944a784831709137e42c91c71d2a12248a0854509633b346af44898bbe216223ec4032359066e0cc819a88cb30dc022415982b20e4c5a944558a921542214cc730bbd0f2e0d5831a871b137c444436d885a40e474d4337a6324b2a169cf5b0a823632131cedd0ba909361298268847f133449642378ce220ea119c6d30c6a157210ecdf9046d06ce28d8ce482fb0bac815859c82d70a345e24163807644820acce011bde0e345a540a9964a02a44db40d383b22f2a04dc48b12a102664df891c812f241c4578321121d01ee6318c6707a22dd201dc0270bea026c19a82a1001a034c00a86b11b52026404b81630d5a1a9c01d807b094615240e5815902d60b640bbc59d01b105ae35b8489043101ee04d83350d6236a404c807b0e9a036203dc09701360cd42fa82a101a600ec8808fa902d603c416c800d0d6202642a4825300f60f6c1df416b8db2494482f403b85de00ea0acca571541026e02d833b0136025c03390ed0a92026404b85f502c61ab435386210916030c20880f115921a5c2d282d907b6093204dc0990d620efa04bc0270bea0a7c00a86b10ec2396404c86ad0d4e026c30c86171f6603c40ac816b26720eac292809682d711e430741598bea026c30c8fb301e2396404c81630d621ab435381271b4a12d4289809709463c0c61f412787b6036204dc5f5053e0054358876101320efc35886ad0d4e03641d583d90a3e05f204cc5f501320a840068ff0813317d404d800d066a151c02d8099221e3eda04dc3350bea0a7c03385f50a8e026622e862080b7026c02d8ff3013104667858f0902ee1dea089c027175d03c635686a705d5026e04d81ad00b6026401390e90a921b6c9ae85ed02ea0cdc35682f5257e08240cc813f0b7a03c42df899281e33fd438786511761039e0d6871318b9026e02d809909ca13b435886ab21d229147f5904b032604fc3bd90690cd22a3c7fa84810756194471d405b80b60ce404c809b1eba41dc834409b80b606fc29e83390132026c37786ab02323944732877b0962044c834409b80b606fc0d6853d0672026475780e7222641a407c80f302b20954863826301b21a940b3851901363cfc7fa40e780b603c40df81ad0672086403081231545016e04c89b109da2a3c02d80e71362026435586110902170c0c4405b813215244d886a50d5613b407380f10672009c75f9075001609540c9805b024e188481b8ff50902340c0d9405b8d56149c02d8aa105a5049e2bc89de8233323406c40e7867202640d680e702321a7c0bd825520963d2c3558ff50e1e170c188411f89da3fd208cc0e7013203e4089cff5013703dc07980f90672026412a8f5d02b2340c0898f5f1cca08e404d816d1a1207ea089c23f04a9039e04c861101e21bbc30a8aa1052a14f45d6409981320ce407883770a7a009c08586bb04aa44cc3af409988fa044c013809901ce05c408c85992349046604c80e708ca046404c80e702e20f2c09380ee82330264073817108fa044c013810b023e3f1c2cc851f04ee049c681823308220462093cfc70a42147c1b690fe823f026407384e508aa14847e340e781ce0264276802708fa047c8d283cb148a042c7768893024e351c15a8c3281cf02640b58337063a009c23e811f234a13b427283cb0216087407384ed004e3bb47a68bac81cf1abc0738d7f258e18c42148a450fe9039e13b80e682d7047c013810b079611f48d28b2904ee02ac0b5854519b2039e20880e682d70f2c87c9068823f044c378809909da1a6c1ae409981320f2c2f6811281331aec0b5871b02ca026408f416b8d7605ac0b2833702260f2c78d847d1f8e1474290914521fe3e44222409981323d7a33fcf35048111f608983cb08fa1aec2f6816501e603dc73585228bdb06b40ba913f03321dec78745878dde19fa23ec47d0bda13b42c345eda2663d9a23ec47d0226009c7768599a0463c5223ec5c30a721aa435784e51ece0c044fd87db08fa16622c3ca45075d0f2e1e586f1022608541ae43cb804e042c2088113042a084c0928027021639d444985871a8e30cc6928b0f1a8a111c1e58d4109da27922c3ce750226082410a8213024a009c20689ad095e114419c8dd5056e0c04933445186024692206c3010a990a9607b82a4838f114449c80670819044e0e3811322dd103654e88fe838f044c73f81c683d33cac4e741c78b0e1d4c2f68113066e1b3436786ef0d5e023c0e281c70016003428f8521046e0a8440b82470eaa42946618929035a10340f4459984c2166435947538bda161c08987530d52023c9688bb08ea7044c2f6808f0d6613943a941eb89d607aa3a9d2d1038a071c005851f075638ea36fc543066117b608985ed004e21646978e7f217117b62c38337022617b436f87530ed623f403388fb051a2e823b5c1c70a3a07140048e7f03de019c0f547538b0e0cdc40987530dbe044c246894c8dbf044c013885f0ed6044c08586df12a11dae08984330ea64b440e281c721ce003429088648ea7445c3fa46df822611442f68587066e25344aa88ff09da) (ReplayFast.packedGroup 6 0x12e02780f70396147c76b80f301b226ec02540d382e205b412a8e6b062100ae092802b01660ccc0a080f301ee06b473587770ff2455c34484c4805702cc199825501f2000402d861f0166050402780f3003206b401382291ebe00ac27580e707a6034c3c480ef9dae036a073cee503dd034e6878c390f0102ce8b7804f824a0774073804f035a03cc07b80f90165013e0b281dd0246013c02d80d3000203e40779053148a41ac0fd82a5105615341a682da83f7048c07c85f920da182c14189ac82cb0774091804f00b6034c00080f301f203dc0d6816520a641ac0598a4503f649dc14189ad05662c9a0fdc12313e20a0c6ea40b3937602ca0b2c1dd0002440479f80f9009e016c9808123035a03bc0b28445043103be0ee8001035a045c07c805b26160c4412a802703ba016c069800100ce0cf480d90e91a1a03ba069c0d30971039e08b84870929034e07980f7022e186c16b80d303f609c44b180e685af0b5c0ee85970002191400c802708d20edc4538991134619ec3b544698c36077409186930002013c07980f9035a1bd424e8f3f08d2147429293011fc911a637a8469261619ba234c6f508d219be8f9867288d31bd426184690902036c34881430889186e0ee84870002191402780f301f2414c4cb85b7076e1b5407c8019004e0d344cd8e6111750b5e0ee8487022e165c00086450c3616dc16b849594b2125230dc69303ba00040b985970c8a03cc07b81fb20d60b5e34980f905ae1324373802713460edc28087cb0fc621bc3ac896e8b2f00644d044b980b6269a0eec05b03ba0a942cb80f90c3e045c24a89a90971077630d868703ba03dc337872e8e2b06ac44646878b2e4cba152c123009e0a9230dc123009e0862152c2191f0a041c1524597824603e402d861f009e006410c8a45022e124415287ab07461c542918597069247641b342a581e603dc02689bb054912e62a68d0e892b1a1c5e5404f8e2a013c2914283803202820b3c019004e1b62027c05b009e006463980270332065c3bd816501f2050c07b8e7302ce12541418411014912567278dc4809f048c07b87911fbe050c0a0816502ce066463980f91ce603cc00c805f0246009c16b804f04ee12e44d388bb10de121c8ec8b66809f0b5c185812505ae017c08b8123004e2bb42a28c39009e0c2414d848701de437c52c8ab7092a49aa258c545257e12c2190c02723490b46190861a83c300240f041d398e60b42081c10303a51e460cb87908f3316144af45198c2e1462122c545048907fe17781fe8f2b147459946fd953e41e22a0c5410df91e4609f88c0860f25fc43642d994320b6418344438916123c30f44358886320c632843518fd110e92e84431c71174e5378f8501b506460c8819d0ba51e3621f87a8833f067c7df818722521f1a3c5c6f1147e1784309928c8ed71334780475f804e35da195c32b1ef91d4e8c984a28e9b0cf402d833a8e87169c3a1471b98e60902382c97712de0ba44c346e9967a142c40d42d585aa2ec22fdc4110b7d0b565d685fb1c75098616a826103451b6e33888208db310441df46d3a25e148a32bc6d30fa2195c16f43ef8136088c2a640779376006c03b83ee8be717cc79c407780ee068a368cd5d1b351b3e4a986cda1aa217a34fc0272319106e013809b08360bd48c6441b97561a7c20d86968d3f009c34e808f10be06ac4a9840901360bbc16489408837009c04d82ef011e1a6c34e82e500b61cd45a687050a121f243fb894112a615ac20d469d811e2542119c6ef1f0a08cc68592c68d371ba44a9435b98e60d6a34bc08f12ad1a3603a820102fd18c637191250d39186e09b901c8c1f24fc4ae460da18e0f9421d45fb8b46199a2f8cddf1bb60f445f145e3813616fa24fc5410611011e227847521be127c83e80470a45004e23a907d00263be429085fb0306278c19845d581b6469a2dfce75175916f62a285a58aae0c222d0c083010a22fa2ccc63f106e237a2c5c61f23b200ba2c2c2b3056200ba2bcc20d0f3102d62ac860d016915de292851f061105660ac8e1a8aa31b44347849c8a8f3b241e0453d8662146e1e083088a331bbc75e417d8cd619640be451386620c22182c05b09dd08fe18285d28293052411f892e860f0bac183849c89bf434c49884d312491226013885c864f421c28e8a6e8613162c639858482031a3419840dd801a03740808c7d067d09fe24684871df108765bd8c5f079e31e20d8c21d03621d0462441b18362314210ecb71189e0f4462841ff8a3a149419341e3952e31cc7bc41c794da00ba0d8c3cf16e1026e01381ff0136471c79b83008137122442c81ff038e026c697805b238e194410e81e3201a186c20581b104fe1a0c75e91c105d509fe27884830fb506c6244809b03fe071c10e81b10ca234bc8e3900d03c6186c359868301b20f5c4fd421d8602471a0ffc09b1a5e42e442c41c7813634bc42c86510dbe177204dc85901361bd48e38651038e177437a857d0aee0cc413f83090b4208720e3c067013712241fa8859238e023c04d843312aa255c47f8605038e254437b8019256e2e9445f836309aa4d6c2b88e0f0be22fca0e3c08f12ae026c047895510be06ac8dc87c90f3a23fc24483f5038e07fc0fe91b51749071e047885f035623fc65285711749026e5c2808f12aa026c5d2808f10be)) (q (ReplayFast.packedGroup 6 0x2ee41b386e10356096c7fe8e47063a16140aa8d5482af0a640168f73025a048c01781b31b7604a40138d591c8233040ee87890a9a01840e092670562378c1298c2519e209640ab8e3f0e8238541c880271c6e07ac20841578966055c84888c483d700bc013848b207e4a247ca892683bb0a6418041b3804e35642288d590ca2026c6dd808f20d6417440288f88317401411281b28303483423b416d85120024580416b958e304c7534165865e04ea0aec7990fdd05260d380830e85051e639822103f101ee03d805b00f6051c00c84de828f01ec00c807b19ce052203dc14700f6180445984d91255051e03d848b114501ee03d815d123101ee03d84d50916244a03dc15d116e123c458891d02ca22cc25e88b502ba22dc259836302d622b43048147025a048c682818517a201ec01d82a71775051e0b584850de63e84341816d219a17fc0a385f30bce060c1ee83a282db05ac3798fa107ae34140c284310dd105ae888818482cb057424588b682bb133c457413b8dce057481a411785ca03e6015906881ef19940f18bcd0aaa154c07840f389f22de48cd90a502fd037e0158019022e0c7409d89f5134203dc3e0878501e600044ec80f9140217942728a0d0c16037a07ccea3203e0a2c79f89c881e703dc3e08785003226840b2813b022e0c7401581ad01e605d42f2814114022764751901f05162724746849081e7006450580f70f76200c4d0813b13ea045c18e8027111212cc8fd80f3141a3bac33d89d9066603e44a840f3803204ec4fa89a10c12045c19c911701e60fd497b40f7803203dc00c89a1027627d4305816b096605b400089d90316280406fc0df003200044ec89a102ca04ec4fa81811392298c14689eb14da0d8c5dd4181805606b40ee40df803200044d08165027600ac0d6802f03020a9c5e280df03bb4aac14c926881bf204c34c829d06ae149c29080df25ed062e3f8848713f90606015802f003200044ec89a102ca04ec4fa818113920a345e28e9b06ae31320c0c001005606b40829269154a30244098b6082db006409d89f51342045c18e80271112282c07c8951066627647fb89c902ca06b40159269003204ec14c8c3881f302142d680f9233d05ae00c813b13ea2684305869302ca00ac0d681750bca17b40a08a01061624644ec87f113fa121c505861f05da36d20b2c019027627d408b831d005606b44d0805b141a182c0b581750bca0504500830b077627640b6816505e6282c8f8880d0f42125c2098a45086d05960b289a082db2834172861f05e605b44e4416b8032016c09d8117035a05a40b5861f26024ae417982f5123207ac0f7416d830228020b5c019027627d44d0805b141a182c08b8027111205ac17a82ef141627247fb89d90666254404781dc82d700644d0813b13ea016c506860b022e05a425982e5063a06b448c816b02da0bcc0828a0b031607ec10389d90cf647c440487f70c9a15c44f5420789d60ccc18a871304c2432a0fdca0b1342182c172831d1252189c28386310b5a19ec4a8833313b1062e00c813b13ea268402d8a0d0c16045c013888903160ccc4a8809b03bb02145db418b82d605b4145805b00320bcc505811702d212cc09d89f51342283430582e5063a06b44ec867b23e220243b882b882db006409d89f51342016c506860b022e06b44e482f7000227641468bc505361a6414e85fd028e0f9c124416b8032016c09d84ee82cb2724916816a8277016c00c8ce7140204ec1728117063a009c444802b035a283433c89eb134205b44e482f305de282c48c80570ae2062c199816513b1062e48c89a1141a0c7419e809b0282081c0ba874f0966486a0b6c019022e04ec4d08a0d19ce280433c82e5063a00ac0d6816d13b200040a08a0b19a605d431584b30c6105b600c8ff702d9059645e81648303121c1d289fc827704ec22c813b005606b400c81750bda3c3c246845d1ee6246450589eb0ae2306a09dc02b035a00644d0813b02ea17b4787848d1232282c4f582ed0ae2060402d8cd283033dcc6dc413b8032120c4fe8117063a12cc27684e3141a280433c81810666276409d848d003228344d0802b1416334c7758629005e202440187f70efa0bfc1538f448303006450689a1022e0c74013888912a20cf404285ad0002282c07c8eea822f00644d0805b022e00ac7f5814302f612cc0d68df31e9600644fa8a0d0c160f1450089d90056060424386bf13fa10ac79f841521e237620c0c9f5141a182c33e8a0b0c3e3bac40687a1092e104c5228f12822f045c01581ad1e9605ec00c84ed078a123422c845719a6372c1e78de282cb283433e8a0b19a6451c775857110121fdc830848313f9045e00c8165022e05b62468a0a82cb00ac7f581ad003227d488b89f5028637cc7a5805b141a0f143058bdf1de62f9a08bc019035a00ac7a5817b134219142768cd3078a3b445f340f38032009c4448645063a03cc07bc05b141903ce07980850b5a1a4c1a1801913c203dc35080f98eb6202a07bc6930686006419e808f096622f42638483203227f4209862901ee1d7412840f78f6e1ca4238818b030202ba079c6931272254430380190b420d0c8c58be681cf269490a8a1281a749fc4d140b3a4ce16fa027ce271e421412025c7890b7d00ae01580b3009e03cc07b81ad0396147c025811701a5) (ReplayFast.packedGroup 6 0x2d342a68999265e04d44f5837d03560b248e489f10f921f1c02d81530ef21cec46c89d319421c940ccc9e70906279209ac18f0a9a2d340c5932f133222044f7801911b204d40a989d113e227b420081990916279430f84d7240d04d600c932f026906660c789ef031627045a689cd0a9a266414689f11fee0c644e9418f939a0bd40c789d3110227b40cc805b0032037c4f8837d035619ec836876a833315347b389cd169a066444088d9031e274c2a6840d03b6086c11381c109ea0ca44f84199939a0834206418f8a9a400c5a64153a2360cd4342818f0332054c7dd8da50d69062e4e68b4d0a9a062c17789cc851b07e402d88d905ca2d342a6831905ea27bc09ac13513a604dc4e0828d06023d9c0e7821b05fa0b1a0c5c1bf0382075c0c541f9974a15345de854d18e620841ad89eb0a9a16e463981f91042479c2ef83f5072e1ddc31f89f11332270416489ee872f27c44e98391933227047fb89ee8717009c0ae9266870f251c147427f98b609fa1b8c4f3155d0a86293855921d5079619f81e5051d0a1e19a88ea8283018c0a0817284f7191c48e426b8b4e284a100c69b12a9032673d804a817739d402540a981524d44150404b81760dc402583010a8a2bb474a85a4816f02dc212827a8177012c1b880bb1a9a364205dc371009634a42a282e5017610942ea40bb80960e1c0258c730191012e2ef85bf0b96012c6fe8201265a012c7b3826b04a602ec6c8420186e216fc05b891b04022d0205dcdc10176268a064c0270165012e02585bf0b96009c0648dc117da0a1c5a080a311150326135804b0b7e009c93381c1017636441c58c5f056e0aac7008d6d01920efa1c5c0bb024a364205dc2b30562380405d8c5e86e316fc81e838b06e237f42ef85cb123608043ab851516810dc62df8027207a0e2c3c48391025a2d041c5903d004e09ac2df83710bd10e467b980db207a2a6a025c02700950a1e13585bf0a2a085c1298cab1bfe37f45f6828719bd0e2e1038c73042a364481e80270b7e499c1c3c05f1c020ad415982a918be37046b680cf23d60efa103d03d040e16fa1b8c05f1c02030462f8bed055e0adc6b68dc102da094c1b88cde84d70e1c13585bf041a026a135c5bf013609ac1c3c38b1bfd09ae10b826b070e37fa135cb41195616fc3288cdf04d609642df808f17da009c42d4387871608341c3438b8b7e37f42ef8156870f2e641d743719956086c2df8027014607cc12c8f67109d06ee0f281bb03190d9e4bc8b8b13b505be01585ec817f02fc5e48d7b15860e4c5e783d7233502fe0b783cf1b56369c1eb80be82df2f44680808f02de026c639895307f20f1c6c8416f86ce036c2bc8559001e2f446d58da70bb2142c1b884a10b3e431c279866702de09521b8c5450a250d9e5e883c71b550d5e71a8e2d087e31da18ac22306290d36440808311b10ab660c82ad178a0adc62142ffa4c23bf4160926283c71aac76841d583aa443474940f7915e09e4423405f804e03dc0f182ff0916017a17fc66505fd078e33281e308220bfe05282fe83c7078c2a986650aee149c37d9111077d0bfe0f1855905fd0cf602d84f0863f003c57642d3804e3ed2007c00f05a63fa454d430b8ab231cc12142ff9ee6444406d42dba0160e5a16bd12f17aa12d2007c00f0ce20b4c37885e10b6a20c2007c2d30de217842d985b5001e3cd47b9931101b5003e007849e85a70b4c63982b91add0b4e16982b90bb231cc17b81050aee31cc7718831001a1e52169c2b918e63f3a15cc5d90dbd0a9673a80da853b0cd47eb40f19f9a03c214bc02b0bc90a260158efe84e300ac88a42618086157208ac11503261ed212dc31f0d0a018a128c6930b15040e01581ad020641a40328aa282b71bbc2c0815a847301d45bc84f915be0adc4cc886f00ae241a112c6df048101c6038807907e5081e06b854c83f706647e241eb82521c4c03741e983d22b4458d41e987120e546bc419f88264bba07ac4d1033d035e3eb8b3d005a0ebc1df80730cb6048c09680d70e2241dc2a484590e3e046c03084a3003649241f384c30c41035e59e82990602177c1c5802724ce0ad46358c8707f6222a052c0a50aee31cc2a281e8814b31cc0c192bf1aa60294418800d0dee0f0469e82a0815314ac14b8238814b19c46a9800d18e607ac54d85451dae03047b980f5257e43542bb8183106218742aa855703f60bdc4e78fe304aa035c7f580a916320294482889907de21c46588896815316fc2f483ef02b2241415b8d9901522b920fdc8310aaa15dc6a9800b18e62a6c2a292bf0bb6095428d8239061e24a20f5c0f5257e31cc2dc867103d6176c2bb8d530a8a20c400692bb0a36155412a8551139d07ae3388b83106103d695f8fd10aee1bc402d80f50b52416c35d8d531a9a002c1b8852c81eb4afc7e88c73030607ac73a85d90aee127c2a084271aa603d406c41eb85a628fa0d9c6d50d9611520abc5c9011e254a0aac123025204b47b98299005a06cc0ab8155102a3a0c3b28253044600f46f18aa303c9055614c8f7303de055403d8f7302ae0554259867f025a0a6482e88050fa636ec6ac835b177213341b341559ab2153409682991ee6055c82e88050bbe0fd43e98051005a048c0178dbb0252009c7208cc11c7e4a243a08e15070e388c0218d5b15b2051c2ee91910e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x479c02c806500c200fc27990250c82006c1f0842080b331cc2db80b30e360164537852708523b5419383d70166048c079405980b201761eb842880b300fc0268949008739d406c403f807e010c02e806100ca3f7c251805901290176021803f00c243540328fdf00e231cc0d6802b009a02cc14688f922ae36cc5918193003a3b4c73a83db00b9010e01f8c730bbe00fc03080651cea3f7c0cb84a2807f16dc0d680eb008600fc99881fa81d700b403440cf853201c40f788ff21f2152c28e829920ba20148f390fb019e01c447c80eb14e2053c4a58bc1264a0d0c0b7844f0c1e1c020a7cf150206090c4a540eb8532417440280cf00e243e447c80610a96147c2ef91e721f6048c62680eb029e3c54081816c829f048c03888f9189a1d344a6814f0bee128c1a18ce717aa03ca0b6c02d062640941f08e0881d701c44a690fb024639d423540cfa1f61f4a038c129023601c413a808f102e39d416a407182da03ac0388123019e1d548528246819f39d4067416d84ea20ea075c23b21f5033e08d8129011e0b52038c1290b6e08ec067816d00ca33f413280711cea3994075819787b6466a0b6c0cf0b6e435462d811b079a03ae11d83f3034633f467790c6819f00b411d90d5241233f406783270ba614940758197033a128a075ca59043d033e083848303d63fec306919a818316dc6398241085239d40b780d900e60f6c113806f0b46051419f825481733c5c211849081673dcc41d40958246064c5918c731cea20ec19c8ed100bb05fc5bc90a509f1016621483db02361dea026c40b21aa16dc16383b0803b177c7b9801d008e005c05c8e75079e012a023cc730351007663985e31ee615146398e95044a3b5c6af401786fa0d8400b85bf003a0e9201bc45903c6008e7fa870e803b16fc047801706fa0d840fc80d7004e008c328801d090e03ac52c91a2803b008c0fc837d06c2007410980170416035c0db8bcf0b7e023c47c402386fa005c60881f906c2035c0918b7b003a084c10581b7171e2f3c0e08023214a305401b89a50ad6011c5df82c50852263a023c5f52462058c310878b230d00de15882a717ba058c5df4023803a0df400b81f90b7e009c1b080d702462dec1098129041606dc5e7848714de29645e180b30a4e06841f282a7098a2efa00ec5bf004e02d400b837d06c246ec3cd80d6802f007400b82151f4500762a2801721fa2b340118b8f006e017c60a8d53003a03045bd837d0586011c15b8bdd258216fc5cd81f304b207443a5871700ba0e246a68bf8808f005c95f8027042a16fc7da822503e9008e1be801701822dec02f8c15088e354c004816d04ba2efc16185eb055e291a00bc0470532017c60a804700462dec5e7837d159a005c60685bf03fa02545fc804d20f9011e023805f1829011e5c7802316f62f3c2a2837d00b20b0c0678acd008e2fe42ab929b0d6e0c22067c545042e44f202ccb8f00b23dcc566405986fa2f3c0118b7b00b22efc00b8e9b18190256223853f071202547494059856a449a00bcbcf00462dec15a837d0a7e41146d78645002d011e0fb838903a9008e5e7837d06c2048c566805f182a008c21984490882303c0238bf924862e3c5bb836d177d008e921837d179e017c60a853f02462b340118361171e07dc01b83b70f261e3c38c87df00ba0e245fc929b0b7a1adc322866b00b22efc0678a1907c60eba1dbc12306fa0d8402f8c15159a008c412838917f216f43358659075e0efc1f285750da5005e2de8016874b46ec05a416d841205b21bece7517d90dee02d89f0848b15dc122854525c10ca60f78e751a36344c6488d11051e23dc384428da65e0b9499e828d12f60b9e63990071e9d0a3699e828d06fa023412f8381265e041417280b513d606ac28487cb0e4e02c4057805105120b9a12fd32f267a435417286f706520e5c4bd8881003231cc11d8261011a006486a80b50bbe41743c383f5100a16bc1bd81cf015e1c8c12f439798e63d3a194c37d06524cf463986f71e9e25ea1bed0d511010ca6172932f267a006405a82611296023400c81b5020a31cc21481bf07ea41743c388051f2216bc0e7825f0ec61ca40588051025e122c88a42fd9cea38ea173c8d921aa020c4404153a1aa22047cb815313e10b1e63992a6851b0fd42144179805605e2130c1a711b1090e0318d82844f06fc030875283f302d42df419998e608620a2c1450945062e175847904c104d62468a44816b009c09a81f9013615342dc80b5044a1e1c09a854d0b7207e404d80b5044a09044f885df07ea479c36d82e513d6062c3bb9277110227440d589ef0582287c0cc418b826a153405a86db05ca062a112c6db03060294418854504a60ee205ac135016a07e46c980ee816b04d42a681f9016a1bdc7a7848f1f9d02d609a854d0b72089c11289f1026a07e4113848d13ca1bd42a685b9016a0bf44cc824305ce2442121c13503f2153411386f5091a158405a8243051a0b1a173c6f505ce22044f589c103561324965867526320244420906c85fb27944f8860b13310b1e31289e513320b1c30589f0816b16e405a8f4e858f13dc6da428d826a07e46c98288844f04d40fc933d026a07e46c9813503f2026c2a68153031600ac07c8fa9031f094c7b4418b933248dc4f741538b723f3c1204135831e27bc0c589c11102) (ReplayFast.packedGroup 6 0x2448e80b50122181c48f80e18de2003c1ae4091890624540d28009123a18a4375820b103e297c82a85670f921f1c3d9873b0b6e09042678a69180a247c048807f00a60e3c09c867701c211ba0d2c009123a1bac0a8820b20aa1f1c39d84cf034a05821dbc48b033f194c8e6827501ca002448e860902a20c7404d83290dd63ccc2658f1f027204dc3e4890f122e1eb419a819f08950976120928f0ace0fd487b400980120974329430b8f5602d212ec009090e296414a903c801b046c14289fe801320ec41985d90ce215f432c8f731cea036c0e58009001a0974330830b1549011e7b980468763028481e43a5875e42a41df43918246299409280db072216f40e943918246299409280db090e3e140e9438d89364b4c295912f17aa148a0b5c16b07863a9a1c5c0e5051d0e0e20081e4819f033c17c427f84fe28221c0c5df05ca16ec5e0437b8b8a04440c382f6836f0064060414787f60fe40db40138866004c3fa4027804e051a067c027019d0db60139314816f009c05b434d804e0d3207bc02701ed0d9e013836685ff009c17f41bb804e06ea11cc02704710da6013871486bf009c2cc4329804e0e32193c0270e690c4e01387488423009c1084291804e0a42183c02710a90c0e013896a85fb009c62c42d5804e19b2163c02711410b1601388a68587009c18342c1804e2ada15fc027105d09de0138276831b009c0c642b9804e36ca14fc0271655069601381a48497009c1254087804e021a14cc027057d09fe013931284eb009c6674271804e215a132c0270c5909860138836849b009c9844247804e463a121c027124d08c60139260844f009c77e421f804e21ba109c02710e9082e0138852840f009c42f41f7804e219a0f9c02710fd07c6013887c83d7009c42141e9804e21aa0f2c02711210786013888083bb009c44141c5804e222a0dbc02710ed06ce01388968343009c423418b804e212a0abc0271151052e013887a828b009c455411b804e2212086c02711110376013888c81ab009c4474077804e221a034d2651309018637a8aa0809b055c038403d805a009c7b9803d00c201343a08069021a05140a58411005a048c7b9803d00c201343a0810d028a052c05a8069025a0a6406b81b700ee120c24384750df22b640c581b301aa31340ee80c481ab27dc1a48e5a80ef00f402687411ee6051405a80d7021a01a4030811b025204b4091802d14b20e0c2ad851d0a4e068403b862307ca03542cd80dd0715052e05a84850a16143406b855d0706052c39081a0828b01340a2850b0b7d051e4fb83f90ecd051603480c0821b01a4026802721360a64034804d0e8204345d68131804e1142086c069009a009c84d803d038201343a080611ee60a6408683350d621aa43578207025204b40db818b0aba11d41f49240821b01343a08bad007a01343a08f73016a035c12a811b025207ac30683ae819f25ac493836701ca0da2034c03d1ee604b4034404d807a3dcc096804d00d3033c0968064809b0a64180804d004e01a40168123007a01842af896b24ce0394493848b06061b62034ce75005a048c01e80610abe013409683bf00d20364039806f07b605140f281098f86051a034c04d0532009c2288299060200f41df812d024606c401680610abe013408d81290532036403983db00de04240a2843b018a420c0f2915d04aa193c2c3404d9cea2ec201ecf73053207bc488802d0396148483b81c50252009c21e813100d200f462d92031ee604b40918299021a078414f81e9007e01343e98cb5120e24641af891d0f321bac60241e99f6a1e24126815c83c348040f08788821b00b40e5852120ee01a401e8129004e1e6c7b9811b025a048c14c81f103d20b0c086880523ae0eb40558563065107c676b80270f363dcc3f541e9805a072c2908ed720ee048c0138781091a09fc3fa88ec83a30bdc82e82e2835306a40e841d5806209c20e8ce75165d06a656283cf1671061e0a789ec811318d4044416d83d235cc6b4838f162d054e639835c82230074205815305ca053c00e8027032e22044f588d90b324cf479f81870f8a123424387bb13ca279c216811113e23e5c7b689d325de27a2088c2b90221054e0a9837b02a6065c4cc82f313de06b40158027110205b44f586070582279c24189e5143e0c747a5906c82a7009c4f588d90b32054c39387cb030e0e045274187891a47144f2415391b2009c4f58881016a020c898808b030e02344bd81a90702301405a80271102236404181a90b6e27ac0a782310602203c0a989d283530bcc5d1419d8106239a0cbc105007e0a2208fd24f023e3c520b6c1ab04c200644f5414f98e64aa486a80eb110227ac0d5814f097e27444f889ef051a31cc05a85df23ce05b44f2861f22f6343c17789c082db0a344f590d5110206ac4e889ef07ea0b044f3899913e202d40b68197063a365c8209143218e0bf20cbd1e113dd05b6259841d0ffd053e25f80eb13a226644f889ef21aa22041468c7313a649dc33d814f13d6287c0d589e50bbe479c1fa8f97058223644f391430ffe3bd47de414f81d627c425f89d3072249dc14680b505de006495740eb98e617da061c0190685030601385fa816736ec0ab8db880e3377c5f180710e8217c204ac3d7105501c61e78dc680cb030486a8c7320ba10a402680c303e2)) (q (ReplayFast.packedGroup 6 0x16406180ff02f6026c63986510482018c04780e9117d03fe0618059016e013404d80b318e6194412082f506b6023c01588bf00c603a636689671149030e026812501d2023c02682e501360bd4059835b18e6194412084b30186018c4ab80b700b206a419380ff01464cac241860f17cd03a6047804d05ca026c17a80b306b631cc32882410966030c0318957064e03a407fc1f70c86477c24440e9816e016404d804d016631cc328824100c606a417a835b0146124405a845717b1030e0d684b3016e013404d80b318e6177c1fa865104820bd41ad82ef05ca023c7a5817312ae24e44a191e112a902de04d80b318e61944120808f12ae013404d80b318e6177c1fa82f50ca2090404789390686171417789550d9e250411680de8167026c0268131041e0164047841b003222fc17a869f17560c840928485091602d452c824701ca18240e38ae280b304b4026c1eb009a194404d80910252076c02c81d9046641ac05a848f01424b4406b405981360134328906b011e254c0f5837f00b2018c14a85c680b3013404d837f0ca241ac5d5808f12a607ac0008019065a02842e3404d811e2554026808f013604a417388f9072e1b840f587650ca20164015803f051208647d480fd039e076c136904b02de43bc3a681e3128224d4117862b209a070c3ba85310fe630c4325844f0c1d0166026808f013604a417388f903d61d940318343016a02cc02c8e751b0502ce03885df03524b441ca81f4809b023c4a980b703d60134094805b064e02ca05bc0b7009a1a7c5d5805b011e254c09481eb0136122c37982470c1202d4048856b03ae01c447c825b1b72030c07440b7809a1a7c5d5805b011e254c09481eb01360cec34280b709161bcc12380e90c1202d4048856b03ae23e46dc80c3890a0a0205bc04d011e016c1938953025207ac059c69d011e080434f80b501663c8423e40b38136023c05a80910ad6075c47c916a809b2eac047895303d6030c34f804d003223941038070809b030c34b869f0c0e07ac04d808f0d3a013401581ad02323b44059803d016d013634b808f117e2394193804d0c79030e061869d0d2e133404789530dda0c7409481eb013602d4048895b039e075c28087c90f8e1de43f681a5128a0844307848312c218bc07f82cb05520b32108c31d12d21a820d2c6ed0a021f243fb86070ad606943628364840f15ac05a41a59dea4952094c12903d6194404d808f064241ac2ef835b17c20fd434e81a5005600fc0cb8eff1e1e086407e81cf02ea12cc92a87c90ef202dc8268940834b07ac0d241f597b22e5404a83bd1b7d0696190803d011e194412092d10686018c0d480b5034a2f62094c1eb0ca2026c0478129024206b419088bf04824b445d5834300c60a3c0728b850906300405a41f194b20ec20f5c09b18e61944190834103d633a47d441eb842e026a0d2c0a3040d067e1b1804a822b0be41608607044d03be15a84ae816f2e3447c40a5a65e0d248c38ae302da10d4153908a813310248c44091807a0862023c09b005a011c11188130012158c19f92311dae296c1c389130906296405a803d1055011e7b3802d8012011c17b80911dae013c04c81f5014a07bc21282cf016a07bc2b8802d00e202dc0b640a58012011c32982f7020a07d4048905d1dae013c05a80a505c61094016816d105602de09282ab15c5029605a80910ca6011c00481f501323b5c02780a5123e181c05b803d16764d5c69d8125022902de004804f0122194c91880a584820ddc9178549206d0266004809901b90246023804f00120294004858c808f02440cf827904fa246c023803d1e8e03ba023c091033e09e413e891b008e41740278009016e09041bb85b5245e069205bc0b50122067c13c827d1236011c82e804f0012247c01e8ed703d602dc1a841eb979a48c490c41a58a92495c31040478122067c13c827d008e246a0cfc19f04223b5c0cf80090a8a357a0cfc00901ba082c0fa82ed03de109476b8515061502460f48009120602440f78653009e029402340918ca602440238009009e194c05280918122002404c86eb0ca6177c1fa84251206013c05a835d00ae15c43789055060e1f24266879d236a474c4be8361033e00b60168d94833f0d4422c8b6281ef00247e7409186524734329404f83ea0c74004809b012203dc02d8333009e09e418381f101ba181c33d82ed033e02d424180df0ae209d432691af1d9d067e048804f04ca0244027809b01ee002413c80dd0c52016c183833303e20bb433d8607063a006431884b3052e0b1a027c0f700b6024418e800900320ca488c81e9013206ac18382ed0c0e287c4be84830586013c673922281ef194c048800901ee09e40cf88c50132020c05a80570ae2003c13881ef1a422b4a0cfc09101ee09e4462809101ee09e4004898701220bb432981a5060d03de0f4809b03d603dc19a80d481ef0024329809101ba03dc18e833f03e204dc12e82751e66067a12ec1f105da120c245826504c20ca412e83592366138403b4271801e09020f5c00901ba03dc04882ed0ca60696908819fa39a0ca207bc0f703d50246329820b012222bc02d891f001224743038009123a0c7402d891f01360ccc487867b00320ca43f282750356451c971819709060b9448a8ce70a52013a048c653063a067c1db82710652) (ReplayFast.packedGroup 6 0x4a843e3873b0f8a1df43768049066a002418e803509763e647bd812901463a8c15382af018600f40df85c9165a354c5b540cf81d6033a078c00f00b60d7c0308049063a03c2067c405001e016c1af806100920c74067848d13ee03c626580e50a061f1c39d811e819f00d406792a10f8e1cec007805b00c2012418e803509663df40788129050e12344a680e504960582094c049063a12344ea80e5023f020c0b040f189664a843e3873b001e012418e812881af12344f9400f80b600d406b88d903421014078800f11c24a8408f88af05ea161c246874111b602840cf411f8f961f8c39387c90f3a015c2b785d1015a0f3c1cf400f81e2035c02d88d9034210141af80350dde003c41088c5011a03ac457805701621c9c3e585030966150c35940f1801203ac02d83030142121c06540d780b6237a030c05b00c22334377811f006a08ec02d8cc909660d7c024831d1342023c28187cb043e1c9c0408eb11f590186030893900b600d437780d711a2047c07884b30d661a0c4dc84c1091a26ca08fc3f504ee003c74f40f180b6035c4688049066a265409b890b1332084c02b8009063a3cba06bc04913320cd418e80350d261a2c06b92a30966087c14f852f1321035e341899f097604e410f829f09f901864cc803500c2033e17a858680c3033c03080490d5214e419882490c6a02447c280a10e82035a067c03500c2030417c80cf05ea414a067c31f0601018637781528093018417a804880c3012401a815a8093123c0048035263a150c06040358c2e291407881310dde1ae434280f1026218543088669009200d40e581cd00c200f408f861700b63ea42438f830c72033c21c4049806a185c02d80fb019a012429140f18caa03c201ac65501e21bbc098800b006a195435c868302ed04c630886151f661a94261411f823e130c30b86110c2a170479489f712fa04c424789f505760772098c61700b6236a030c6110c2a3ca416d8060823f185c08f899a825304dc832411f8c2e016c247811f0f061f34341854313ee27d40ee84a51d85047e34186850cea185c02d89d713aa27cc08f8ea32456270a08fc2d1203e23c208cc1ad00322f5a07fc43304a103a601e84b080c71b2c03140d380121d7a061c15516d902e60c4802c816f0a4406240b38e1a119200ac015052501be1fe876a80c71b5432b40438a763d0a002c05b0009004e67b804b072a05aa002ce75000a000c0b34005800a0bd409a80090ce20654002800305290016995812d000600640218741000a26b470b8bfd002500163a080430006018c4d3800523b204544cd848314b2029c06b40638e82010c995812d000600ac053804f265604b43a089ad161e02cc08a82531ecd013e4d684af056e3752021c0030505004e17a800305de0b9400984b3063a037c8bb85010f921f1c3fb87ed0086283c509826b0d41010e50b806d1395004e17a8ed1000600640d6802b0086004c06f404385de00ac0d68df31e960a6c0968003041208543a0805906020be2009c2e51a3e45dc18e8f4b02f649dc07384b30026140406987c90ad60c6c13187f7058a1b1c7a2401394220f2c06a4005836e000e00c85b7046e010c0018169005606b400284e509c6187c03182f722ae027c027806f003a177c16a8f4d002636141f5406f8032010c0018237000a018c0b481ad05ee455c04f804f09c6124427285b707ea0f6c1ef837b17b606042ed806e80c700640218003046e00140b484b500c601342e2818718e601be73a838080c731cc27184e508520f7c82e80b9037e26ea002c01900860c140028063257e04b411b83f506f6010c0378043000605a425a4063825a08dc00283f506f6010c001816900c631cc25a806f80560f6c1ef845715c6024c7ba8afb005201d40bf83cf077a028c5568de480c7000c199804309da08dc00283f506f605a40d682f722ae115c04f804f0702176c2a38830800b006411b804300b613bc24185df0aee0b5c0dc4003808600ac001805b1fd6050c1a54003825a018c021800300563fac73a912f03264b5c03583f506f608e4015904b035a3d2c6f9815118e60bbc14d8059000a01d40bf83950412009418083110b29018e015904b03263fac00180190b6e010c0d6852b0aee0eb403182fb1d3e43042418f8508523342031c1ad0056064c825852b075a15dc2c880031cea010c0a883f500d60f5c1bd800500b30d3c1568071072a06a2002ca2d134a01d45bc817f09f20e540108569177606f485185eb0e621cdc3ea871d06aa0014691853317d5000e2db80430056000c7f581fb0a3e43ca001c5c500060bdc0c38c730b6e00ac0d68feb1be6064c09f81fb00de0fcc2d1859f1056095408f8140800700642db8043005606b40828feb032607ec1f883f30a5615dc2d1859f07ea0eb408f837b21823cb4219812d02da1c2c4158afb00060e8a021c02b02f600ac0d6805902ea2c8c89f813d027e010c3bd8429041206fc5408e75155d010e01580591646063c01581ad02ea0a5c59180b700c608fc295813f0756010a031c0b705e600ac0968b2300c616dc06183f107ea0dec76b881a81870bcc015913f084a074205bc02b035a05d409f829705ee1bd432e859d0085016602c874c80c731cc7d1802b035a44fc63982f3030612a477b405980560fb2026c09b009a0bd4059835b016e))) (q (q (ReplayFast.packedGroup 6 0x10c7668ed88087053425a4039807208ec77790c70d1e05341ed83d9008600f41728523010e339c08c4039811e08ec1eb83d91dde431c3478039007a2afc5d48043051a0e2473a8ba680870cc441d40398476431c777814d07b6023c25a8ba280533dd408840039cea00f40018039085231cc1eb80288073000c71d40298b8a3dd40c3401d95c206a45a180290085000e25f801d18e610a401e8e7500060f5c0a780078072206a001cc73044239d406c801d0482019c00180070d7a0cfc56f400798e60364120800700fa04942c4407da65613e200ecc73007a066473a806700fa0c2c6398067007a39d41108241033201f403f808501020234214801d0c8e42944d282b307b6053c571809526b2116c1cd914e811b0e8c05a408198e600f473a8067033201f40404085806e020640d80b480ff019c73a822101b200dc06c8c7304420904079802b26b101f663982210482479c2148c1707ae036403590bf08b603ca033cc732551019606f88de80bb037c4624033836a00ca00fc3f3166a036200ece7518e600742e28187003e0ed460d8039800a177c28583d90256047413892950ccd007600e812d003d00766398b690b8a061c01c8e751c222bec1c983d7003900e66398e7502fd007e639801f1842007c2e2818700ca31cc1da8e7500ba024a00fcc7300ca007c2e2818700ce291401c406780ce39d460d406788ae00e60bf92f507ae2bea00fcc7300ca17140c38067076a0f241e7801d07ae01f403f836f10362d1c6f5801f00720d4c0408433089e116c22c8e0518ca0e8c15a80c70f1a03b4249872d218e4bcc670408198e60ed41e4801d0b8a01941eb807d00fe0dbc0c3881b07b61ba41ec906b04e2124427b90c10a2d01fe0328c731cea17141da83c9003a0f5c0c381bf009a3dd203ece7518e60ed41e4801d00ca0f5c2e281871eea070402640679b6e24f41e887411b61019673a8065009a31cc6634033820a04bc013c125091e122c013803300ce097c5b7406782461214013803301b63e14374840b0721014e2858511249a2a1c78d8f3507ae0f6c02940278916009c73d81b50032142c0188127085d014e0cd81a2807f167433183aa804f122c1788e7b091e048c242803f004e014c03389ed057e100430481b280cf051c1fc83fb0c12055a029c06700a602f4541913480cf27b402ac40103c1014e41e907b02b100fe00b8019069a005c064848b05e239ec091848500263a9c1e7907b1c31008600389a3043e100401080071332123c06740219332001c010899d090a033a010c999007e11b406580070042028201fc9a5000e268c10f896f05f202342d887e70e5200fc46681a7010602ba010c03f00aa2332003d1cd000e23344d080e1134e1b9c4cc829f1f7e1f1c39d821f01ea24e441488271f2e264400e84d1058a14dc041806700fa0c748b18c0514d201fc010813300a6015c38189070e6641ac076843323b213dc30f8c1e80fb09541118e75007a00b4639809307ae1b0c1b840679f7e1f2c393821f01ea24e47cb8991027640d4033831d011a3eec4b7406780ce087c04184cf0b9a293402b808d120e0e5c4b740558916266410f808313360d8c1be8e75089900fe06f84ff000f26644d0803f000a06b4015805124d226340978107133a18bc033829f058a14243e487b301fa11cc1c4821f00ae241c0bc800719ce2a4c522804b097e0282003c005005606b44d0803f00a204bc083817900b6269c07c831d24d226344ce862f00ce0a7c16285090f921ecc07e8473071e0e241ba8a89068e087c02b890700a601544138829133e13bc1a58417083213ec8249247054611644d285930b56268c8ba870718e6373403e8006807f00144d08067053e0b1410f80b1011602344b785c3019e00fc28487c50f961df43938085015a0204026880f134e03e44c8831d0185021601f821f011a25bc2e18151010a03e449c831d06661a2c4c880c38cf6175a058c9a1043e02c44d180c3013102c600289a100ce0a7c01581ad058a087c00e803f032e14dc0978fa9131a03f40838509133a1f243e287cb0c5e1ecc3dd872708e602c41b9804d07e605e420783a109661264549906b0011033e06080c393462684033829f058a087c5d582f90a12030c3e480a30f3a035c1b98f670446264418080cf119a057c4d38061134a15ac1cc83611faa005c1eb817e81af0ec417c40c385f22eac8018f670436030c46680cf85a60be418081d9013e001494581f0818726444d1829f058a268410f876f134e01844d290c906e60ec2040c27100c216e405c4067843e1bac37389a5134e018624780c3090e0fec030800905ea04240f8823080c3018400780c3091a27d4072848713fa016c1af8049063a00d437780cf1992254403384b3010227240b0873d0e7e1ecc3938f9b015a4c0c1b98057130640f448c92ad0141033e030800f018612344fa848713fa016c1af8049006a0cd44ec873914021a0c951874106c6020c5d340c3801e012420280f101860cd4267848d13aa012418e852e8187030c067840501e2003c02d835f006a1bbc66484b30a061f2c393848d1226253402b88d681871014007805b06be018401a80c30996140c3e3873b241e04a4143804c81870024202800f00c203ac02680c3091a27da061c049066a0c7437680c301ae14643d889d48187) (ReplayFast.packedGroup 6 0x21c03f86f30d4e3c0c059804103b206d466540b38de6018c3538f03016501fe37986a71e0600d4245810b102207b40da848500fe099c36b40b383da00d435386f30165021e03180870d4e1bcc0f38f03006a02ce2e18481258a0baa043c6f30d661a040c280b300c7041404382df00761bcc35980630179039e2458a44817b06d401e812e810f021c2a48f1a810f3c6c31b863b1f4d020e06c801f07ae1ba405a404b8d6618e421b40178916005c247803d0de6042c2428fa1004e137404189a503f20d8c0438e75095e012c07283fb07f202f2041c6f31f4213740138485002e00f408581f906c6020c0438e75009612bc1fd812701ca02f2043cf4d00be039a041c36307f215ac0258a6d1e9a0dac1ab4017891e1bcc085811301ea0fe400b8fa1004e13740ee8083119e23cc2b581291e9a017c2bb83af05ae021a094ce7519ed03d608983830216005c0ce81e481cf0efc1d7850f01ce0e94255852b17a9039e18b857f00960f246c740c98256284c06e80b101ce238c064858f130d03260958a1301ba02c40948a0b0812039c4718fbf0f8e1e9407a895509a20324135814901060f544ee83a10d1e053481783150b86108416c830081cf04ac509812914160374058840904d6133407384e3010238c2073c0b1025203740958a1314160da485587cb0fc61d644c387c70fda1e94266840913f204cc1d08e5f01ce2552099c0810f2d039e7ec89dd01ce3602098c0e508fd04ae0948a0b01ba02c4010805b11c60aec26789870256053488d832b12a904ae05886ed01ba277492d87b0825304a44ee80b101ba00644718149142613740418021091627e426a80e5004e2dfa094c14d0d1e02c40948a1304d6007c06980d717c240bc18a8fd902562ef43b0412b81ba238c04184db23f627e48ec8c248253137414e800d12a9023e2b6863281130cd408a407f8d5a1bfa011c51101010036047801e800f00d435886ab0046003427080070b8602e42df400da18e1ac412a8035001a3fd4276846308ce431c04480230d6204a445f807f002e012c1e78bfa82531ac411e400d8112003430c833c801b022401186a50d560cf4309935509d215ca001c0030019049e0018146822b000c08a40a580060292034c00300d1048e00189ec823f000c1b3411980060bfa08bc0030375044e00189f68223000c48d410980061dfa05bc003016d041e0018302818b000c06240fd800609fa07bc00305f903c6001929e81db000c4b640eb8006044a074c003058103860018af081bf000c3b440d38006034a06dc0030461035e0018226819f000c90240cb80061632064c0030df1031e00181f28187000c4c240c18006071205ec003031502c60018a0e815f000c50440a78006055a050c0030295027600181448137000c4644095800627fa046c0031421022635884e709ba00d40468ff517aa0222046d0c704a9022600190c70626007a043d2f7043a0ad46d540858006029a012c0250f9e329a03ac00305f201d416040818006028203ac32306cd01ae00180c080cf000c12140478006238414281a0808b000c1818243044e0e1417c403980060be40c6838b060500b6674802d00062bb412a8a65077e0ebc22d81d5193500b62a2803114ca017c771802d0af60efc1d7845b071a05c40ea81df248205f2016c253000615141848555240a16f4576803100be1dcc6a98a65005a4b745858245265d00b600180b5077e089c17c815908b614e43b6401d9cf60072011c003078d007e73a801d80062eb45d8850b0181001e240802300924aca001c03d00063b5c001801d0136001c71d401d803a001c0018ed701b238ec0168009016a16e411282f7000a09c4543905d23ce1a34023801f09ee438454c401d800e007473a919a803b00f400380031cea036c00e817f01ee38ea00ec0071cea036401e80db007200741fa80030ace080c0228111071e0e54192806b1f0a13e4044827a8073001c01e8e7500e900760038003013a00f41524007807a001c152803907ae000c212801d07221c347c283e5000e00f47b48fe9239a393403390c68073000c003801d03a639d41ed8559007a16dc0408f6900f200e2040c01d1cea1564003803d0b6e000c7c48011007315140be8d5e803b39d42db801d0bb900a62308ace803b177c37a8029000e0fd400e80b50222021200ec3db0de2001c01e8081255216dc00187ab01262bec7ba8095005a026c7b4880f022e206c1e78d4f22fa0a649ac93371a6607f4041801c805300e42ef83db031e39d4003803d0102177c001802d06ba1bd40148f75010b4cbc76c402987ea00a201cc039000600f404d8e7501023dd44a5408187ae177a003c5b7010220e404085df010200f41eb8e7507ea001c1bd4081800602042ed8e750ce203a44188d53044a0f04005802d0cb62ec2040c8331cea000c2de903d005a2eb203fc2b9046a0ffc4ac407d86da010e1fb83fb021900e611d803900864afc2ef4043807a16dc11d80031d9a00e406d80430bbd019e81e8c17073a3c3c24184ac8087019c074403980721bd4021823b00063b3401e80db0b6e44ac1bc8ff3066d019e2ac8eb50a8a002c0be40398476000c07480030476010c01e80391d9a0f5c67e87bd0519010e01c83f50476000c766898b257e0f5c3de883b06f500e601c823b1dde431c1ed808f0006)) (q (ReplayFast.packedGroup 6 0xd400080f90092006c246805f165200e40164001806a083495580210036123c246805f003e00ac03e800100860ce419a800f00c20d7c032813700760022000c48d005a123c0158057135e00bc03280e50002015201ac1350042024401e801b091a121c7c2805300da00d4961400d80360032013c6850d4a009c06c4025807a06a403885c9004901ae12b8088808b095c022403984ae00e2034c25700e9019e12b811480cb095c08f406384ae046202ec2570b05001618c800480af095c05b405584ae041a028c2570189012e1398004808f095c37e404384ae03a2020ca59000900ce18080048063095c05c402d84ae019a015c25701b500564008004802309a4002400d8d821eaa005c0a7014202747fb80c6800b002c4c38005002e01a44c484ff004225ec006805d09b2405a006c00b130e001400b89890c0e01a406186e5002207a2005c48f000b260c002831d03d2030c00686ed001600ac19c8335118a1ec44bc400b83d2002c4c4806112f5002e4c1800d000a1a4c0168333118a0084005898303d2030c204800d000a1a4c0168333118a008401991be8017039401840059306002c002800305ea040c462801512fa030c010832f0c161a8a00ac98300161234002400b8016260c4c4802101861bb40f4897900b64374462400b9312260c0248003130e010c4be800d004218240f480c325421f243fb804112ee002c0ff82ef04aa08ac0e0801501520722021c00d130601244c380c303d2000c02189770e0a18ac4bd856b22e9010e12a822b0d0a0bbc0ff810526aa02ac35a82df169e107a016c98903d200b40614031891a25f2016c1ab12f219ec941806e8023202c3f188090fee15ac2038f308017002c00882291b1500ae4c4800583d2261c018802d035600ac0618409000a010c001804712ee0b24010400d801a24da023c02b035a04143bd9268800b00144bd404381163ea402880988063030c02187c90fee081c0184043881206ac654403188121b9c34991c90f961f8c08a86930c921b1c03485ce805b06ac01688cb01361024463856b0096271c36391a0805b06ac1ff8ca90f8e1fb401680c301ae169c2689017004100b60b28020804f095c841401d8aaa0644150401b8036122c00d845f08b602041df401b804e00c4023812500aa00ac090842f01f603340ef84530042000c1af81d5008600f400e803104324514532802d07ea0f6c920809f07be036406d8067020e12cc28187c70e76483c08f81010e8e006c2484055807a3f1c8a2916e808f490c01e801d1cf6004e00980b48087007405a8e7b00be00f40238013002e123c76840138102010c0094047877e2abc40d401b821e06bc068801a807703043768049063a1464075813103b90026024831d018201dc0ee86ed1e3e1fa4010400380060024031403396ba07a2001c0cb007600cc023802100aa0bb400180fd015e01944f5840700ae021c0e782050ea21ca42e64003808e00ec00184090211000e02381ab004200cc02a82ed01da43dc03182850006472424187c9243a044a031c03b00d5015602380ed019600ec01980d3141602c406489ef080a281402b8081096e02ec71983cf1cd9011e06e80ed0196008401982ed00760784023800501ed011e01982ed018200ec086840306be068418d90f723f2046c24180de807700cc00b808d008e0064245803b00ae03540ee81a1091e032c06e802100c60bb4072808f024a03fa01dc48f002e27c424589e50032236426b80b503c202344f7805500760082023c48f008e0d8407680cb00f5011e01e808d0066015405d8095012e15bc1cf87a30f3a1cac3f080a50b4e13642e88019008d02960468055002e00cc06a824d015a0f442e84097802e27c426980e280ab0fe402a40958a1639d45a2408d891e005c046848b0226048c04b80c10066015c05880ed0dc618148da879f0ff641842428094812f0fec060408783de00ca03dccf70a16306a019c0870c8a082c0888911019603b4203807b123e005c48c90e52392240c3e487c5001a1fdc3be88ff0066245402d88af014a297c50b86c505ca1e04746828b012e01c43a28335121d025e18e8fdd012d029601080870c12244c0198483122900ce08880870c8a03b403d891f002e246410590e51206170c04f846d04de3e14019407b814a082c0888911080e021c32280ed019601ec2d391fe814b082c0888911080e021c32280ed0196169c0408e32810f2474105891100c2247c04380a5115e034c0108165041502961058061123e044420480010042243c24689af1225021e48e848f1231020e07789ac80ff014c3d5407382ba0082036cae30f560a9c0b64063802e110a029c3a915c5012e303802080830ba4036403b865e3e2c2d3880d202d00ce040903c802f005c28580330de60124245893a8067123c01d8033023a06d407380170916014a01dc033025a122c00b805f14da00ec374803f816a007a01dca6d155d00ce02080331e4e201401d8f1a806700cc37980171cea1214247848b068a03641ed8073094600fc25386dd030900ce00b80271cea1bcc24281b5091e122c0198f0f1f52012c353803b00be0e9c2a7806307b202941d940638de61214019848f09161bfa025c0271cea1bcc242848b009600cc247848b06922f42020c0870082161c7ea80e7002e00f4041404180c6) (q (ReplayFast.packedGroup 4 0x362009c011001e017c01e9111004200fc12786c90562413a008c021001e4444129800100be07040b1803d04322b5c036803e801f008401e800f010a004c00f80b5002239d402740139cea008400782090022007c05a8255010a070401e800100b20af400980e1002a0014186830f006213a432f4013802e004a00ac0b5000200cc0348067167500460078085007a000400f8011000a0ccc022848b1cea004a008ce75003e003c042803d0026005c00c833e801f00840e0803d0002003c73a820d003e16f405a8011077e056400a890505660adc0d84015800216f473a801f016a00f40ac83090aaa033c07882530a72019c00a4011801e00040e08309019e03c4008825500e6007418780230a79004600081c10612155473a801f016a16f410680f1007a094c00a801100d6368c86b80508023083400080f10382094c00a8309003e15dc01e801d05ba02d473a800100a202fa007ce75004200f4007801f016a020c593400f804200f400f80b500fe0f5c0798001800600fc17a800080130f3c40e4001803600040d8848d090e00840048e7500be007c01e820d1e1e3ea4955800f1b460adc58f82530022017462684471d361b42007c04108f6017407280548013121c246800101223e14522803d0f5500060008035041a00ca000c03d0042) (ReplayFast.packedGroup 3 0x1f009a000c00d800f2222003400083bf075e001c995400187ea007c0048255001a0824172800f2222017c30181bf038200f40008005002e016c1af8033004e00c40318037021e159402380d8800b007c05a8021001209540068209001e444402f81bf038200f40008a5d2656448430e80e1086600a406c85ef0a6a045c03c803103522f640128695000a028c0054009801e003417082092222017c0df81c1007a000412981631da6012c00f80b5077e005457d870b01260964004400d801e444402f8021007a00040088013016a003400a83bf075e001c7684015a22200041ee83d7006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30497 : (runProg 6 (evenMask 217) (s30497,get4 s30497 0) p30497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h103 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s30497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R (R Z5743 u32 32) u96 96),Z989,Z989⟩,⟨(R u38 Z2046 38),(R Z7008 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2961,Z7753,Z2961,Z2961⟩⟩,⟨⟨Z261,(R (R (R Z4849 u32 32) u96 96) u100 100),Z261,Z261⟩,⟨Z1195,(R Z6350 u88 88),Z1195,Z1195⟩,⟨(R u108 Z2271 108),Z7162,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5205,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R Z6791 u118 118),Z1471,Z1471⟩,⟨(R Z2475 u44 44),(R Z7502 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3320⟩,⟨⟨(R u15 Z727 15),(R (R Z5459 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u103 Z1810 103),(R (R Z6899 u70 70) u118 118),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2688,(R Z7632 u118 118),Z2688,Z2688⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4212 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,(R Z5785 u100 100),Z1048,Z1048⟩,⟨Z2116,(R (R Z7034 u70 70) u118 118),Z2116,Z2116⟩,⟨(R Z3015 u90 90),Z7795,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z353,Z4894,Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),Z6534,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2329,Z7340,Z2329,Z2329⟩,Z3202⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5270 u100 100),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1506,Z6819,Z1506,Z1506⟩,⟨(R u113 Z2527 113),(R Z7522 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R Z6946 u70 70) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z7658 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4552 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1080,(R Z6022 u118 118),Z1080,Z1080⟩,⟨Z2153,Z7096,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z7852 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5078 u100 100),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1314 u18 18),(R Z6718 u70 70),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2355,(R Z7397 u118 118),Z2355,Z2355⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5341 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),Z6841,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2569 113),(R Z7548 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩,⟨⟨(R u82 Z903 82),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u38 Z1936 38),(R Z6965 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2850 127),Z7690,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4789 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,(R Z6162 u118 118),Z1167,Z1167⟩,⟨(R u108 Z2178 108),Z7131,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3109 108)⟩,⟨⟨Z465,(R (R Z5145 u32 32) u96 96),Z465,Z465⟩,⟨Z1392,Z6738,Z1392,Z1392⟩,⟨Z2380,Z7450,Z2380,Z2380⟩,Z3264⟩,⟨⟨Z696,Z5406,Z696,Z696⟩,⟨Z1712,Z6873,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z7577,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3538⟩,⟨⟨Z960,(R Z5668 u100 100),Z960,Z960⟩,⟨(R u103 Z2013 103),(R Z6988 u70 70),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7731,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z998 82),(R (R Z5747 u32 32) u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2050,(R (R Z7014 u70 70) u118 118),Z2050,Z2050⟩,⟨Z2981,Z7758,Z2981,Z2981⟩⟩,⟨⟨Z268,(R (R Z4855 u32 32) u96 96),Z268,Z268⟩,⟨Z1205,(R Z6366 u88 88),Z1205,Z1205⟩,⟨(R u108 Z2280 108),Z7171,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5225 u90 90) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R Z6796 u88 88),Z1481,Z1481⟩,⟨(R Z2479 u44 44),(R Z7508 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3328⟩,⟨⟨(R u15 Z734 15),(R (R Z5463 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1822,(R Z6921 u70 70),Z1822,Z1822⟩,⟨(R Z2696 u100 100),(R Z7641 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,Z5862,Z1057,Z1057⟩,⟨Z2130,(R Z7066 u118 118),Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R Z7815 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z372,Z4901,Z372,Z372⟩,⟨Z1292,(R Z6562 u118 118),Z1292,Z1292⟩,⟨(R Z2342 u111 111),Z7353,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3213⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5296,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1510,Z6826,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z7527 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3397⟩,⟨⟨(R u15 Z762 15),(R (R Z5544 u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1917,(R (R Z6950 u70 70) u88 88),Z1917,Z1917⟩,⟨(R u38 Z2769 38),Z7670,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4758 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1090,(R (R Z6046 u70 70) u88 88),Z1090,Z1090⟩,⟨(R Z2158 u44 44),Z7108,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u1 Z426 1),Z5099,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z6722 u70 70),Z1364,Z1364⟩,⟨Z2360,(R Z7404 u88 88),Z2360,Z2360⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z658 79),Z5359,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6846 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7553 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3501⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z5604 u32 32) u96 96),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1940 38),(R Z6972 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2872,(R Z7695 u118 118),Z2872,Z2872⟩,Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4798,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1176 u88 88),Z6246,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,Z7136,Z2182,Z2182⟩,(R u108 Z3113 108)⟩,⟨⟨(R Z481 u12 12),(R Z5153 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1398,Z6745,Z1398,Z1398⟩,⟨Z2387,Z7460,Z2387,Z2387⟩,(R u63 Z3269 63)⟩,⟨⟨Z707,Z5415,Z707,Z707⟩,⟨Z1736,(R Z6881 u118 118),Z1736,Z1736⟩,⟨Z2655,Z7588,Z2655,Z2655⟩,Z3553⟩,⟨⟨(R Z966 u81 81),(R (R (R Z5712 u32 32) u96 96) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u103 Z2022 103),(R Z6992 u70 70),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2920 49),Z7737,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R (R Z5751 u32 32) u96 96),Z1006,Z1006⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7019 u70 70),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2992,(R Z7766 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),(R Z4861 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,Z6414,Z1259,Z1259⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7309 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3175⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z6804 u88 88) u118 118),Z1492,Z1492⟩,⟨(R u108 Z2497 108),(R Z7512 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3352⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1830,(R Z6929 u70 70),Z1830,Z1830⟩,⟨Z2700,Z7645,Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1070 u81 81),Z5966,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2135,(R Z7085 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R Z7828 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z378,(R Z5063 u100 100),Z378,Z378⟩,⟨Z1300,Z6618,Z1300,Z1300⟩,⟨(R Z2347 u111 111),Z7367,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3222⟩,⟨⟨Z618,Z5309,Z618,Z618⟩,⟨Z1520,Z6830,Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7532 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3415⟩,⟨⟨(R u79 Z788 79),(R Z5567 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1928 38),(R (R Z6955 u70 70) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),Z7682,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩⟩,⟨⟨⟨Z141,(R Z4770 u90 90),Z141,Z141⟩,⟨(R Z1102 u18 18),(R Z6062 u70 70),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u108 Z2165 108),(R Z7116 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u65 Z441 65),(R Z5111 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z6727 u70 70),Z1370,Z1370⟩,⟨Z2364,Z7413,Z2364,Z2364⟩,(R u127 Z3252 127)⟩,⟨⟨Z671,(R (R Z5369 u32 32) u96 96),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6854 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z7562 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3514⟩,⟨⟨Z938,(R Z5613 u100 100),Z938,Z938⟩,⟨(R u38 Z1944 38),(R Z6978 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2882,(R Z7703 u118 118),Z2882,Z2882⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4816 u90 90) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z6282,Z1181,Z1181⟩,⟨(R Z2212 u44 44),Z7144,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 Z3117 108)⟩,⟨⟨(R Z485 u12 12),Z5173,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1429,Z6767,Z1429,Z1429⟩,⟨(R Z2396 u102 102),(R Z7488 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z716,(R Z5424 u90 90),Z716,Z716⟩,⟨(R Z1762 u100 100),(R Z6889 u70 70),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2667,Z7593,Z2667,Z2667⟩,Z3566⟩,⟨⟨Z975,(R (R (R Z5716 u32 32) u96 96) u100 100),Z975,Z975⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6997 u70 70),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u113 Z2943 113),Z7741,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3987,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1021 u88 88),(R Z5772 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2096,(R Z7026 u70 70),Z2096,Z2096⟩,⟨Z3008,(R Z7780 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4867 u100 100),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1280,Z6458,Z1280,Z1280⟩,⟨Z2319,(R (R Z7318 u88 88) u118 118),Z2319,Z2319⟩,Z3196⟩,⟨⟨(R u76 Z599 76),(R (R Z5264 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1497,Z6809,Z1497,Z1497⟩,⟨(R u49 Z2519 49),(R Z7518 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3359⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1839 u44 44),(R Z6936 u70 70),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2719 49),(R Z7650 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4536 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1075 u81 81),Z5982,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2143,(R Z7092 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7837,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5070,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1310 u18 18),(R Z6710 u118 118),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2351,Z7380,Z2351,Z2351⟩,(R Z3227 u118 118)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1546,(R Z6837 u118 118),Z1546,Z1546⟩,⟨(R u49 Z2544 49),(R Z7539 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5577 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1932 38),(R Z6959 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2841 127),Z7686,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3724⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4781,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1130,(R Z6090 u70 70),Z1130,Z1130⟩,⟨(R u108 Z2174 108),Z7127,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z6732,Z1382,Z1382⟩,⟨(R u38 Z2368 38),(R Z7442 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3257 127)⟩,⟨⟨Z690,(R Z5378 u100 100),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6867 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨Z949,(R (R Z5659 u32 32) u96 96),Z949,Z949⟩,⟨(R u103 Z2006 103),(R Z6982 u70 70),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2891,Z7722,Z2891,Z2891⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4827 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,Z6302,Z1188,Z1188⟩,⟨(R u108 Z2223 108),(R Z7156 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u76 Z498 76),(R Z5194 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1447,(R Z6779 u88 88),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7494 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R Z3316 u96 96)⟩,⟨⟨(R Z721 u70 70),(R (R Z5443 u32 32) u96 96),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1789,(R Z6893 u70 70),Z1789,Z1789⟩,⟨Z2680,Z7602,Z2680,Z2680⟩,Z3575⟩,⟨⟨Z979,(R (R Z5736 u32 32) u96 96),Z979,Z979⟩,⟨(R u38 Z2042 38),(R Z7002 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2953 113),Z7747,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,(R (R Z5744 u32 32) u96 96),Z990,Z990⟩,⟨Z2047,(R Z7009 u70 70),Z2047,Z2047⟩,⟨Z2965,Z7755,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4852 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1198,(R Z6354 u88 88),Z1198,Z1198⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7167,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5211 u32 32) u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,(R Z6793 u88 88),Z1478,Z1478⟩,⟨(R Z2476 u44 44),(R Z7503 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3323⟩,⟨⟨(R u15 Z728 15),(R (R Z5460 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R Z6900 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2691,Z7633,Z2691,Z2691⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4272 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5788 u100 100),Z1051,Z1051⟩,⟨Z2122,(R Z7035 u70 70),Z2122,Z2122⟩,⟨(R Z3016 u90 90),(R Z7796 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z365,Z4897,Z365,Z365⟩,⟨(R Z1287 u81 81),Z6538,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2330,(R Z7341 u118 118),Z2330,Z2330⟩,Z3203⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5274 u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1507,Z6820,Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R Z7523 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3392⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5539 u32 32) u90 90) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u103 Z1911 103),(R (R Z6947 u70 70) u88 88),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u113 Z2745 113),Z7659,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4753,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1084,(R Z6030 u70 70),Z1084,Z1084⟩,⟨Z2154,Z7097,Z2154,Z2154⟩,Z3068⟩,⟨⟨Z406,(R Z5088 u90 90),Z406,Z406⟩,⟨Z1341,(R Z6719 u70 70),Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R Z7399 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z648 79),Z5348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6842,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2570 113),(R Z7549 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3458⟩,⟨⟨(R u82 Z906 82),(R (R Z5601 u32 32) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u38 Z1937 38),(R (R Z6969 u70 70) u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 (R u103 Z2852 103) 127),Z7691,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4795,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1168,Z6234,Z1168,Z1168⟩,⟨Z2179,Z7133,Z2179,Z2179⟩,Z3110⟩,⟨⟨Z476,(R (R Z5146 u32 32) u96 96),Z476,Z476⟩,⟨Z1393,Z6739,Z1393,Z1393⟩,⟨Z2381,(R Z7451 u118 118),Z2381,Z2381⟩,(R u63 Z3265 63)⟩,⟨⟨Z697,Z5412,Z697,Z697⟩,⟨(R u38 Z1723 38),Z6878,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2636 113),Z7578,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨Z961,Z5699,Z961,Z961⟩,⟨(R u103 Z2015 103),(R Z6989 u70 70),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2910 u88 88),(R Z7732 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z999 82),(R (R Z5748 u32 32) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u103 Z2064 103),(R Z7015 u70 70),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2984,Z7763,Z2984,Z2984⟩⟩,⟨⟨Z300,(R (R Z4856 u32 32) u96 96),Z300,Z300⟩,⟨Z1235,(R (R Z6394 u88 88) u118 118),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7172 u118 118),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z551 79),(R Z5231 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R Z6797 u88 88),Z1482,Z1482⟩,⟨(R u108 Z2491 108),(R Z7509 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3335⟩,⟨⟨(R u15 Z735 15),(R Z5470 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1824,(R Z6922 u70 70),Z1824,Z1824⟩,⟨(R Z2697 u100 100),Z7642,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,Z5868,Z1058,Z1058⟩,⟨Z2131,(R Z7068 u88 88),Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R Z7817 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,Z4902,Z375,Z375⟩,⟨Z1294,Z6566,Z1294,Z1294⟩,⟨(R Z2343 u111 111),Z7355,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3215⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5297,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1517,(R Z6827 u118 118),Z1517,Z1517⟩,⟨(R u113 Z2534 113),(R Z7528 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3399⟩,⟨⟨(R u15 Z767 15),(R (R Z5547 u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R (R Z6951 u70 70) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2770 38),(R Z7671 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,(R Z6050 u70 70),Z1091,Z1091⟩,⟨(R Z2159 u44 44),Z7111,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u65 Z434 65),Z5100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z6723 u70 70),Z1366,Z1366⟩,⟨Z2361,(R Z7408 u88 88),Z2361,Z2361⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6847,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7555 u88 88) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3505⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5605 u32 32) u96 96),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1941 38),(R Z6973 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2875,Z7696,Z2875,Z2875⟩,Z3761⟩⟩,⟨⟨⟨Z194,(R (R Z4802 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1177 u88 88),Z6250,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,Z7138,Z2187,Z2187⟩,(R u108 Z3114 108)⟩,⟨⟨(R Z482 u12 12),(R Z5154 u100 100),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1403,(R Z6746 u118 118),Z1403,Z1403⟩,⟨Z2390,(R Z7484 u118 118),Z2390,Z2390⟩,(R u63 Z3270 63)⟩,⟨⟨Z709,Z5416,Z709,Z709⟩,⟨(R (R Z1759 u100 100) u102 102),Z6882,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2664,Z7589,Z2664,Z2664⟩,Z3560⟩,⟨⟨(R Z967 u81 81),(R (R (R Z5713 u32 32) u96 96) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6993 u70 70),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u49 Z2921 49),Z7738,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1010 82),(R (R Z5752 u32 32) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2083,(R (R Z7020 u70 70) u118 118),Z2083,Z2083⟩,⟨Z2997,Z7767,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z334 79),(R Z4864 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1260,Z6438,Z1260,Z1260⟩,⟨Z2295,(R Z7310 u88 88),Z2295,Z2295⟩,Z3177⟩,⟨⟨(R u76 Z593 76),(R (R Z5261 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1494,(R Z6805 u88 88),Z1494,Z1494⟩,⟨(R u108 Z2498 108),(R Z7513 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3353⟩,⟨⟨(R u79 Z744 79),(R Z5525 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1831,(R (R Z6930 u70 70) u118 118),Z1831,Z1831⟩,⟨(R u49 Z2701 49),Z7646,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1071 u81 81),Z5970,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2136,(R Z7088 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3049 127),(R Z7830 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z379,Z5066,Z379,Z379⟩,⟨Z1301,(R Z6622 u118 118),Z1301,Z1301⟩,⟨Z2348,(R Z7368 u118 118),Z2348,Z2348⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z619 15),Z5311,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1534,Z6832,Z1534,Z1534⟩,⟨Z2541,(R Z7533 u88 88),Z2541,Z2541⟩,Z3417⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5568 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1929 38),(R (R Z6956 u70 70) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2834 127),(R Z7683 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩⟩,⟨⟨⟨Z148,(R (R Z4773 u32 32) u96 96),Z148,Z148⟩,⟨(R u82 Z1107 82),(R Z6066 u70 70),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u108 Z2166 108),Z7117,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3099⟩,⟨⟨(R u65 Z446 65),(R Z5114 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z6728 u70 70),Z1371,Z1371⟩,⟨(R u38 Z2365 38),Z7424,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3253 127)⟩,⟨⟨Z682,(R (R Z5370 u32 32) u96 96),Z682,Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R Z7563 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨Z940,(R (R (R Z5653 u32 32) u96 96) u100 100),Z940,Z940⟩,⟨(R u38 Z1946 38),(R Z6979 u70 70),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2883,(R Z7710 u118 118),Z2883,Z2883⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4819 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1183,(R Z6286 u118 118),Z1183,Z1183⟩,⟨(R Z2214 u44 44),(R Z7150 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3119⟩,⟨⟨(R u76 Z486 76),Z5176,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),Z6769,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2398 u102 102),(R Z7489 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z718 u70 70),(R Z5427 u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1765,(R Z6890 u70 70),Z1765,Z1765⟩,⟨Z2670,Z7594,Z2670,Z2670⟩,Z3569⟩,⟨⟨Z976,(R (R Z5733 u32 32) u96 96),Z976,Z976⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6998 u70 70),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2946 113),Z7744,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4008 u32 32) u96 96),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1023,(R Z5773 u100 100),Z1023,Z1023⟩,⟨Z2108,(R Z7031 u70 70),Z2108,Z2108⟩,⟨Z3012,Z7781,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z343 79),Z4884,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6462,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2326,(R Z7319 u88 88),Z2326,Z2326⟩,Z3197⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5265 u32 32) u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1499,Z6815,Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z7519 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1840 u44 44),(R Z6939 u70 70),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2738 113),Z7651,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4540 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z5986,Z1076,Z1076⟩,⟨Z2144,(R (R Z7093 u88 88) u118 118),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7839,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z5071,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1311,(R Z6713 u70 70),Z1311,Z1311⟩,⟨Z2352,(R Z7381 u118 118),Z2352,Z2352⟩,(R Z3228 u118 118)⟩,⟨⟨(R u15 Z634 15),(R Z5333 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6838,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7542 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5580 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1933 38),(R Z6961 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 (R u103 Z2846 103) 127),(R Z7687 u118 118),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,Z3733⟩⟩,⟨⟨⟨Z164,Z4784,Z164,Z164⟩,⟨Z1135,(R (R Z6094 u70 70) u118 118),Z1135,Z1135⟩,⟨(R u108 Z2175 108),Z7128,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3106⟩,⟨⟨(R u65 Z452 65),(R (R Z5141 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z6734 u88 88),Z1388,Z1388⟩,⟨Z2375,Z7444,Z2375,Z2375⟩,(R u127 Z3259 127)⟩,⟨⟨Z693,(R Z5379 u100 100),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6868,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z7567,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3531⟩,⟨⟨Z950,(R (R Z5660 u32 32) u96 96),Z950,Z950⟩,⟨(R u103 Z2007 103),(R Z6984 u70 70),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2902,Z7727,Z2902,Z2902⟩,Z3794⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4835,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1189,Z6310,Z1189,Z1189⟩,⟨(R u108 Z2224 108),Z7157,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z510 u90 90),Z5195,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1452,Z6783,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7498 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨(R Z722 u70 70),(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1791 u39 39),(R Z6894 u70 70),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2682,(R Z7610 u118 118),Z2682,Z2682⟩,Z3579⟩,⟨⟨Z980,(R (R Z5737 u32 32) u96 96),Z980,Z980⟩,⟨(R u38 Z2043 38),(R Z7005 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2955 113),Z7750,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z995,(R (R Z5745 u32 32) u96 96),Z995,Z995⟩,⟨Z2048,(R Z7012 u70 70),Z2048,Z2048⟩,⟨Z2977,Z7756,Z2977,Z2977⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4853 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1201,(R Z6358 u88 88),Z1201,Z1201⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7169,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5212 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1479,(R Z6794 u88 88),Z1479,Z1479⟩,⟨(R Z2477 u44 44),(R Z7504 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3324⟩,⟨⟨(R u15 Z731 15),(R (R Z5461 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1819,(R (R Z6918 u70 70) u88 88),Z1819,Z1819⟩,⟨(R Z2694 u100 100),Z7634,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4328 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1052,Z5850,Z1052,Z1052⟩,⟨Z2125,(R (R Z7036 u70 70) u118 118),Z2125,Z2125⟩,⟨(R Z3017 u90 90),(R Z7801 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z366,Z4898,Z366,Z366⟩,⟨Z1289,Z6542,Z1289,Z1289⟩,⟨Z2331,Z7343,Z2331,Z2331⟩,Z3209⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5294,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1508,Z6821,Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R Z7524 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3393⟩,⟨⟨Z758,(R (R (R Z5540 u32 32) u90 90) u96 96),Z758,Z758⟩,⟨(R u103 Z1912 103),(R (R Z6948 u70 70) u88 88),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R Z2750 u118 118),Z7663,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4754 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,(R Z6038 u70 70),Z1085,Z1085⟩,⟨Z2155,Z7104,Z2155,Z2155⟩,Z3071⟩,⟨⟨(R u1 Z414 1),(R (R Z5091 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z6720 u70 70),Z1343,Z1343⟩,⟨(R u38 Z2357 38),(R Z7400 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z656 79),Z5350,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6844,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7550 u88 88) u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3498⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5602 u32 32) u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1938 38),(R Z6970 u70 70),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2859,Z7693,Z2859,Z2859⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4796,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1171,(R Z6238 u88 88),Z1171,Z1171⟩,⟨Z2180,Z7134,Z2180,Z2180⟩,(R u108 Z3111 108)⟩,⟨⟨Z478,(R (R Z5147 u32 32) u96 96),Z478,Z478⟩,⟨Z1394,Z6741,Z1394,Z1394⟩,⟨Z2384,Z7452,Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨Z703,Z5413,Z703,Z703⟩,⟨(R u38 Z1724 38),(R Z6879 u118 118),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2645,(R Z7586 u118 118),Z2645,Z2645⟩,Z3546⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5710 u32 32) u96 96) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u103 Z2016 103),(R (R Z6990 u70 70) u118 118),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7733,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1000 82),(R (R Z5749 u32 32) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u103 Z2065 103),(R Z7016 u70 70),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2989,(R Z7764 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4857 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z6402,Z1236,Z1236⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7307 u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5236 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z6799 u88 88),Z1490,Z1490⟩,⟨(R u108 Z2492 108),(R (R Z7510 u88 88) u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3341⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1825,(R Z6923 u70 70),Z1825,Z1825⟩,⟨(R Z2698 u100 100),Z7643,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4428 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1063,Z5872,Z1063,Z1063⟩,⟨Z2133,(R Z7083 u88 88),Z2133,Z2133⟩,⟨(R u63 Z3030 63),Z7820,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z376,(R Z5059 u90 90),Z376,Z376⟩,⟨Z1295,(R Z6594 u118 118),Z1295,Z1295⟩,⟨(R Z2344 u111 111),Z7359,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3216⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5303,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1518,Z6828,Z1518,Z1518⟩,⟨(R u113 Z2535 113),(R (R Z7529 u88 88) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5548 u90 90) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1925 38),(R (R Z6952 u70 70) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2773 38),Z7672,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4768,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1092,(R Z6054 u70 70),Z1092,Z1092⟩,⟨(R Z2162 u44 44),Z7112,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R Z6724 u70 70),Z1367,Z1367⟩,⟨(R u38 Z2362 38),(R (R Z7409 u88 88) u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5366 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6849,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7556 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3506⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5606 u32 32) u96 96),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u38 Z1942 38),(R Z6974 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2878,Z7698,Z2878,Z2878⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4807,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),Z6254,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z7142,Z2189,Z2189⟩,Z3115⟩,⟨⟨(R Z483 u12 12),(R Z5155 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,Z6747,Z1409,Z1409⟩,⟨Z2393,(R Z7486 u118 118),Z2393,Z2393⟩,(R u63 Z3272 63)⟩,⟨⟨Z710,Z5417,Z710,Z710⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6883 u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2665,Z7590,Z2665,Z2665⟩,Z3563⟩,⟨⟨(R Z969 u81 81),(R (R (R Z5714 u32 32) u96 96) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6994 u70 70),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u49 Z2932 49),(R Z7739 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1011 82),(R Z5770 u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2084,(R Z7021 u70 70),Z2084,Z2084⟩,⟨Z3002,(R Z7768 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4865 u100 100),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1273,(R Z6442 u118 118),Z1273,Z1273⟩,⟨Z2300,(R Z7311 u88 88),Z2300,Z2300⟩,Z3194⟩,⟨⟨(R u76 Z594 76),(R (R Z5262 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1495,Z6807,Z1495,Z1495⟩,⟨(R Z2504 u111 111),(R Z7515 u88 88),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3355⟩,⟨⟨(R u79 Z745 79),(R Z5528 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1834,(R (R Z6932 u70 70) u88 88),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z7648,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4528 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1072 u81 81),(R Z5974 u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2141,(R Z7089 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z7831,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z386,Z5068,Z386,Z386⟩,⟨Z1304,(R Z6694 u118 118),Z1304,Z1304⟩,⟨Z2349,Z7374,Z2349,Z2349⟩,(R Z3225 u118 118)⟩,⟨⟨(R u15 Z620 15),Z5312,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1535,Z6835,Z1535,Z1535⟩,⟨(R u49 Z2542 49),(R Z7536 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5569 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1930 38),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2837 127),Z7684,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3721⟩⟩,⟨⟨⟨Z154,(R Z4774 u100 100),Z154,Z154⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z6070 u70 70),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2169,Z7118,Z2169,Z2169⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z447 65),(R (R Z5116 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R (R Z6729 u70 70) u118 118),Z1375,Z1375⟩,⟨(R u38 Z2366 38),Z7425,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3254 127)⟩,⟨⟨Z688,(R (R Z5371 u32 32) u96 96),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6861 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7564 u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩,⟨⟨Z941,(R (R Z5656 u32 32) u96 96),Z941,Z941⟩,⟨(R u38 Z1948 38),(R (R Z6980 u70 70) u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2884,Z7715,Z2884,Z2884⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4822 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1185,Z6290,Z1185,Z1185⟩,⟨(R u108 Z2217 108),Z7151,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3124⟩,⟨⟨(R u76 Z489 76),Z5183,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1440 76),(R Z6777 u118 118),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2399 u102 102),(R Z7490 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z719 u70 70),(R Z5430 u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1773,(R Z6891 u70 70),Z1773,Z1773⟩,⟨Z2671,(R Z7595 u118 118),Z2671,Z2671⟩,Z3572⟩,⟨⟨Z977,(R (R Z5734 u32 32) u96 96),Z977,Z977⟩,⟨Z2030,(R (R Z6999 u70 70) u118 118),Z2030,Z2030⟩,⟨(R u113 Z2947 113),Z7745,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4148 u32 32) u96 96),Z35,Z35⟩,⟨Z1025,(R Z5783 u100 100),Z1025,Z1025⟩,⟨Z2110,(R (R Z7032 u70 70) u118 118),Z2110,Z2110⟩,⟨(R Z3013 u90 90),(R Z7792 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4885,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6482,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2327,Z7322,Z2327,Z2327⟩,Z3200⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5266 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1500,(R Z6816 u118 118),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3375⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1843 u44 44),(R Z6943 u70 70),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2739 113),Z7653,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4544 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1078,Z5990,Z1078,Z1078⟩,⟨Z2145,(R Z7094 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7849 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5072,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1312 u18 18),(R Z6715 u70 70),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u38 Z2353 38),(R Z7393 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z645 79),(R Z5337 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6839,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R (R Z7544 u88 88) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1934 38),(R Z6962 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2847 127),Z7688,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4785 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1153,(R Z6098 u70 70),Z1153,Z1153⟩,⟨(R u108 Z2176 108),Z7129,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z455,(R (R Z5143 u32 32) u96 96),Z455,Z455⟩,⟨Z1389,Z6735,Z1389,Z1389⟩,⟨Z2377,Z7445,Z2377,Z2377⟩,(R u127 Z3261 127)⟩,⟨⟨Z694,Z5401,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z7568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3533⟩,⟨⟨Z951,(R (R Z5661 u32 32) u96 96),Z951,Z951⟩,⟨(R u103 Z2009 103),(R Z6985 u70 70),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7728 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u38 Z251 38),(R (R Z4838 u32 32) u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1192,Z6338,Z1192,Z1192⟩,⟨Z2235,Z7159,Z2235,Z2235⟩,(R u63 Z3140 63)⟩,⟨⟨Z512,Z5196,Z512,Z512⟩,⟨Z1468,Z6784,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7499 u88 88) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨(R Z723 u70 70),(R (R Z5457 u32 32) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u103 Z1808 103),(R Z6895 u70 70),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2684,(R Z7628 u118 118),Z2684,Z2684⟩,Z3589⟩,⟨⟨Z987,(R (R Z5739 u32 32) u96 96),Z987,Z987⟩,⟨(R u38 Z2044 38),(R Z7006 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2956 113),Z7751,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z996 u18 18),(R (R Z5746 u32 32) u96 96),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2049,(R Z7013 u70 70),Z2049,Z2049⟩,⟨Z2978,(R Z7757 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4854 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1204 u32 32),(R Z6362 u88 88),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7170 u118 118),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1480,(R Z6795 u88 88),Z1480,Z1480⟩,⟨Z2478,(R Z7505 u88 88),Z2478,Z2478⟩,Z3325⟩,⟨⟨(R u15 Z732 15),(R (R Z5462 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R Z6920 u70 70),Z1821,Z1821⟩,⟨Z2695,Z7640,Z2695,Z2695⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,Z5851,Z1053,Z1053⟩,⟨Z2128,(R Z7054 u88 88),Z2128,Z2128⟩,⟨Z3018,(R Z7813 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z369,Z4900,Z369,Z369⟩,⟨Z1291,Z6558,Z1291,Z1291⟩,⟨Z2341,(R Z7351 u118 118),Z2341,Z2341⟩,Z3210⟩,⟨⟨(R u76 Z608 76),Z5295,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1509,Z6822,Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R Z7525 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3395⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u103 Z1913 103),(R (R Z6949 u70 70) u88 88),(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨(R u38 Z2767 38),(R Z7665 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4757 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,(R Z6042 u70 70),Z1086,Z1086⟩,⟨Z2156,Z7107,Z2156,Z2156⟩,Z3086⟩,⟨⟨(R u1 Z415 1),(R Z5092 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,(R Z6721 u70 70),Z1363,Z1363⟩,⟨(R u38 Z2359 38),(R Z7401 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5352 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6845,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7551 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5603 u32 32) u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1939 38),(R Z6971 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2871,Z7694,Z2871,Z2871⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4797,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1174,Z6242,Z1174,Z1174⟩,⟨Z2181,(R Z7135 u118 118),Z2181,Z2181⟩,Z3112⟩,⟨⟨(R Z480 u12 12),(R Z5150 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1396,Z6742,Z1396,Z1396⟩,⟨Z2386,Z7458,Z2386,Z2386⟩,(R u63 Z3267 63)⟩,⟨⟨Z704,Z5414,Z704,Z704⟩,⟨(R u38 Z1725 38),Z6880,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2647,Z7587,Z2647,Z2647⟩,Z3547⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5711 u32 32) u96 96) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u103 Z2019 103),(R Z6991 u70 70),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2912,Z7734,Z2912,Z2912⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5750 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u103 Z2066 103),(R Z7018 u70 70),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2990,Z7765,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4858 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1238,Z6410,Z1238,Z1238⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7308 u88 88),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5247 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z6803 u88 88),Z1491,Z1491⟩,⟨(R u108 Z2493 108),(R Z7511 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3351⟩,⟨⟨(R u79 Z742 79),(R Z5518 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,(R Z6925 u70 70),Z1828,Z1828⟩,⟨(R Z2699 u100 100),Z7644,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4472 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,(R Z5954 u70 70),Z1064,Z1064⟩,⟨Z2134,(R Z7084 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R Z7821 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,(R (R Z5062 u32 32) u96 96),Z377,Z377⟩,⟨Z1298,Z6614,Z1298,Z1298⟩,⟨(R Z2345 u111 111),(R Z7360 u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3219⟩,⟨⟨(R u76 Z612 76),Z5306,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1519,Z6829,Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R Z7530 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3413⟩,⟨⟨(R u79 Z786 79),(R (R Z5550 u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1927 38),(R (R Z6953 u70 70) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2806,Z7677,Z2806,Z2806⟩,Z3716⟩⟩,⟨⟨⟨Z139,Z4769,Z139,Z139⟩,⟨Z1096,(R Z6058 u70 70),Z1096,Z1096⟩,⟨(R u108 Z2163 108),Z7114,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z440 65),(R Z5108 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z6725 u70 70),Z1369,Z1369⟩,⟨(R u38 Z2363 38),(R Z7410 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3250 127)⟩,⟨⟨Z669,(R (R Z5367 u32 32) u96 96),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6853,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7561 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3509⟩,⟨⟨Z917,(R (R Z5607 u32 32) u96 96),Z917,Z917⟩,⟨(R u38 Z1943 38),(R Z6975 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2880,Z7702,Z2880,Z2880⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),Z6278,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2210 u44 44),(R Z7143 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u108 Z3116 108)⟩,⟨⟨Z484,(R Z5156 u100 100),Z484,Z484⟩,⟨(R u76 Z1428 76),Z6766,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2395 u102 102),Z7487,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z713,(R (R (R Z5420 u32 32) u90 90) u96 96),Z713,Z713⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6887 u70 70) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2666,Z7591,Z2666,Z2666⟩,Z3564⟩,⟨⟨Z970,(R (R (R Z5715 u32 32) u96 96) u100 100),Z970,Z970⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6995 u70 70),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u113 Z2940 113),Z7740,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1012 82),(R Z5771 u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2095,(R Z7023 u70 70),Z2095,Z2095⟩,⟨Z3003,Z7779,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),(R Z4866 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z6454,Z1274,Z1274⟩,⟨Z2318,(R Z7313 u88 88),Z2318,Z2318⟩,Z3195⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5263 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1496,Z6808,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z7516 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357⟩,⟨⟨(R u79 Z747 79),(R Z5531 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1837,(R Z6935 u70 70),Z1837,Z1837⟩,⟨(R u49 Z2707 49),Z7649,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4532 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u81 81),Z5978,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2142,(R Z7091 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7832 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z397,Z5069,Z397,Z397⟩,⟨Z1307,(R Z6702 u118 118),Z1307,Z1307⟩,⟨(R u38 Z2350 38),(R Z7375 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3226⟩,⟨⟨(R u15 Z621 15),(R (R Z5316 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z6836,Z1536,Z1536⟩,⟨(R u49 Z2543 49),(R (R Z7537 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u79 Z793 79),(R Z5571 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),(R (R Z6958 u70 70) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 (R u103 Z2840 103) 127),(R Z7685 u118 118),(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,Z3722⟩⟩,⟨⟨⟨Z160,Z4780,Z160,Z160⟩,⟨Z1129,(R Z6086 u70 70),Z1129,Z1129⟩,⟨(R u108 Z2173 108),(R Z7126 u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3101⟩,⟨⟨(R u65 Z449 65),(R (R Z5127 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z6730 u70 70),Z1381,Z1381⟩,⟨Z2367,Z7431,Z2367,Z2367⟩,(R u127 Z3256 127)⟩,⟨⟨Z689,(R (R Z5372 u32 32) u96 96),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6866,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7565 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨Z948,(R (R Z5658 u32 32) u96 96),Z948,Z948⟩,⟨(R u103 Z2004 103),(R Z6981 u70 70),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2885,(R Z7716 u118 118),Z2885,Z2885⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4823 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z6298,Z1186,Z1186⟩,⟨(R u108 Z2218 108),Z7155,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u76 Z496 76),Z5190,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6778,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2400 u102 102),(R Z7491 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3298 127)⟩,⟨⟨Z720,(R (R Z5432 u32 32) u96 96),Z720,Z720⟩,⟨(R Z1788 u39 39),(R Z6892 u70 70),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2678,Z7596,Z2678,Z2678⟩,Z3574⟩,⟨⟨Z978,(R (R Z5735 u32 32) u96 96),Z978,Z978⟩,⟨(R u38 Z2041 38),(R Z7000 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2952 113),(R Z7746 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4209 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5784 u100 100),Z1046,Z1046⟩,⟨Z2115,(R Z7033 u70 70),Z2115,Z2115⟩,⟨(R Z3014 u90 90),(R Z7794 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4888,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6486 u118 118),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2328,Z7333,Z2328,Z2328⟩,Z3201⟩,⟨⟨(R u76 Z602 76),(R (R Z5267 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1505,Z6818,Z1505,Z1505⟩,⟨(R u113 Z2526 113),(R Z7521 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3376⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1844 u44 44),(R (R Z6944 u70 70) u118 118),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2743 113),Z7657,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4548 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1079,Z5994,Z1079,Z1079⟩,⟨Z2146,Z7095,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z7851 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5077 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1313 u18 18),(R (R Z6717 u70 70) u88 88),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2354,(R Z7395 u118 118),Z2354,Z2354⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z646 79),(R Z5339 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6840,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z7546 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3455⟩,⟨⟨(R u82 Z902 82),(R Z5583 u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u38 Z1935 38),(R Z6964 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 (R u103 Z2849 103) 127),Z7689,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4788 u32 32) u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1154,Z6106,Z1154,Z1154⟩,⟨(R u108 Z2177 108),Z7130,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3108⟩,⟨⟨Z459,(R (R Z5144 u32 32) u96 96),Z459,Z459⟩,⟨Z1390,Z6737,Z1390,Z1390⟩,⟨Z2378,Z7446,Z2378,Z2378⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z695,Z5402,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6872 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7576 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨Z952,(R (R Z5662 u32 32) u96 96),Z952,Z952⟩,⟨(R u103 Z2010 103),(R Z6986 u70 70),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7730 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4846,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1194,(R Z6342 u118 118),Z1194,Z1194⟩,⟨(R Z2241 u111 111),Z7160,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5197 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z6790,Z1470,Z1470⟩,⟨Z2454,(R Z7501 u88 88),Z2454,Z2454⟩,Z3319⟩,⟨⟨(R u15 Z726 15),(R (R Z5458 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u103 Z1809 103),(R Z6897 u70 70),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2686,(R Z7630 u118 118),Z2686,Z2686⟩,Z3591⟩,⟨⟨Z988,(R (R Z5740 u32 32) u96 96),Z988,Z988⟩,⟨(R u38 Z2045 38),(R (R Z7007 u70 70) u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2958 113),(R Z7752 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30497 ok30497)
