import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 7231889365801174908940) (lf 57349)) (node (lf 303139) (lf 981897979403911246) (lf 909830483788398648) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1116991671687872556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129425608) (lf 1004411579561197604) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3506545) (lf 765693304271880212) (lf 11476770955)) (node (lf 11068316684945203691532) (lf 9150395787665754980368) (lf 1044942872669454404) (lf 11068316684945203691532)) (node (lf 13758980293) (lf 837768495059386420) (lf 13758980293) (lf 13758980293)) (node (lf 16443662547) (lf 122608834625592) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 10939105320) (lf 7969759141945038684196) (lf 10134659219)) (node (lf 64325524299797) (lf 8855247889082935050268) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419007622332438) (lf 927847084676726848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905641238745) (lf 1099005867393450088) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18143888187405) (lf 878301994975412276) (lf 7231970444888118886438) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 864791188308672552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 122609103093768) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 134148203675656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3342661) (lf 972854491232010252) (lf 1335435)) (node (lf 125356406513826) (lf 1080983770423492698) (lf 120959567183928) (lf 125356406513826)) (node (lf 113812943986823) (lf 918839882200645676) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 1004400584578973734) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 945837291111645204) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 109960827469840) (lf 990907380030652486) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 9150503893848021368884) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 120959098388540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 131952334995496) (lf 90165322645540) (lf 10182981059645083369476)) (node (lf 9002857884217955877012) (lf 927851484870721564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 136352864600148) (lf 8120901719) (lf 8120901719)) (node (lf 16846119099) (lf 81367618715656) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 107214598209590) (lf 801734195918815274) (lf 121506840682637)) (node (lf 68723839311925) (lf 927847081589604392) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 1004400582834143244) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 1098987168514752520) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 9002893890470824935436) (lf 10000375941)) (node (lf 1035923583015338118) (lf 79167790317584) (lf 1099005860212703288) (lf 1035923583015338118)) (node (lf 1044953874296258756) (lf 963882476215304236) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449731119) (lf 1098983323579875366) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 878307490117713936) (lf 990899680093700116) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 85764860084252) (lf 127558113624144) (lf 92487031319406406267060242)) (node (lf 7583965201) (lf 864791189650931766) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 122610312052804) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 117660831105068) (lf 8560172045895129923620) (lf 1237127)) (node (lf 1107989974220062870) (lf 98959536521256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139083) (lf 963883575726997582) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 882795691481792520) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 1080971125435793466) (lf 8560136020396645777450) (lf 221199)) (node (lf 105565801316508) (lf 963882476215304232) (lf 105565801316508) (lf 105565801316508)) (node (lf 15369543845) (lf 860278798225293332) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 127558113624072) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1044956069225103372) (lf 13355901063)) (node (lf 58827026571307) (lf 864770297587662864) (lf 8560262131081817030716) (lf 58827026571307)) (node (lf 120410282221707) (lf 1080983764853276716) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200673872) (lf 860290894866645042) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1187857) (lf 783715955829489692) (lf 990910675210141716) (lf 1187857)) (node (lf 31339638579221) (lf 864776894657429532) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 927851486883987514) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393833) (lf 122610312101962) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 918829992434565166) (lf 990910676283883556) (lf 1269787)) (node (lf 67624059232299) (lf 927837185984806952) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 81368088477704) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 93462246801416) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 107215269625920) (lf 846774591849726002) (lf 1564815)) (node (lf 17248559293) (lf 1117012562409111592) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642341) (lf 1044957719029415956) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 7748371178268217606156) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 990885385905455116) (lf 155655)) (node (lf 1351843) (lf 1117005970372755534) (lf 1044938474622779448) (lf 1351843)) (node (lf 918844288368394372) (lf 918834384642424876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449960523) (lf 122606553006116) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3252619) (lf 8560054943508725055508) (lf 11476885643)) (node (lf 1351112876580175884) (lf 7084387473004291375120) (lf 9002956971651933814852) (lf 1351112876580175884)) (node (lf 13758980237) (lf 9150449850652492824628) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 122609640030264) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 100066497314856) (lf 801730897383931940) (lf 12013723795)) (node (lf 134702859460787) (lf 7084387479601361141788) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441649815) (lf 1116998269026631744) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 76969572139016) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478020867438799962124) (lf 918841538447507508) (lf 882796791798988838) (lf 10478020867438799962124)) (node (lf 1548349) (lf 1080963973643681832) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 122609640030216) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 103359462211592) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7231970430594467725324) (lf 7158066364012550996100)) (node (lf 1368103) (lf 131954482577520) (lf 120959835652152) (lf 1368103)) (node (lf 127008023109831) (lf 1080969471201902636) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957100675276) (lf 1004406082137194534) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 112709673787531) (lf 3506559) (lf 1098959680723943444) (lf 112709673787531)) (node (lf 16174817425) (lf 7896134284241535614992) (lf 945866977925791818) (lf 16174817425)) (node (lf 999912930287337614) (lf 8855364995867386429492) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582258228) (lf 1099000917242314812) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12147925139) (lf 95668450738220) (lf 1098968476816965668) (lf 12147925139)) (node (lf 31339772796951) (lf 109961632776220) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885015) (lf 1080983770759037018) (lf 16711885015) (lf 16711885015)) (node (lf 1711438235534573628) (lf 909808493555515400) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 121508719730837) (lf 1080971125167358006) (lf 882798990016839722) (lf 121508719730837)) (node (lf 33538661785629) (lf 1080969471201902632) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 1004406080392364044) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1044946171204288520) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 909804095912099852) (lf 13221666949)) (node (lf 22542605918217) (lf 837748699420753936) (lf 9002893916859104002108) (lf 22542605918217)) (node (lf 127557845983430) (lf 112158508154924) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194287) (lf 105014769418282) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 107212048072720) (lf 7748524305053594992660) (lf 5301723143)) (node (lf 102816485367955) (lf 837755296490520604) (lf 1044956073922723922) (lf 102816485367955)) (node (lf 47834460741651) (lf 1080973873946427446) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986667575) (lf 1099000917779185732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 131948912074796) (lf 8560181053094384680996) (lf 14429642899)) (node (lf 66524279136309) (lf 13422133288) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 120957285203976) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 109964250579008) (lf 120957688217642) (lf 1319067)) (node (lf 516143) (lf 112158508154920) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 105013293023252) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 666609714423037964) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3162467) (lf 6567779561946705330196) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 79170474704912) (lf 9003056046445689634876) (lf 90068884532267569981440010)) (node (lf 8634058124478226456770) (lf 6715425586424339398702) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952553) (lf 891817741525762098) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035389081661512728584) (lf 837759151358033948) (lf 6272640672762163413028) (lf 10035389081661512728584)) (node (lf 64325524299827) (lf 85767544471580) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 1080966172667183162) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 14967078992) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361555) (lf 95668451049518) (lf 1098999266364260388) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 819754091852234792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193519952724000) (lf 122606552645640) (lf 193519952724000) (lf 193519952724000)) (node (lf 1056881) (lf 1098971775351734280) (lf 1056881) (lf 1056881))) (node (node (lf 2214830097) (lf 119860190797914) (lf 9002893911361545863218) (lf 2214830097)) (node (lf 581699) (lf 810743593928343596) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 1004393987374891044) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162419) (lf 9002749775282748817420) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 801717704855011340) (lf 1138821)) (node (lf 1351717) (lf 119859854393428) (lf 945863679390810168) (lf 1351717)) (node (lf 1630279) (lf 864793387331960876) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 122610311790628) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3539321) (lf 801722102901522452) (lf 1155085)) (node (lf 11142328850567594819598) (lf 9150449830861283524624) (lf 1098999268511744068) (lf 11142328850567594819598)) (node (lf 14832738445) (lf 109963243061300) (lf 14832738445) (lf 14832738445)) (node (lf 2007157) (lf 127556167467064) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 107215269134376) (lf 801730898994544676) (lf 14161436819)) (node (lf 103915996881045) (lf 9150422815860589019164) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 1080976074177642572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 76971182751752) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1116999922052169780) (lf 972868784883367974) (lf 103914386186389)) (node (lf 68723839311931) (lf 918836583665713192) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 127558314950664) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 1098981670956531720) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 7748479264659274694668) (lf 2483101701)) (node (lf 56628540137479) (lf 6641530507245635469328) (lf 134148203872312) (lf 56628540137479)) (node (lf 7896134315035445444742) (lf 113263120072748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15705342156) (lf 909832139229970470) (lf 15705342156) (lf 15705342156))) (node (node (lf 112710479126669) (lf 734172510832263184) (lf 846758099175309332) (lf 112710479126669)) (node (lf 131954281660560) (lf 963849490866536464) (lf 9002956974950468698186) (lf 131954281660560)) (node (lf 5436465229) (lf 1116991671688134708) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320629) (lf 1004413780731969604) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 100066497314860) (lf 846766895268331556) (lf 12147925125)) (node (lf 93696104730988573316399126) (lf 8855355975473992138780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 67626072694859) (lf 927853679062138956) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 120956211331080) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939732) (lf 109964250529850) (lf 1044928579018096682) (lf 8117414157133615939732)) (node (lf 106115557187765) (lf 113263120072744) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443580645) (lf 1004418175020449804) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 14764605448) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 972854491232206860) (lf 2617319431)) (node (lf 57727112241161) (lf 927820693310341136) (lf 9002902924058358759484) (lf 57727112241161)) (node (lf 58829979639883) (lf 113258019799084) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 882810541734133802) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 1116999919636250640) (lf 9002920916466635718676) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 85767544438812) (lf 1098999269853921368) (lf 6863008549520194945170)) (node (lf 102157552558725185994768402) (lf 1080963973643927606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 122610312069190) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860629) (lf 13087244332) (lf 8560199067492894195748) (lf 14563860629)) (node (lf 35737953542185) (lf 117653515894824) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 981902372551442516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 91263223513096) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 107215269298240) (lf 1098999266766913578) (lf 1826977)) (node (lf 1564847) (lf 113258019799080) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 6125057699778824273932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292932182020) (lf 3211625) (lf 738671708118220820) (lf 1188972292932182020)) (node (lf 1053944579064422562) (lf 900815592649768976) (lf 9002902928456405270596) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 109962840735790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 1044957721042681906) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170764) (lf 109964250284060) (lf 7969741127546529169444) (lf 87970662170764)) (node (lf 33538930286629) (lf 1116978477548273692) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 109964048367680) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 122610312167506) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627475) (lf 981880387217866798) (lf 9002812839971183280166) (lf 12550627475)) (node (lf 103916399583387) (lf 918833285130780712) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 105015306240008) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 103358120001544) (lf 17249018049) (lf 17249018049))) (node (node (lf 270353) (lf 112155823800355) (lf 120958225088562) (lf 270353)) (node (lf 1630403) (lf 109962840096812) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 1004400584444756004) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 747674509326467084) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 882782497342423052) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 13087244372) (lf 1098986069003108408) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 1080966172666970156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925291) (lf 1099000915631702052) (lf 1925291) (lf 1925291))) (node (node (lf 24740957921293) (lf 3391869) (lf 882786895388934164) (lf 24740957921293)) (node (lf 11745419407) (lf 109960827142160) (lf 945864778902536262) (lf 11745419407)) (node (lf 61028331806795) (lf 1117002670831239220) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867109) (lf 882810542942093372) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46732801187861) (lf 10939433000) (lf 846766893926121508) (lf 46732801187861)) (node (lf 846776247694688404) (lf 864776895999770652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 1117005970708299854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 1098955282677071880) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 878307492667850806) (lf 990910676418101286) (lf 121508719730843)) (node (lf 68723570860077) (lf 1116994970222805032) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 860277698176778252) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 1098986069003108360) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 9002857861673805905932) (lf 4630618117)) (node (lf 127005875364007) (lf 7600761199080276983824) (lf 1044953867785797688) (lf 127005875364007)) (node (lf 119310502125765) (lf 131954818023468) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584210991) (lf 1004421475300212774) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 878301992559493136) (lf 9002857866071852417044) (lf 918813498284261508)) (node (lf 32439284441139) (lf 79173159387152) (lf 1098993765584617552) (lf 32439284441139)) (node (lf 62127843434513) (lf 9150666023434607001652) (lf 62127843434513) (lf 62127843434513)) (node (lf 136355885498548) (lf 945863686705791044) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 5838659603) (lf 13423370284) (lf 9002857874867945439268) (lf 5838659603)) (node (lf 135801968320663) (lf 927827293467426844) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558312547386998810) (lf 1117004865827668044) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 974959) (lf 765702099425329160) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 102265520816186) (lf 7453331375972059414570) (lf 270363)) (node (lf 864795044787683484) (lf 136352864600104) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876165) (lf 1098983321835044876) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 1044950569250865160) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 990907376138338316) (lf 4765048839)) (node (lf 57728185999369) (lf 1080943082922639376) (lf 1044938474622943292) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 136347495596076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 1044940128319766570) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 85764860043292) (lf 1098959680724140052) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 783712100156801052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 864793388674187322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 1098987173548294214) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757994446996) (lf 837765199141748782) (lf 120957285564452) (lf 118757994446996)) (node (lf 11511308765289750364200) (lf 8321859624) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832844956) (lf 131949717749844) (lf 14832844956) (lf 14832844956)) (node (lf 9445859000902036996286) (lf 972868784883023880) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1080969474624847936) (lf 972875381952938034) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 8322187304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 945860935041040404) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 7231862344203410636812) (lf 3440941) (lf 3440941)))) (node (node (node (lf 5033287691) (lf 3375473) (lf 6936723450620822208532) (lf 5033287691)) (node (lf 33538124898341) (lf 7527082309176361648144) (lf 9002920942854914785348) (lf 33538124898341)) (node (lf 42336231399437) (lf 819754093865517108) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 105015977410616) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 6936741473815424745508) (lf 3422724115)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 918839882737614912) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1044957723592818776) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698373275) (lf 1116988376039227438) (lf 972868784883171366) (lf 14698373275)) (node (lf 138001260109995) (lf 1080962874132037672) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 122608700391432) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 115454224302088) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 112163273277516) (lf 1098999267303784498) (lf 12953329821)) (node (lf 11953940565911115702338) (lf 864790088797028396) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803273) (lf 1004406082002976804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211577) (lf 9002758782482003574796) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 765688907835981836) (lf 155653)) (node (lf 319523) (lf 981897981551394894) (lf 103359462211640) (lf 319523)) (node (lf 125907840344261) (lf 98964368425004) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117024664621465800) (lf 909832139095752740) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624254603) (lf 3539313) (lf 6936741465019331723284) (lf 13624254603)) (node (lf 1351112876580225060) (lf 7084369458605781860368) (lf 1098986069003206724) (lf 1351112876580225060)) (node (lf 112713566560397) (lf 900825490670485556) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 122609103093816) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 95668450738216) (lf 990885387516067876) (lf 10403094675)) (node (lf 64324987297813) (lf 9150395794262824747036) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1080969471202066496) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185305) (lf 666609712007053320) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 33537050976269) (lf 837768497676632116) (lf 846767994779959334) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 109963377033256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 12818448392) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 882808885621522440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3162439) (lf 120955674755084) (lf 1597579)) (node (lf 125355399856260) (lf 1117012567442522202) (lf 1098987168514752568) (lf 125355399856260)) (node (lf 127008023060679) (lf 105558753935404) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 105014500982822) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 972858889278521364) (lf 81000834017446539126980612)) (node (lf 12953444497) (lf 7600977371862391160848) (lf 9002956972751445442630) (lf 12953444497)) (node (lf 113813078204559) (lf 918833288352202804) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 122610311987260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 136350381572136) (lf 972867685371543588) (lf 83418980840616371454885892)) (node (lf 1098981675319459988) (lf 109961632448540) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901717) (lf 13422788692) (lf 8120901717) (lf 8120901717)) (node (lf 1130536563082215610) (lf 846758097832804360) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121508719763613) (lf 963877534855512118) (lf 990889785965297706) (lf 121508719763613)) (node (lf 35738221912093) (lf 105558753935400) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 105012756152332) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 945866977925742600) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 891789697402585100) (lf 11074117765)) (node (lf 1035927981061849222) (lf 783705503087001616) (lf 882808886426894396) (lf 1035927981061849222)) (node (lf 118760746303684) (lf 981896874993221676) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 1099000915765919782) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 109960826740752) (lf 8560172037099036901396) (lf 3154255887)) (node (lf 102816619602099) (lf 783712100156768284) (lf 134155183489104) (lf 102816619602099)) (node (lf 12396716465226540220432) (lf 9150449851752004452406) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147495) (lf 1044942878508122180) (lf 8121147495) (lf 8121147495))) (node (node (lf 1499287) (lf 119857706909740) (lf 9002893903664964468772) (lf 1499287)) (node (lf 9076653868811560468630) (lf 100059182366760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 1080977167783460942) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 909817289648668680) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 1116999922454822970) (lf 882798990822244394) (lf 188431)) (node (lf 532543) (lf 981896874993221672) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 134155183489032) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1098999264753647628) (lf 13356032135)) (node (lf 58827831894059) (lf 109960826814480) (lf 9002983988851651575868) (lf 58827831894059)) (node (lf 129207314800843) (lf 1117024657037197356) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 1004406082942500914) (lf 16175194345) (lf 16175194345))) (node (node (lf 44531361882121) (lf 878297595318222876) (lf 1044956069761974292) (lf 44531361882121)) (node (lf 64325255864371) (lf 109961632120860) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369429) (lf 1080973874214862906) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440393785) (lf 1044946177043005514) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3959660571) (lf 918841538044854318) (lf 8560262117887677497380) (lf 3959660571)) (node (lf 32439015923739) (lf 1080959575597105192) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 105013292728328) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 846770192460890120) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 113263121031246) (lf 990895284060389426) (lf 1826959)) (node (lf 1153027620231151776) (lf 1117024657037197352) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642281) (lf 1098983322371915796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 7969732107153134878732) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8560054939110678544396) (lf 155659)) (node (lf 1368227) (lf 113260637421646) (lf 1098981670956531768) (lf 1368227)) (node (lf 8412634141899923931268) (lf 100061195714604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 945860936114782244) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624369291) (lf 3375481) (lf 9002776801278559600660) (lf 13624369291)) (node (lf 1433647) (lf 837748701165731856) (lf 990910678431367236) (lf 1433647)) (node (lf 14832738501) (lf 864790092823658548) (lf 14832738501) (lf 14832738501)) (node (lf 16846315699) (lf 118760074313784) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 102265520603176) (lf 6936777502612443775012) (lf 14161207443)) (node (lf 99517816152213) (lf 900822190524940316) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 927853686846767180) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933528) (lf 846753699786227720) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478020865789331144716) (lf 107214463991860) (lf 7748515307749944885286) (lf 10478020865789331144716)) (node (lf 35738222026805) (lf 1116992771199516712) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 14764466184) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 972880879511109640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7305757406889440149516) (lf 1089541)) (node (lf 30239724216359) (lf 136352529088632) (lf 118753162035256) (lf 30239724216359)) (node (lf 118211393151111) (lf 1116998268757737516) (lf 118211393151111) (lf 118211393151111)) (node (lf 16108044516) (lf 882810541465698342) (lf 16108044516) (lf 16108044516))) (node (node (lf 112710479093899) (lf 3539327) (lf 7231970434992514236436) (lf 112710479093899)) (node (lf 12886327440) (lf 8043708236831480463376) (lf 120959835701322) (lf 12886327440)) (node (lf 1071978770998050958) (lf 9150512901047276126260) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434528969722038816768052) (lf 891820491177246788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99516339626131) (lf 98966985670700) (lf 7231970443788607258660) (lf 99516339626131)) (node (lf 65424633258023) (lf 7600977378459460927516) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885001) (lf 1117024662405972080) (lf 16711885001) (lf 16711885001)) (node (lf 1711436586065756220) (lf 81369229328392) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 121508719730829) (lf 107214598537270) (lf 93463857528874) (lf 121508719730829)) (node (lf 68723570810925) (lf 1116998268757737512) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564517) (lf 882810539720867852) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 1098989367538040840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 990902978091761676) (lf 13221798021)) (node (lf 57727112241189) (lf 864770297587630096) (lf 891816085681651772) (lf 57727112241189)) (node (lf 127557845983428) (lf 113255335444524) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943823) (lf 122606955462698) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 8560181044298291658772) (lf 5301985295)) (node (lf 133603213615283) (lf 864776894657396764) (lf 1098999269451268178) (lf 133603213615283)) (node (lf 63228026216531) (lf 1117002670965456950) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 1004413780866187334) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 136350381572140) (lf 909817290051633188) (lf 12282159239)) (node (lf 35737953558569) (lf 112155286667304) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 963883578277150798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 1044925280483049480) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 918841539252813888) (lf 1044928579018293290) (lf 1319063)) (node (lf 1581247) (lf 113255335444520) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 122605479067668) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 6936642381429482881036) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 738671706507608084) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1080943082922672144) (lf 891820483728162884) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 9150395804158429397038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974505) (lf 1004411580500721714) (lf 1974505) (lf 1974505))) (node (node (lf 10035389081661512712200) (lf 878304192388087836) (lf 747687701855387684) (lf 10035389081661512712200)) (node (lf 29140480991253) (lf 963856087935975452) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 102262903570490) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077753) (lf 127556167467088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 107214061338670) (lf 9003056033251550101540) (lf 10537361547)) (node (lf 103916399648939) (lf 837768490630152232) (lf 103916399648939) (lf 103916399648939)) (node (lf 193522637144096) (lf 105014500835336) (lf 193522637144096) (lf 193522637144096)) (node (lf 8657969217) (lf 97861903990792) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 131954818441328) (lf 9002902918560800620594) (lf 4362346525)) (node (lf 614467) (lf 819750793317302316) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 860280998322323492) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227955) (lf 6272640659568023879692) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 990889783952031756) (lf 1204357)) (node (lf 29140078370853) (lf 131952334995540) (lf 972885277557686328) (lf 29140078370853)) (node (lf 56630687948871) (lf 109963645501484) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958123) (lf 1044940127917113380) (lf 1958123) (lf 1958123))) (node (node (lf 15944059559947) (lf 3187075) (lf 7748434233061047418900) (lf 15944059559947)) (node (lf 11745452199) (lf 864770301614358544) (lf 9003056050843736145988) (lf 11745452199)) (node (lf 990904631520952460) (lf 963880283500363828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 127558314950712) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 13423108136) (lf 990889785562644516) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 837755300919853084) (lf 134702859460773) (lf 134702859460773)) (node (lf 8191327264458147414166) (lf 113263120121934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 972854491231649800) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 107214464319540) (lf 120957419782182) (lf 121506572230805)) (node (lf 33539064504365) (lf 102260219002920) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 134153237331976) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 107757508788232) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 7969840193544191967244) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 7084252365015470014480) (lf 972892974139195448) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 13422460972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16107995340) (lf 1004413778718703654) (lf 16107995340) (lf 16107995340))) (node (node (lf 112710479093893) (lf 89619861667856) (lf 7748479269057321205780) (lf 112710479093893)) (node (lf 131954281660560) (lf 981863889644453904) (lf 1098999268914397258) (lf 131954281660560)) (node (lf 44535523155985) (lf 98964368687156) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641205941) (lf 107757508788287) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626117) (lf 102265520603180) (lf 7969840206738331500580) (lf 99516339626117)) (node (lf 100617327796375) (lf 9150503880653881835548) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558312547387064394) (lf 963882476215369804) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1056879) (lf 1044916484389896200) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939724) (lf 918841538850160698) (lf 1098971775351849002) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 13422460968) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 122610311593996) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 127550328799240) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 120955674951692) (lf 4764803079)) (node (lf 31338833158153) (lf 79170474672144) (lf 990902981312987196) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 117653516222508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 1004410480452206634) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 89619862355984) (lf 945837291111841812) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 1080949679992406044) (lf 9003056061838852423768) (lf 8929061901273753084066)) (node (lf 102158438020455122562727954) (lf 1116992771199762486) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 1044943978019749958) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563942549) (lf 810743601377476654) (lf 9002920925262728740900) (lf 14563942549)) (node (lf 66524816023605) (lf 119852807585832) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733389981) (lf 1080981565829988436) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023615) (lf 846767993437601800) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 963877535526600768) (lf 9003056036550084984874) (lf 1269911)) (node (lf 1581121) (lf 117653516222504) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1004411578487455764) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 6567779557548658819084) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3309929) (lf 990882087907393556) (lf 1138699)) (node (lf 1053937981793255562) (lf 6715425569931664982032) (lf 909834882237677636) (lf 1053937981793255562)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 1098976173398417458) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 927831143905607708) (lf 990883188492779556) (lf 1204243)) (node (lf 33538930286613) (lf 85770228826140) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623764) (lf 1080973874617516096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 113643749955258445950812216) (lf 1044957723190165586) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 981891932828155950) (lf 846767993437749286) (lf 14698111123)) (node (lf 138001394393259) (lf 927840484519739432) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 12818251784) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 107756703383560) (lf 17248952513) (lf 17248952513))) (node (node (lf 532513) (lf 112163272949836) (lf 1098976173398556722) (lf 532513)) (node (lf 1663171) (lf 1080959575597105196) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 105014366765092) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 7969741114352389636108) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 891789696731381772) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 981902379597906006) (lf 108857020432440) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 1116994970222805036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 860280998456541222) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3416479) (lf 891794094777892884) (lf 42333143965709)) (node (lf 16040452263) (lf 981894679593959440) (lf 120959567265862) (lf 16040452263)) (node (lf 61028197556295) (lf 109963243388980) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 1004410481660166204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182836931262867980292) (lf 13086916648) (lf 882795691481956388) (lf 10182836931262867980292)) (node (lf 1098981675319574692) (lf 9150449837458353291292) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 113263120449614) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 738671705165299720) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 109964250497078) (lf 8560262118987189125158) (lf 88521223348365)) (node (lf 68723570860061) (lf 102262903357480) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1004392886252634124) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 972886377069330440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 882782498147827724) (lf 2483200005)) (node (lf 127005875298439) (lf 702640712344371216) (lf 1098997064119550008) (lf 127005875298439)) (node (lf 128106595147973) (lf 136352864600108) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 120959098208294) (lf 7449960527) (lf 7449960527))) (node (node (lf 918820095555379338) (lf 837759150552727568) (lf 7305793440084505690132) (lf 918820095555379338)) (node (lf 32439284424723) (lf 8855401004873196158992) (lf 120960775290960) (lf 32439284424723)) (node (lf 7583965261) (lf 1116991671956865076) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004498612) (lf 972885284470063172) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838659591) (lf 112163272884268) (lf 7453367401470543560740) (lf 5838659591)) (node (lf 855784546461073558) (lf 1080949679992766492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733439179) (lf 112158508220492) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899582) (lf 801730896981164040) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 270359) (lf 107214866645050) (lf 846770193803214890) (lf 270359)) (node (lf 105565801365684) (lf 13422788648) (lf 105565801365684) (lf 105565801365684)) (node (lf 1876133) (lf 1099000914021089292) (lf 1876133) (lf 1876133)) (node (lf 3490079) (lf 1098993765584617480) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 9002956940865608237068) (lf 11208351879)) (node (lf 1400875) (lf 1116971880478474256) (lf 1098981670956695612) (lf 1400875)) (node (lf 120410416455883) (lf 8322187308) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138960) (lf 1099000916034355242) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13892706439) (lf 89620667007004) (lf 990907376675209236) (lf 13892706439)) (node (lf 1482805) (lf 810733698323677212) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 9150449853951027707962) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 14496743572) (lf 864786796906020910) (lf 1044925280483409956) (lf 14496743572)) (node (lf 11511308769138242388008) (lf 819750793317302312) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 121510666272924) (lf 1117024657305698416) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067577) (lf 120957419438088) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 1080971125838446656) (lf 120958224891954) (lf 1237135)) (node (lf 11806492703664705601568) (lf 1080981565829988392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 972882532805312532) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 7305649320498383061004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033517067) (lf 3408241) (lf 7231871355800711905300) (lf 5033517067)) (node (lf 24741897609229) (lf 7600869285471334072336) (lf 945863679390908484) (lf 24741897609229)) (node (lf 44535388872717) (lf 9150404814656219037748) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 122608163455032) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 1116999920441557020) (lf 7231889378995314442276) (lf 5570207763)) (node (lf 64325255864341) (lf 900818891990007836) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713788998) (lf 9150503900445091135552) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775456473) (lf 127558315901032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618171440365453450) (lf 1116999921649516590) (lf 120957419585574) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 1116991671687872552) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 108864469516296) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 118753161838600) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 113260637093966) (lf 9003056040948131495986) (lf 1319057)) (node (lf 11953868503918561476612) (lf 109963242799148) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9150666052579048063176) (lf 882810541331480612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277113) (lf 6567806579146423091212) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7748398199865981878284) (lf 286725)) (node (lf 352291) (lf 1080977173353726030) (lf 972880879511109688) (lf 352291)) (node (lf 112713432342661) (lf 864791188308672556) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117024664621449416) (lf 1004413778584485924) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11476787339) (lf 3277173) (lf 7305676346494193844244) (lf 11476787339)) (node (lf 1351104630041640972) (lf 819734302656217104) (lf 990907379896434756) (lf 1351104630041640972)) (node (lf 14832738507) (lf 7527136372163099492404) (lf 14832738507) (lf 14832738507)) (node (lf 16577880275) (lf 14965932088) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 107214061027368) (lf 8560054952304818077732) (lf 12013707411)) (node (lf 103915996995749) (lf 810733703155580956) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415315) (lf 1116998268757901376) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 738667307118723080) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85835946946058649289785356) (lf 878307492533633076) (lf 990895283255083046) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 918834384642424872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 14965932040) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 891816085010481160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1044912086343680012) (lf 1335443)) (node (lf 1026919682161262724) (lf 119859854671962) (lf 111056043720760) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 963875879145439276) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175161549) (lf 122606687027238) (lf 16175161549) (lf 16175161549))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 120956211626004) (lf 81000834017453136196747268)) (node (lf 16174817455) (lf 918813494458548240) (lf 1044956073117417542) (lf 16174817455)) (node (lf 131405532717199) (lf 927840484922605620) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582389332) (lf 1044957721713770556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645553156100) (lf 10939760680) (lf 120957285367844) (lf 10182981059645553156100)) (node (lf 1499191) (lf 1080973872201596956) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1080981571735781462) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711438235534573684) (lf 882786895388639240) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 103914386137229) (lf 981884785264377910) (lf 9002812842170206535722) (lf 103914386137229)) (node (lf 68723839311917) (lf 963875879145439272) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 122604942196748) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 972888576092618760) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 8560181039900245147660) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 810727101253877776) (lf 990899682778054716) (lf 8486322024707295297670)) (node (lf 127556839325892) (lf 1080976068271767596) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194343) (lf 860285396771553322) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 109964250185744) (lf 9002893894868871446548) (lf 5301739535)) (node (lf 100617462112403) (lf 810733698323644444) (lf 1099005860212703312) (lf 100617462112403)) (node (lf 1728595) (lf 864791192335286326) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1044957722250641476) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 119859854393388) (lf 891802891542118436) (lf 1761431)) (node (lf 35737953558581) (lf 102258474057768) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855771) (lf 1117005965339295822) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 90165322481672) (lf 2105535) (lf 2105535))) (node (node (lf 516111) (lf 102265521143866) (lf 9002893906963499352106) (lf 516111)) (node (lf 516155) (lf 1080976068271767592) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1004396185324437524) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1099005860212703240) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995751956615) (lf 3514795) (lf 9003056020057410568204) (lf 891803995751956615)) (node (lf 90068884478223274941366282) (lf 918813493921415184) (lf 1044956072446328892) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 131949717749804) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974511) (lf 882810542271004722) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 819744752848519196) (lf 1098999265290518548) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 918820090991181852) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 109963646042170) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440295481) (lf 1044957722653294666) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 9002983975657512042532) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 1116988373152940072) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827023) (lf 122605478772744) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 120957687906312) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627507527822) (lf 13423370324) (lf 9002857882564526833714) (lf 8191210140627507527822)) (node (lf 1597507) (lf 131949717749800) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 1099000914557960212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 990882087370522636) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 9002776796880513089548) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 113262784905294) (lf 909834881834975288) (lf 1400995)) (node (lf 1026930679425286276) (lf 1080963973643681836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266891) (lf 1004418176631062564) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3424633) (lf 801722101290909716) (lf 13624500363)) (node (lf 61026049810471) (lf 900825488254566416) (lf 9002983993249698086980) (lf 61026049810471)) (node (lf 121509793800333) (lf 918844287226576948) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 122610042732600) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 107214866432040) (lf 7231925407792333471780) (lf 12013756563)) (node (lf 134702322573477) (lf 7527109337371195686940) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 112163608494156) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186392) (lf 882782497342062600) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10478020867438799912972) (lf 963877534721294388) (lf 990899681301659686) (lf 10478020867438799912972)) (node (lf 35738222026797) (lf 100063880069160) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 14967078920) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 120958896013320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7453331359479384997900) (lf 872488965)) (node (lf 30239724199943) (lf 702640709391581200) (lf 14764605496) (lf 30239724199943)) (node (lf 127007486173319) (lf 105561438289964) (lf 127007486173319) (lf 127007486173319)) (node (lf 131957100675276) (lf 1004410480183771174) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 86321394720901) (lf 13086916643) (lf 7305757411287486660628) (lf 86321394720901)) (node (lf 16107700398) (lf 9150512881256066826256) (lf 1098989367538090058) (lf 16107700398)) (node (lf 1071978770998018190) (lf 927840487606960180) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676543674628493180980) (lf 1004411581708681284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312389) (lf 98960543219756) (lf 7305757420083579682852) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 918820091528314908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 131954818121840) (lf 136354006221000) (lf 136354006221000)) (node (lf 1711438235534524476) (lf 945837291111350280) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 6936696433977169445004) (lf 864793393975787578) (lf 972870983906426922) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 105561438289960) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 1004410478438940684) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 115454224498696) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882795696851353733) (lf 3408215) (lf 9002920912068589207564) (lf 882795696851353733)) (node (lf 31338833174537) (lf 109960826781712) (lf 7969885255928744820796) (lf 31338833174537)) (node (lf 1663051) (lf 963883575726948396) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 860290894329774122) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 9002902902068126203924) (lf 9731956875)) (node (lf 102816619585683) (lf 109961632088092) (lf 9003056058540317540434) (lf 102816619585683)) (node (lf 50033618214931) (lf 918834385179476022) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 136352529055788) (lf 7748542328248197529636) (lf 14429642887)) (node (lf 66524816023607) (lf 113254932512808) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 9150666037728258162766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 1098968476816801800) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 927847087293972544) (lf 1098971775352045610) (lf 1319055)) (node (lf 1564859) (lf 1080977167783411752) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1004406080929234964) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 666609716033650700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188972292462395396) (lf 3342691) (lf 6936714443421567451156) (lf 1188972292462395396)) (node (lf 129205167055019) (lf 1116971880478507024) (lf 7748524331441874059332) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 918844286823923758) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105585) (lf 122610311905330) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 864780749122306076) (lf 6936723459416915230756) (lf 9731956877)) (node (lf 64324987412517) (lf 981870486713892892) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 918844288031883328) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305946681) (lf 127558314950736) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 963865988708352046) (lf 6936741474914936373286) (lf 12550643867)) (node (lf 103916399648923) (lf 864790088797028392) (lf 103916399648923) (lf 103916399648923)) (node (lf 193522637078560) (lf 122606686879752) (lf 193522637078560) (lf 193522637078560)) (node (lf 1056833) (lf 120958224842760) (lf 1056833) (lf 1056833))) (node (node (lf 270365) (lf 131954818703472) (lf 9002920932959310135346) (lf 270365)) (node (lf 680003) (lf 837765192095219756) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1004396186398179364) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 747674507715854348) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 9002812825677532119052) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 131954482479188) (lf 120959432949816) (lf 88253503491431971867082756)) (node (lf 47834057990151) (lf 918836583665713196) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 1044957720103157796) (lf 2056427) (lf 2056427))) (node (node (lf 24740957888523) (lf 3219847) (lf 9002812830075578630164) (lf 24740957888523)) (node (lf 11745452175) (lf 918844284810657808) (lf 909835981749305414) (lf 11745452175)) (node (lf 1695823) (lf 981894682009878580) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 134153237332024) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 13423370280) (lf 8560090981101837107236) (lf 1220629)) (node (lf 134702859460757) (lf 900825489059872796) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 981897981886939214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 120955674394632) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 878304194132918326) (lf 1044926379995037734) (lf 103914386186381)) (node (lf 68723570860085) (lf 963872580610506792) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 134155384815624) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 945863679390810120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 990895281510252556) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 900805697044971536) (lf 1098993765584617528) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 117661166649388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 105014501179430) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 89619861700624) (lf 990895282047123476) (lf 702640716170477700)) (node (lf 16107700368) (lf 1080943082922999824) (lf 120960372588624) (lf 16107700368)) (node (lf 7583965263) (lf 9150548929844295155764) (lf 7583965263) (lf 7583965263)) (node (lf 136355885498596) (lf 107764957970500) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 810733704834072708) (lf 105564055535660) (lf 990895283120865316) (lf 810733704834072708)) (node (lf 135801968418983) (lf 918820094212669468) (lf 135801968418983) (lf 135801968418983)) (node (lf 1558295504352788506) (lf 981896874993287244) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1007735) (lf 1098959680723648520) (lf 1007735) (lf 1007735))) (node (node (lf 8117414155484147122316) (lf 927843788759089210) (lf 7231970447087142141994) (lf 8117414155484147122316)) (node (lf 103916399665309) (lf 119860189937704) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638241445) (lf 1044940126306500620) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 134148203872264) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 1044912086343876620) (lf 4764852231)) (node (lf 57728185999397) (lf 963849490866176016) (lf 8560199080687033729084) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 119852807913516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 1004411579963850794) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 107212048400400) (lf 120956211822612) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 1116978477548240924) (lf 1099005867192123496) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 900825491073138746) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 1044957722384859206) (lf 16577880247) (lf 16577880247))) (node (node (lf 10738647188) (lf 819750800632234030) (lf 945846087204864036) (lf 10738647188)) (node (lf 66524279119913) (lf 131948911886376) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832845004) (lf 1080983764853276756) (lf 14832845004) (lf 14832845004)) (node (lf 1958079) (lf 91264834125832) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 981890282822516800) (lf 846774590507515954) (lf 1269903)) (node (lf 11806208975238779568160) (lf 131948912214056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 1004413777510744084) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 738667308461096972) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2885787659) (lf 3342697) (lf 9002749779680795328532) (lf 2885787659)) (node (lf 1053944578863022218) (lf 7084360451406527102992) (lf 7748542345840383574084) (lf 1053944578863022218)) (node (lf 44535388921925) (lf 7084369478396991160372) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679219) (lf 1098983324385181746) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 107212853379100) (lf 8560036937906308562980) (lf 1543675923)) (node (lf 64325524332597) (lf 900815593455075356) (lf 64325524332597) (lf 64325524332597)) (node (lf 12544308436063486509076) (lf 1117002671636545600) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 113643749955258445145505848) (lf 1098993770618060882) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627467) (lf 1080959579020197934) (lf 882796790993584166) (lf 12550627467)) (node (lf 138001394393243) (lf 98961684070440) (lf 138001394393243) (lf 138001394393243)) (node (lf 942181) (lf 14965735432) (lf 942181) (lf 942181)) (node (lf 141303889133760) (lf 111055640920072) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1319069) (lf 1080976071694614604) (lf 9002956961756329164850) (lf 1319069)) (node (lf 1728707) (lf 819754091852234796) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 122606552809508) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506487) (lf 990883186882166796) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 909804095509299212) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 1080981571400237142) (lf 945864778902454328) (lf 88255274414894044026257412)) (node (lf 118211393167559) (lf 102262903357484) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 1004396186532397094) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 3441021) (lf 909808493555810324) (lf 42334217707533)) (node (lf 16040452239) (lf 1080973871396290576) (lf 1044943972181082182) (lf 16040452239)) (node (lf 12322920481182758551566) (lf 7600977391653600460852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727597867061) (lf 1004411581171810364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981046450943836164) (lf 119857706909736) (lf 891802890870915108) (lf 10182981046450943836164)) (node (lf 1098981675319574676) (lf 864776898684125212) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973401685) (lf 117661166649428) (lf 5973401685) (lf 5973401685)) (node (lf 16846250203) (lf 765693303332175880) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 918841538581725238) (lf 9002983976757023670310) (lf 121506840682645)) (node (lf 35738221977645) (lf 109964048203816) (lf 35738221977645) (lf 35738221977645)) (node (lf 1597603) (lf 860278797688422412) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 120959567183880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 7969876222341210996748) (lf 4630683653)) (node (lf 819750800901554310) (lf 8855139796094808195088) (lf 127558113624120) (lf 819750800901554310)) (node (lf 128107668906183) (lf 13422788652) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927759) (lf 122610311807014) (lf 7449927759) (lf 7449927759))) (node (node (lf 918820095354028164) (lf 878304191582781456) (lf 7453367392674450538516) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 9150666003643397701648) (lf 1044953867785797712) (lf 92487031301390908245950482)) (node (lf 5436448785) (lf 900825490804703286) (lf 5436448785) (lf 5436448785)) (node (lf 134706416615604) (lf 1004421477313478724) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5838921751) (lf 113260637044780) (lf 882795692287361060) (lf 5838921751)) (node (lf 1107989974220161190) (lf 85770229153820) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139091) (lf 9150548943038434689100) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 90163711868936) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 963877535123947578) (lf 7969840210036866383914) (lf 270351)) (node (lf 105565801365660) (lf 927853678659469352) (lf 105565801365660) (lf 105565801365660)) (node (lf 16443547845) (lf 860277698713649172) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 1044953867785797640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 990910674673270796) (lf 13355835527)) (node (lf 32438747504683) (lf 79173159026704) (lf 990907379359563836) (lf 32438747504683)) (node (lf 129206509478091) (lf 1080981565829988396) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200723024) (lf 105015306289202) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892968591) (lf 85766403620892) (lf 8560235087493820203028) (lf 13892968591)) (node (lf 33538930286643) (lf 819740897712635932) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 864793391358541882) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 122609103142986) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14496825494) (lf 878307492130979886) (lf 1098968476817162276) (lf 14496825494)) (node (lf 1531963) (lf 109962840096808) (lf 1531963) (lf 1531963)) (node (lf 121510666272924) (lf 105012755791880) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067569) (lf 1044926379994693640) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 1116999922857476160) (lf 1044932977064607794) (lf 1564823)) (node (lf 11806492703664705568800) (lf 1117010363385823272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 122610311659540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506477) (lf 7453223273088327909388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3457393) (lf 7748380189865518874644) (lf 9597722763)) (node (lf 33538124898317) (lf 810727103401459728) (lf 972885277557784644) (lf 33538124898317)) (node (lf 1495239061920104460) (lf 7084387492795500675124) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577896691) (lf 107764957872184) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 89620667662364) (lf 765702101975515172) (lf 3422773267)) (node (lf 33538661720085) (lf 7527082315773431414812) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 918839885421969472) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283625) (lf 134155385667700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 95668451377198) (lf 1044926379994841126) (lf 1286173)) (node (lf 138001260044443) (lf 98964368425000) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 122608834625544) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 14764408840) (lf 3219847) (lf 3219847))) (node (node (lf 1581217) (lf 113262784577614) (lf 882808885621522488) (lf 1581217)) (node (lf 11953940561512599404548) (lf 98961684070444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 1004410480049553444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326265) (lf 765688906225369100) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 7969759128750899150860) (lf 90119)) (node (lf 417827) (lf 1117005968225271886) (lf 120958896013368) (lf 417827)) (node (lf 1026932878649893058) (lf 109963377033260) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925227) (lf 105014366961700) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3309941) (lf 7748398204264028389396) (lf 13624270987)) (node (lf 1351112876580225036) (lf 9150404794865009737744) (lf 8560235113882099269700) (lf 1351112876580225036)) (node (lf 121509793849485) (lf 864790090139303988) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 115461539381304) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 98966985670696) (lf 9002776810074652622884) (lf 14161191059)) (node (lf 103915996995733) (lf 7527091322972686172188) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 105561438453824) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284712) (lf 747674506507681800) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478020867438799962132) (lf 109964250480692) (lf 8560136018197622521894) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 100061195714600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 115461539381256) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 909830483788398600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1098955282677432332) (lf 1597587)) (node (lf 1026919682161262724) (lf 1117024662070427760) (lf 972888576092618808) (lf 1026919682161262724)) (node (lf 127007083520135) (lf 981890277923356716) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175112397) (lf 860290894061338662) (lf 16175112397) (lf 16175112397))) (node (node (lf 86321394720907) (lf 3408255) (lf 1044916484390191124) (lf 86321394720907)) (node (lf 16174669969) (lf 927820693713305616) (lf 1098999268645961798) (lf 16174669969)) (node (lf 1071978770998051014) (lf 7896134304032744914996) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389300) (lf 1098983325056270396) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537312403) (lf 13087244328) (lf 1044925280483213348) (lf 10537312403)) (node (lf 31339772796967) (lf 1117002669220626460) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 1117010368754810966) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619388) (lf 891794094777597960) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572181645) (lf 981891933365026870) (lf 846770192461004842) (lf 121506572181645)) (node (lf 68723839311901) (lf 981890277923356712) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 860290892316508172) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 120959835652104) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 9002902897670079692812) (lf 11074183301)) (node (lf 31338833174565) (lf 819734300642836496) (lf 8560172059089269456956) (lf 31338833174565)) (node (lf 1044953874296258756) (lf 1117004865827602476) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194319) (lf 1004400584847409194) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 927848735286345744) (lf 891794095449096212) (lf 5301723147)) (node (lf 133602945179827) (lf 819740897712603164) (lf 990910679370891346) (lf 133602945179827)) (node (lf 50033618231379) (lf 109963377279030) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 1098986074036666436) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 131948911886371) (lf 7969885242734605287460) (lf 12282159251)) (node (lf 31339772813353) (lf 105557411594280) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 8855401038958056620110) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 972867685371379720) (lf 2056439) (lf 2056439))) (node (node (lf 10551816850932691550222) (lf 107214866972730) (lf 945849385739747370) (lf 10551816850932691550222)) (node (lf 516151) (lf 1117004865827602472) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 6051198665889813790732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 6272631656766815633428) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 927820693310373904) (lf 1098999267974873148) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 136347764326444) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 1004410480989077554) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035389081661512728588) (lf 878301993364799516) (lf 9003056024455457079316) (lf 10035389081661512728588)) (node (lf 33538661834773) (lf 927827290380140572) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 918836586887086138) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122617) (lf 1099000918181838922) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 1044956070835716132) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 95665833492520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193522637144144) (lf 105014366601224) (lf 193522637144144) (lf 193522637144144)) (node (lf 8658034753) (lf 1044928579017981960) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 117661167542358) (lf 882803388868755506) (lf 1318945)) (node (lf 565315) (lf 136347764326440) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 860278799299035172) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522863) (lf 8560027917512914272268) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 801717703244398604) (lf 1106053)) (node (lf 1466531) (lf 117660831105108) (lf 107757508788280) (lf 1466531)) (node (lf 1026932878448541828) (lf 1116992771199516716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8255266859) (lf 120959098191908) (lf 8255266859) (lf 8255266859))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 6936777493816350752788) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 864770298930003984) (lf 1044956072983199812) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 927851486481334324) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056519836713138) (lf 14967078968) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 105564055535656) (lf 7453286336677250744356) (lf 14161240211)) (node (lf 134702322573461) (lf 837755298235498524) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 981896882375311436) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180968664) (lf 891789696731021320) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 86322065875085) (lf 1116991674574110772) (lf 9002893904764476096550) (lf 86322065875085)) (node (lf 35738222026781) (lf 109963645501480) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 127556167467016) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 1044938474622779400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 846753701128798220) (lf 1409359877)) (node (lf 56628540203047) (lf 702640709660016656) (lf 127550328799288) (lf 56628540203047)) (node (lf 8486466157489772093634) (lf 112163608428588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16108044492) (lf 1004411579695415334) (lf 16108044492) (lf 16108044492))) (node (node (lf 112709673787525) (lf 13087244323) (lf 7453331363877431509012) (lf 112709673787525)) (node (lf 16107552912) (lf 927820696397660176) (lf 990907380299087946) (lf 16107552912)) (node (lf 8781650092016033906830) (lf 1080962874132299828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187076642734132) (lf 909834889686761540) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147990677) (lf 107214463729708) (lf 7453331372673524531236) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 7896125283639350624284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 136352864632952) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 972858889278226440) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 878307492936286266) (lf 120957688021034) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 112163608428584) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908965) (lf 1004411577950584844) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 118753162035208) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3424599) (lf 945832893065330700) (lf 1105927)) (node (lf 57728185999399) (lf 918813493921382416) (lf 8560181066288524214332) (lf 57728185999399)) (node (lf 50033081294923) (lf 1080977167783411756) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 1004406082405629994) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 7748542319452104507412) (lf 9731956871)) (node (lf 133603213598867) (lf 918820090991149084) (lf 1044956074325377112) (lf 133603213598867)) (node (lf 102158438020456222141603906) (lf 9150503894947532996662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 1004421477447696454) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 10939760684) (lf 7969903257133114802212) (lf 14429905047)) (node (lf 66524279136297) (lf 5637505064) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 1080977168588996686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 765703198936973320) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 927848738507571264) (lf 1044956071238369322) (lf 1564833)) (node (lf 1564855) (lf 1117005965339246632) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 882810540257738772) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 9002677717688710758412) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972292932182022) (lf 3178857) (lf 7453223277486374420500) (lf 1188972292932182022)) (node (lf 837765199679471754) (lf 79173159059472) (lf 990900782826569796) (lf 837765199679471754)) (node (lf 8634058123378647646346) (lf 927851486078681134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248952553) (lf 1044940128856637490) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 878307490923020316) (lf 747687703466000420) (lf 10805715085)) (node (lf 64324987412501) (lf 1080949679992438812) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 927851487286640704) (lf 64327403610133) (lf 64327403610133)) (node (lf 66527500640313) (lf 134148203872319) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 8560054953404329705510) (lf 14698127515)) (node (lf 138001394393267) (lf 109963242799144) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337443484827680) (lf 105014769303560) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 17249018097) (lf 1098976173398310920) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 13423370364) (lf 945853783786258482) (lf 4362346513)) (node (lf 1614019) (lf 864786790262095916) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 860285396368900132) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 6936723446222775697420) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 846753699786588172) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 136352529055828) (lf 1044942872669356088) (lf 88255274414894044227608610)) (node (lf 12027736550504854511682) (lf 102260219002924) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925323) (lf 1098983323445657636) (lf 1925323) (lf 1925323))) (node (node (lf 15944059559941) (lf 3375485) (lf 846758097833099284) (lf 15944059559941)) (node (lf 16040452267) (lf 927851484065415184) (lf 9002920943954426413126) (lf 16040452267)) (node (lf 44535523139655) (lf 1080973873812209716) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329415253) (lf 134155384815672) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190509587) (lf 113260637044776) (lf 9002812838871671652388) (lf 46731190509587)) (node (lf 134702322458773) (lf 7527136358968959959068) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 1080977173689270350) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 1044912086343319560) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 864791194952532022) (lf 9002956955159259398182) (lf 121506572230797)) (node (lf 33539064438813) (lf 1080966172666970152) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1004384090159480844) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 120959432949768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8560136003903971360780) (lf 2483134469)) (node (lf 100617059360903) (lf 7526974222785304559632) (lf 120960775290936) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 119860189937708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1004418176765280294) (lf 7584211023) (lf 7584211023))) (node (node (lf 7526974222789667537028) (lf 783715955024183312) (lf 8560136008302017871892) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1116971880478834704) (lf 1044950569250865232) (lf 1466419)) (node (lf 5436465169) (lf 9150566944242804670516) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004498612) (lf 122608700489796) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 107215269134380) (lf 8560136017098110894116) (lf 1237015)) (node (lf 135801968418967) (lf 8855364982673246896156) (lf 135801968418967) (lf 135801968418967)) (node (lf 1558312547387064346) (lf 1080976068271833164) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1007727) (lf 747687700647411720) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615890572) (lf 927848738104918074) (lf 7305757423382114566186) (lf 8117414157133615890572)) (node (lf 106115557138589) (lf 131954818023464) (lf 106115557138589) (lf 106115557138589)) (node (lf 2007269) (lf 1044957718492545036) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 120960372588552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 1098955282677628940) (lf 4764917767)) (node (lf 57727112224777) (lf 981863889644093456) (lf 120958896177212) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 131948912214060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323209296) (lf 122610311839786) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 89620666974236) (lf 1044916484390387732) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 85770228793372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 7527136375461634375738) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 1098987168514752575) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757994446996) (lf 878301994572759086) (lf 972867685371740196) (lf 118757994446996)) (node (lf 66524816023593) (lf 136347495268392) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666272924) (lf 1117024657037197396) (lf 121510666272924) (lf 121510666272924)) (node (lf 1827007) (lf 945847186716147720) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 981891934036115520) (lf 97861904039986) (lf 1564827)) (node (lf 11806492703664705601592) (lf 136347495596072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 122605479264276) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 6936714439023520940044) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 747678905762365460) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 900818891184701456) (lf 990902981849858116) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 900819993112264756) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255332435) (lf 1099000916571226162) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812111379) (lf 981874339434151964) (lf 765702100364902436) (lf 1812111379)) (node (lf 31339638464533) (lf 783712102706954268) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 109964048695360) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 122610312216664) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 1080971124630487086) (lf 91264834273318) (lf 14698111115)) (node (lf 102816351084699) (lf 981883680853491752) (lf 102816351084699) (lf 102816351084699)) (node (lf 827459) (lf 107764957872136) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 5369167880) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 1117004870861127756) (lf 9002983983354093436978) (lf 10805813393)) (node (lf 1613893) (lf 837768490630152236) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 860290893927120932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 8560036924712169029644) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 76971183112204) (lf 1204363)) (node (lf 98967120789636) (lf 117660831416406) (lf 972886377069330488) (lf 98967120789636)) (node (lf 127007486189767) (lf 109964048203820) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 860285396503117862) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217805837) (lf 3506557) (lf 81369229623316) (lf 42334217805837)) (node (lf 131403384971407) (lf 1117002668415320080) (lf 1098987168514834502) (lf 131403384971407)) (node (lf 12322920481182758518798) (lf 918833285667848244) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528306045013) (lf 1004418178241675324) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981059645553156114) (lf 119859854393384) (lf 909817289648832548) (lf 10182981059645553156114)) (node (lf 1098977826827436180) (lf 918844285615964188) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 131954818023508) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 801722100888010760) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 927841589735833654) (lf 1044956070969933862) (lf 103914654638221)) (node (lf 35738221977629) (lf 918839882200645672) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 1004393985764278284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 1044943972181000200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 990899679556829196) (lf 4630814725)) (node (lf 1035927981531652258) (lf 702640715028725776) (lf 134155183489080) (lf 1035927981531652258)) (node (lf 128107668906181) (lf 112155823800364) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927727) (lf 1044940128051331110) (lf 7449927727) (lf 7449927727))) (node (node (lf 918820095555379332) (lf 864780748316999696) (lf 882786896194338836) (lf 918820095555379332)) (node (lf 92487031319405306755432466) (lf 1080943083728535568) (lf 1098997064119550032) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 7527136373262611120182) (lf 62127843418129) (lf 62127843418129)) (node (lf 136355885383860) (lf 120959433957444) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1237139) (lf 13086916652) (lf 990899681167441956) (lf 1237139)) (node (lf 1107989974220161174) (lf 95660598984744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439131) (lf 1117004866096398412) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 846766893925957640) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 981886984287633466) (lf 990895283523518506) (lf 221207)) (node (lf 103916332548252) (lf 112155823800360) (lf 103916332548252) (lf 103916332548252)) (node (lf 16443547813) (lf 1004392886789505044) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 1098997064119549960) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 8560262104693537964044) (lf 11208417415)) (node (lf 25841543503883) (lf 810727101253910544) (lf 9002956967253887303740) (lf 25841543503883)) (node (lf 113813212455051) (lf 1117010363385823276) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323209296) (lf 122607492333618) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7600842263877932630150) (lf 107212853051420) (lf 9002956945263654748180) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 837755296490553372) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 918844287629230138) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 1004418179181199434) (lf 2039929) (lf 2039929))) (node (node (lf 14496825492) (lf 109964250431534) (lf 990907377748951076) (lf 14496825492)) (node (lf 33539064487979) (lf 918829986595848232) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832730268) (lf 122604941836296) (lf 14832730268) (lf 14832730268)) (node (lf 1056893) (lf 1098969576328445960) (lf 1056893) (lf 1056893))) (node (node (lf 1826967) (lf 105564056027200) (lf 1098976173398360114) (lf 1826967)) (node (lf 12953559201) (lf 1080983764853276712) (lf 12953559201) (lf 12953559201)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 738667310071709708) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10403029131) (lf 3482023) (lf 9002758786880050085908) (lf 10403029131)) (node (lf 33538124849165) (lf 8855247882485865283600) (lf 120959433048132) (lf 33538124849165)) (node (lf 121509793849541) (lf 9150422829054728552500) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 122608700391480) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 107212853706780) (lf 7748398213060121411620) (lf 5570453523)) (node (lf 64325524299813) (lf 810733700471226396) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713690646) (lf 927847081992372288) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283609) (lf 1099005865245966440) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15944730714125) (lf 107214061666350) (lf 1098969576328593446) (lf 15944730714125)) (node (lf 7010609527555859234970) (lf 837769590141796392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 111063492804616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 127550328602632) (lf 3227907) (lf 3227907))) (node (node (lf 12953329809) (lf 963883583041880142) (lf 891816085010481208) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 1080962874132037676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461640) (lf 891817740586237988) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359035) (lf 6936741460621285212172) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p36996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eae40487aaa763012c11153af9f6e3f0c2728f96a75b3edc2748fc2a757162c2c68722a753160c2c28722a5e7176c97953a78a4615aa9d2c6390f114e8e31c83c901860a3a1edc75f078607cc1d283daa74318e432e43d98ec20f629cfc769098215b29ccc209062e4e629cec3f10aca158c21b539b80f609923f4c8930fd14e660238224a72f07ec9cac0d301e1057e878824d2245056e0ad81cb02bd4e4e08884dc865b0f1c196539180660ff4034938f8efa206a9a6c3c326994e3601983fca7170fc402e80dd086d09061058063053609029c4c08308d54e1e4059385914a1f829c1c1cf03c203c29c0c85d0f5f226c3d7537f83fa4df60a2815c817f4c7c41c40bb8176004405f537b841609029bcc08308d94bce10592f2a6ef0704073537582ca14e29b9c63904560a42255c56501ba12aa9b8c08308dd4dbe2d7936d8c2e18b29b5c1f3269a4da62b693679026218e4328862a6b316d49a9c04304454d3e1e3834b269b07cc1ee534b83f603c40ab8083267b01040818028a46f050c0fe815ca4670f3438f86430eb1484e2b083cd0e421d620dbc68d02220b520dac1b5039206da8ecc2ef09e203e409150a38b4e086a438c5c900b2106a411c1fb01e11f26035878d8f7e1df644a878c843308649a64779820a1afe02081a5026908662d085890b0a16dc91d8f7b26964cf491383eb0b76448c1008257043245e42e380510b72484c9ac87790f9208d4192877d04360b6c18182ed21461afc8ec477d8f7e1df43c68871269d1e16029806c843316e47bd85bb2246095c100934b0b6e48ec2d085890b0a484c9a9878504360b6c18182ff05da428c90291d9020a0b5c16a836b029e46b410c9021034a05740fe83c08f0b4d4c7bd92130b6e4d2c99e922707d648ec2d087c50f0a207c1fe83ff08e611e427884e51046408491b90a3246601040d3850d02ba07ec05f53538bbe161c2c0935310473dec90985bb2246095c9a5933d244e0fac2db923b0b42487c2e293590ef2208a9acc2010f7a2064437821b07fe1a842f448239ef6487c029934b267a489c1f5882326264d5e24b922aa6a7018c2258434a69f080c2e3825100a208cc035935b0bcd1c3e07082ae8e171c3c39f870aa69700cc018935924254cf699e83e726ad4cf69ab92370b6e48ec9a5934f1ef64d4c40d877d0f1a20643bc883f07ee177c9b3852f0a764cf491990a30ce6134c00484852456112c686847b204201040d380b70b760384891825700d54d9e9a785870b061214237534b89e2139485192372466041c9a553538b42161c2c183fd07fe11cc272935308dd4d3e7bd85b72476168400f8083204200b42dc921307ce4d3c1ff934b246d4d3e7bd8083204200b404691ad269e168440f87850f8a16ec891936584ae4b829b1d31910314d2e2c3858509ca4d2a9b0c20105fe09e410e535f83ea05629aec0b5031e066c0f2535b8516038432a82aea6b3170489153578b72484a9aac5890b0609ca9a9d2370a7648ca9a8c6db029e0cfa9a7c27b0b76448a9a6c5af24714d2e919853b09b520b641688931031103601180110819086601c820504f616b410c53498b5200f42788400891b123420753478cd2198c3ac53458d161c8416b534389d203ec09153418b560c0c10e533f83da071c2b587b7114a216a99ec52f0a7648cc1f6867301f6134a99dc1230f4f1f0c37ec8770f4d1bde37b86fd0eb14ce6022840aa66f16d41105335810202d2999c6fb0e061d62998c3f30c460234236532fa12e0c4c854532d86260c1484a532b87de10fc206532981020a4c1394103820604040f253278a1e1b72992c5c7000a17a498ad3150f9112ae32984aaa647159432984ae88130fbc20452ed841e0c3c9765321828605523e6c56509551e1e3c387cca63f229443c531d912620b298dc3ef081d4c663bc8822800b001400085c704654c5e4119315912621ba981c3ef26051f3e44987ce904b20944174843828a07923fec7870ff91e063c08842a627171420c53118916103a987c5e9261b1df4438530b805a00cc81d48258efa2092984c83111122102983c5b504454c161f7840c9067115441987d2a60716f420753018412087a97fc105026920ce3c288328447082411147eb91261f223e8c7eb11121f4297ec209044d4bee2e385e8a5f3041c09a40eb81d61e7e430863390fe1e7a0a4c149029a00a2317c6330b0618ba0a3c14b028e00a297bc141027e00a297ac09d08f94bce0318242a5e3158422d84aa838b07140e0871506d21ca4977c7ff114a225a661c3c307b51e26430878910fa197235fc10505a9039604c80e48d731afc2c286b897032e041a9834506a22e2a5c0cb8119860d1c5d54b8186920d545c052ed820a1a0c16a52eb83ea050c0ae52e982d605bc23752e78e861d041f883f3095d4b8e0e681d503654b861008218a3ab4b8497191d4a5b74b6c97382dd05e24442973d1e105be44c2971d2e322720b7c8f252e1a5c20bd416e82f1222d4b963a2873d02da0e0a971c2e305f2442a8ead1d525c34b8417482ff22114b8689482e523bd475688c91d505da482a96fc4c115294b7625e8a9ca5b7475c89082e524054b6602d805f03c9120e0228482a5af010409a4fc789be436a781d2d71e0600b40188fc69e074b5c78d80371e054b5e017803500763c12241c483081d) (ReplayFast.packedGroup 6 0x4c4a444c5ab26c121fe10090a290cb1db49a74859807a476242bc3112659205e1069328842b080410a43dd87860f72147c3c9051d099e102826684d308141344265840a099222cc3eb08b1105e1f4841688370fa420d432f878e0cba11ac203046908ce101823285230f24148445587d61152198c3c706610d961e283648437080410d42178402085a10ec20104390b0610382c0857f081c15f43d787860f5a1eac3c307a90ff61f383fc87f30f9c1fc440187ce100220cc3e90831133e1f684ce89a30fb42684815902e2052403c817100d1f9e40b87e68fbf205c3ef47a3902e1e8a0e3c865038d1ece43287b29013219442b47a190ca1e823e3c8090f8d1e6e404879a8f2720243c947ef90121fba006c85900191e6642c879890fb21fc43e483b90fe20ea3f2c87f0fc91f6e43f87da9093223c424484f911e213a442c89b1131215644d8854908f226c4234837913620da400c89b10011f5e44d87d690d322944344783914a1e0a429c8a510a5212e452884a9073229441c47ff914a1ffa3f8c8a50fe121de43b88848ff721dc3fd4831911220c23cbc8890f2d20f644a883c8ff322543fc47bb91261eea3bbc8930eed20fe449883e8e7722ac39d486d914e1cea435c8a90e7521a6451873a8aff21ac2bf47bb90d215fa3dbc86d0afd071e3dd81c68f071edc0e3400d8f0600323bfc77f00191dee3bd800c8eef1ddc006544580924c6a1b3c3c506cd0da61e2836888a70fac229445787d6115a269c3ed09a53f1e2768fc6a86b0834a1a531187de4c428c5c1f3231512361f7848c881f0fbc20753c78ac64f1a9f9c3f527e5087e104821ea73f07c49cf534d8eda4d329dfc611277d4e261f99388a7271a349c9537187e64dc29a4c3e726914d161079344a66f082499b537987e64de2438c3e910e14ce61f79338a65716cc99542a187a20a82110c209044112be2b284ae84df08341374273841a09ca138c20d04e1120e1f9848288170fbc20545498ac21522203c3ef080d11c61f9847088d70fcc235446987e611a2254c5650951129e2b284a6895b1594256433d879e0cf21a0c3cf06810d0e1e7834289ab0fd426a4387879a0e1a1c0c3cd07010dfe1e6837e8487082c121423f841608fa122c20b048909d6106827485a3083c16842d5841e0b5226ec3f509b9135e1fa84d6847b082c11e443587e210d228cc5630a31145e2b185168a2b158c28a433b879e0cea19fc3cf067d0b6610782d885a7083c16942d7841e0b5a13bc20d04ed10de1f8843688670fc4219442f87e210ba218c3f1086111b61f9846c88df0fcc23744db87ea136a288c5630a21144e2b1851287c70f2c1f154438c8e4bc22a8c5610aa115362b0854c8a9715842a5454f8ac2153a974c3f325d150be1f8942ea32f149c8cb53fb8b764d4a9f8c3f527e14f5610693d48b3b16749fd53998b7e4e62112c209044906de10781b6a6a30f3c9a8530380924c0aa20c13702860514a208c7a888f4bcc12185d1088d510665a86c9065d09062ed82408f731ee40e3543f8a364ff2a1ec19103c91ea642c87a90241214643288508fe7223c3f9543b874a3002a1cc6ab07fe221e40f8886a86f03e458d518fa0f6463aa1ac295010a09caa19d3b7110d50c62ec85d10e0d4c462dc9310a85f018c2ed8436a85b036406a802887ff0f9c1ff542b802e161c11154298b1e00749bd5427879e1b440a1833ea3171db42b5507d871e4ff226cc3f509b141ee83d907d09e2462a83dc4e909ca41eaa12c3a327f9465e0a29196a84708242e89307001e090aa10c163030d507e2749284a50f13c42749286a83b1d94a0b84c710a62154452889b10b621349d381bb09f9506e2d78600a8331d94291940303da219c0c387b5902e1ed29fec1f327f9505e0b38717282b131c29b541383f60552a08c5630a59503e2e88600a81b1914321859ea8170f3c0a1833aa81305a401454078eca4e9c378940590be2236447888ca80707b42b554018ba217f29ffc29304e14ec62e093b099b7439494884e725952c6e1f3803d02424ecc1ff44d98d1a1362588ccdb16362c441c68af0a32f158c36b84230a2d463e83f919709ce463a92fd0b924be139c92444d982221362818d0311f96139c81453fd8eda15ac9b38cc299b7336c615838f18354fee2c7801d04851236022848c87070f341c153f98392074c0aa53f783a2077c0aa440f8096103a9fad3ed03ea074c0d853f3820e136a9f8c5610ac613529f7c5d90baa1d6215ec20705794fb60fa815499b70e5c1d18cdaa7d70fd408384d8a7d30fd426c53e78b76088a9f2c5c500a617a49f1c06d27c321cc3c8c8590f214f7e0fd815ca7bb050c1a053dba08e413424b9056a4e349c493c849725054c7e10585d1047d1f8698f87e0a7b3030c1484385879a0e129ebc16d03654f56311808d04e94f4e3ad869d0e4d19462d285e88c9b1944326859e87f70f9c1fd53d1840a01d413353cf952a2c7c04c8c2ea79b16941ff53cb88f611dc93b53c98e8e1cf438653c7828a14529e2c3cd0cfe1a0c1c3483387d6184441993bea78707249e0c1d302ad4efe102807b04cd089e1048226903f216440f53bd8392074c0ae42258b82012c11253bb8b7e1ada9a0c0fb00760c0c274934127731e9c09053b790b21ea210fc043043d089e0218226a76b16dc35b53b39042)) (q (ReplayFast.packedGroup 6 0x4da2a2cd4590cb952a63b493dd273d529e0228408a94b1f1c41054a3a70a1e72a50c1db02a952660f59498a93f1c842a8546d83da130404c939f28da21840e0863301cd5276364813d09fd526e38a875f27b952662609368a92f050c19f54698c6e51a205bc041016d51c6661947101cd0b3e38d8171059e0e1aa2dc7af0f7151063da88a08cc3059c38b836881cb0e240728c8903e64da43308a81096e32aca208ca10712039464481f328de20344428813101232ec3af93fd26d612ac155536b889a116c65b87130a661c9c2708cb08cc35104650936b01ca0eec0b6838919124ff428d80b103ee198407881db019a033c64c945b035e525c335844aa92f26444c78405291b049c014545b8a3606a40ab5441a6d603946448661071226444c784bd0962326454093fd195607dc28d85650c8e034c1dd84ad0f9a0f349a0c42126824e5409f80a7015a00a29b5c0e5078117c66508cab0c8e17c42538283883a0a0a2f8c44d08b64dac65b415f839a057a080c0c101a60a3c3208caa81cb32ec330838901ca04041d98c7f0e2a0aa454081f128a904060728cbb0cc22c0c154945b15010396330810119760e24a468a81054a03941d98c0118d631fc12e84bd194207c45bd85f128823d943128270a883038c1299023235e02ac13745f18e2a1d7c2a98cb71962059c1b488050ffe218c40488970ad614dc270872681cb52345408661054a30041ef84b7195632640f8810107122c0c072809916f617c47be82550cd63f022f8cc6b0792191c5bd825304ae092491e917b288217c421e937b01b612b20afc1db02b103963308c01291a2a04581809919760efc1528c6b01860f241ef84b71956191c64c84bd194207c43b981010ebe2dec1c4949701ca057c319811510c215ac28d815aa92f32ec58181f10ebe094c12494410a36149c2b58559196a217c390817908b6484c2a8884f094e1b04262841109f551060ad815d022a51040c687b30fe9525638a8553090a1ca465b8cb1094e227c20e8809282e32d2a2ac75f28a9516e0f8875f071215b442e88610f5e18cca2d9377a6ee0622a49ccc327b22032a48c5d126f5523e2dc8406a91b0aa4330548b8ec2330aa44c16f0a9d521e2ed8434a90b0754078547d8e2614e2a36c1ed28d9198631783890cc251f464481f326d232e426084b5150232aca41c0b103ee4e52a40c45f011d51f665c8cbb0cc20e241d98c0118fe51f4a298c6b054651d4540547f88b612aaa3ac75d28ea4e7aa29c715115218e412e8879270a1ffca29828ea8fb1d742608a81054631ac31c81c584ba1c5439481c5112e4e141474661997232ec3ae8389160619840f694750ad9198664c8b03197218bc65d875d07120efc1e083cd03da130425a8a81195607fc2b280d30cc2146c2b5885f10ba213c44287290e6a1c443898cb708b605e425481e50aa2104420e8137098a140465a46619322263c330547b88b651e60bc87210a9d19869cb80af01524bdc9ef465b8cc21ccc32d547590ba2184442887d28e951de3b58cc2a8eb1ca439b865ca8e703040688c6b0c72097414754718f42204aa37c76d198551b69cf9381a7020622a35c1ed0ed212d465580d3272a0244243818909521ebc20e885d196a14742b553698eda4da46615469818a1272a33c0d3288551960b18188a8c7020c05e546183124e042b6545f855232e2441c815110551763bb8818a8b702646005459a89615baa2bc7130e5151569ee856ca8a707041b454518b760882a27c1650e265052a26c56d2897218c44054498c820a42a23c7130a6d50e623c913ca83b213c27e540783b605723efc88510b9040664c81011912501c1c48b7b287e1f7c65d876103e60e24661881310c6462ca1f941d06964bac63d541da24a1ae465881a9225213bc835540782020f023efc22502b6112c223c0470b6a4bf2141c4471969040664c8cbb16f60e2408082250fbe07e41d98c0104424c0463f85810b0616142df800f0022004c02383c50e2a09d40ad81550a4e146c0ed8143196a4fa4658875f18f6090c364918f050608ac5408c6b03e20a842b58635274321a442d47df99322c0c11293370ebe07b4225851b274215aa080c10119761d7c1d98c7f0e2a30041c48283150207c43ef851b27ff15ac9eec85d27b3221439453cd810a02343e647df9962056c9bf81a9196a14748b040eb83e212f404e80eb0ad90a0e15482830eba32e2141c715054631ac12e82830e521f7c45053a78b5e17f2080ccbb1606040428d875f28064e8642e88610fae21f41c493a11502300404c8288a7430a8c1548c6b1972300445484b5051232ac0489396888f147465841c7838e21aa0afc1ed0712300404c818d0f621ebc319885d01ca4e7c0618cb9054a31aa080cc9903fa2dec0ad923726fe057465a8101028232c409a8049088e14740af8f468f47039c32e87a311054e6e32384aca72316a4a1c538d8b5e50029bac41d0a2d4dae3899374a6c30314074535d8ebe15aa9a7c1110d1a0b5a9a5c00f003604d29a0c3f326954cb6020935c888f082c22353298d8a5072989c523280d47661e793dca1470f9c9c848ab8eca4e9a454c75d2741229e1e1936a81cb07a407248a580664f32419c07b1065228e10593fe91370f249ec43d987860f6244cc201268122561f3938c912718449cd488f87d2) (q (ReplayFast.packedGroup 6 0x1bcaa89c10f02160792a88d49702860c1c0ac550f82da0ed40d654938ec21c4ca49550d879a05b40f247a181b6191c3d0550b82da0e126a6cd45096e2ada55ec2eb21012ab65568abd096e3532556c4c1096a2ab2a84c65301ba12b2536ca6d18c5541e0b5948181ae5202a82c38d04ba1982a81c30b2991540616d8ea123a953761b494dd198553fe0f9946f84ba0e3438b816728de0da4a6ec8011019534604094a894db130453641ff83fe0ff2a54c61904e552560f9946e8d0f1a1c16b4d19953e12dc68c548d896212f454b5475868a2a1aa39c6830d75181643494dc8c07180c2c08604a8d7026c0f484bd29ed517e06281e9096e53daa1dc79f01cd50260288234a7af076c1a153458e8e1b5436d93eb0a994d063a39345067d127624e883b90762182750c10505a132ee0a785169973051428b4cb78ad632ae3ef872699430fd41f9854a993305b40d84c8988c205dc2a74c7f8a9e07543e64c01a8820622540c4c128e9264602080b4931f05149ba48a9a61a15fa280c0a305071e6c41041ff8bd20406986881a81cb140464c80e511522a02072cc9903fe32ec07281f9196d039608081ff0506140425b8cab0aca12f46508c9901ca26444c78cb918fe0f340b693d7036202cc0558c01074a322415292f703ca036c014810507060dfc38f8272997332641cc8c00993332e4a048cab01a6140432384ad0f9a15940ff828301ca0aa464481f328de204c43181f71322263c750918b1932146c9a0540983fe07dc080828301ca12c465080b126d74b8c0784cb999762a040ff8cb9039a07e49b58c88997304040ff8283150212dc65584bd194203944c8898f197202cc0559409191250ec9b5c1010a0207c4a37880d110a204c40488630ebe12dc6558647097a32843e6936b2315502608081ff0506140454084bd194232e405580b3096e32ac3238c9901ca26444c783cb25ee5024a1dc1d501b652340d854098aca12b40f28421281132e6080828301ca2c0e81a80e31f19140665c8501150250ec65581ff03ee040425d8b03194150ee25a8100850750ec540946b050622a6a2f8cba850751aca1d8a81055232244548ca128e632ac0698647095a4ff41418c98a8e712c4080546b915218baa1dc8a9194212f40804b7b808a4c42454ccbb16f622a4a1d8cb928bf0aa465b543b83fe02c40fb945f020122a65bd8cbb115232dea1d8c88996b0f34a684cb19f8a3d3412a8f8098d707e4a544b7b83fe32ec3af8553196e1c4c5bd8c8903e6524a5bdc1ff19762dec65c810101ca0aa454084b71956191c64c875f1322263c3128627090a52543e684a718fe0754a1a841f070a1c6c2cf4b7b83f2040426084b5150232ac581c0b127291ec63ef856a8cb3032c12d94cc8be3175c21a41ff960607fc6448cbb074e17c49fe851b1962147465a81fb26f917c665d8a81160607fc64481eb2916204c40488630202130425b84bd231632e42f88c9883ff22a45819473012203941548cb903fe0f2c0808991131e07b425d8769096a328464c8cab015e02a42b280d318020a8c97b8b7b043e31ac0f2816128d619641cb8c7f02e200a424484210951196631c81891f1a44d43d8825710fa1962a35c161020212ec6508c01096a32ac06980a9015e32644c8898f090e12a4658842128d600a41cb817118fd51ce08088a9055232e40ff945f896a4e5465553698f5e0622454c8a9150131ee24880ba915307f42808cb901ca52a243cd2f3089114062608101997604046448c0103e64da2080c5010552517c08080b10c5d040665d850128be07dc08080f08fc3050c0ac41018a020aa465c82a318d63004454887b110a21e49c2875d07922deca2f81f701ca26444c780c103aa0334067947302021f840d68c7f04b631ec1c2837f059a1c440148729008e09f413c8fdea9fb05e41c154fb8b06164c35d54f98b7e08829aad301044200449aa545f99762c0c0f68b03297a1404430886710fa2054a458c89054631ac454945ea9eb07d40d854db909e217a3d0c421095914066008cbb0a02322454081ef26d1140665d87a103f203942808cb929531dcc1f145018ebe2a040f887a103f215b4430887d10ba20dc42f884f07963004a6d865d18d61ce439b86350c6e52a465583990aca12ac06e84ad18fe11342088c9902da4bd420e81e5194232d409b845b0a0232dc2638cb08f4332ec6008a81160602640f487a1191253d465c82a518d6030ca7bc0e70c662184a5e54f598022a04a79c3af28d953c63cf94c0a9df215442e54ed901214e2299c4c70a6553ae661818929d31ecc40954e7818a039a9bbc65505651e8654081e92916204c3d987a1074e4ddaa72d4a507fd538e31b80c50f4552e60a28518a6e7058ca5c47e18c724dcc3f0865c82d305a40b58028a9730e6ca5c54e18a6e138439254df8d024faaa6ec8790cb9536e3b493a5273d53663b083a52961535e41c849ca9ab1b4c3ac54d3889e190424e54d18e360e0ca67c6870eb15336320828ea99707e49eb54c9808e4bf29b4c3a526d1531e2f494c5a61a1efaa61c81310c615baa45c3a72915526e1cd949aa983030c07354bf808e0552a5ec75f0ad952661d39498a977058ca5cc71506d152de30c8270a96b16f498248438ac6210aa59c761292552c60f7809d28e152be096948ca95b09741b454ab83e6) (ReplayFast.packedGroup 6 0x31a473795c71cb2184477184811ae23b0c10e94a52b65571e6f38c68ab8b37fc70d8c6904f6379c72c55bb9c3631a47158ed300a637fc10895a108e615c4ad184811dd63b8c24b8077104a1062737ce1b1b6a37fc6c78031042231a41e783d12b76087416d8d71047e56442dc858d1cde0bb435e8efeab77386c6348e2b1da6568423987bd0f8a4c7440f95b31d8612047758ee3092e01dc22a55b39bfe00c4ad0847307f937fead98dff2b76359c0168d98ab6756ec6ff95a12b66123c6fd55c3a63221bc2f355c1a7063672adfc5c50bcd56f698e8454aadf1e64ac44dffaade386cad0847318d238ac1e683cf07a208f411f804f0032162c13b95bb1c2637fc6f58dfb091e366403a84811c0e380c24b8611111e20964128454ab73003c982556f9c3631a4adc956f1c2556e6adc95bbaade31a2adcc3d118d20f3c11e804f0b4a568423983fd1ace37cc410879304b201b2adbc68127d156d607d8120aaff55fc10d55b3807e00cc6b34ef581f60f341e7956505b21a0c77a55b1a71e0ffaac3c07500ee3944ac38eaeab5f00cc1ff938f00d556b612c80332b572084ad4c79300d955be1e783d12ade0f3c1e8823d2b4f003c1114de7879a0f3c1e882711bce09baad2c7910f09568ead185a70b4a37eaad1cec30b5a384aad0cc69079e0f4411f959f8b02162c318559d8646555c18d559b8caa18baaccce5104f23a62acac5810b1a1ad2ac7c5810b1618b2aabc3cd079e554608282d899a70d2c66953798c2e4de2734c5b70d69398627894369cbb364c3758d729c8b1bac0724def8076094ca9a4d7185b6555c6b895951c8a3b1a6b8c2db2aae35c46f78e5d1be539162db8e449cbb0b6c1e683cb05ba0eec6fb4d7185b639746b882e505be554473c4e45879e0f44ac786bc9ae3555c7158e751cd239bc72282571ae13916722803f2b324b82722c3cd07965564722827907763982accc7bf261a387cacbc6df0d71397616d955705da0be472e55959bf60bb47325593a9ca086aac8c3cd079e0f4411e801b05b2563e2c6823eab1b207c1ff5557879a0f3c1e882d305a2163400d82449db30f341e78ec72aae3992734c3cd079e39a4aab8ed8ab17020413b558980ea028a9bbc06b26ee179a3c6c0530f19561e1e683d12b07188c0468276aadf160411f54c780620bb443f48a9915217a2a31d4c50bcd386e70d8c68a63f003c2054e3b8c221152414c00f26351e063c088289c6b169ca63887e8f1b1e340364e318f1a4b82006c00d0f8938ae1e783d11c47176c03182449c370f3c1e8931e9bcf162c00c82449b83185c9b84d9d87a20f2c1554c699c76388c6f38c6905b6386cac38e2b0b5a00fc10e87c5103e0ff4ac38e2b2b0638d4ab78dc108f611d46ce8e310082069ca315587aade56146e05583aade3704ac18e2b2b0b0124988558388e6386c7118de718d20b6cac0c5ad007e0874abfc7c5103e0ff2abec7c50f320292abdc53b26e1556e03d861108ad389e1c783a719d5386e7118de7079a0f2caad95591c4e386c13d8d9d03560ef2abcc43f0c0555de0d583cd07960ef2abac6e909de1aaaab9c39b182155c6247931aaadf0454aaa556d8d021ad2ab5c03b024155a621f95678b66101aab2c3cd079e558e088868d05b155861e883cb0cd60ab2995c0492655556e7118de704f2556a711d3fb1c45557e2df8222aabb0f341e8954c9c7f09c413785830022088a711cc691c460c44aaa4e239b3a31a41e681cf03ae0f2c713955d1c460c5c6e081ad03062b7c570839115e5388e6ce8e272aba388c0e781d7079e0f2c71f8dc1035a060c56e8ae11c830d2c5604e3f9c82388c63487450ea6011c9838e3f0e0e1bac1e683cb025e2c42aaec27d2ab7386caacc3cd07a252daa19c12128661aaa1dcc1a50771555e34182d28f831e5c3e05551879a0f2c1dd554d810209baaa4c5b90916101a20dc5c500a6106a3d3c1210f4e086a70fc5c50ca135ae28193ea98e7140c21e85cf086931a66398e1f2a9231a2639d5511bce5534634c3cf07a235ac63483cd18e62fd412e94b71c351ea615e87a90fd9552e28d8156a6ef03849bb4c8796ea0d2c6434d6b9c4655446f3954b04a635aaaa5c1dd039e552c0ae55538d024fcaaa5d54b2aa614ac5b7555183ba073caa8939902a95546aa595512aab07740e78154aaa7552c1e580e51c460d341a78b6caaa3390402392fd0b6a38fcaa780e50dd6388aaa7c7450ea61c1aaa5d5491c3e552c6f3954d85be388aaa5d5491c3e552c72082e31c45552eaa48e1f273237041708e22aa930f341e782d305a23a842c286830026370497e8e410606379a1ecc3a107b1551e1e2871510d155163b5947183de51c268bcd17098212d454b4d17953a12dc68b5543a94a4b82a67c68b299d550638a8728aa7f427c9188303224154f601d8214aa771ddca9cc7a5024154de389875f03da52f41d68caa893b07c4062849d0add54d603695338f1a086aa98d38f07f554be0bc87210a9932de3af8cb6aa5b03340678028aa57058c38a8366aa53113c25892aaa9cf07c425b94e6aa4f1b2409e832ea9770ebc12e94baaa4b1a4419055238b5a0ffaa90c7df0e59195e39c8656858b051c01482c5067d4cf6040820d2679547e25a8b24aa3b07b40b29381a70215aaa8dc1ed28a954660a78518aa2f1c4ca2a55158d8a)))) (q (q (ReplayFast.packedGroup 6 0x3bae3358ee38c3218b2769c6730f4a20fc2698ebb8a5e155275ac17d0abd3abe14994a8882f16e4203804b00563d3420b8fc51d5e138c7df84391f423ed47698ebb0f7a4c7431886070c32185c7b48fab00ea11dc75a4ed384f618c430c8f689d5f012c7a685b91d5d3aee2d3821d05ee3e02757c6311f6a186430b8f691f5609ec23b8c3e9d2b185c236441781f616e42038011001e131421f843b1f7e3ed47d084e309f23abc23b8fab0c2e11b423784952a1214bc20b85c30b923a52757ce0b1a653aae311846e9d2b4dec7af4e8785264dea737c55502de157a72ec5550abe39660b785509c2f00240364e0f8b8a014c20c4c6f8b8a31ba3c0c5c7281113462e285e8882f105c3c084d09c1705142894e078db65462701c44b085d37fe01f821c9bd700dc0188f0c9bbf0c3ca394ddb8ae6091c73e4dd99cca15cc6e4c3271cf936f60f594ea9b7316dc2448d998c2e18c26c7c5b70d79361e1c88bf89123205444847ef890e55ea3dbc2bf0fde1eda5f6cbed04562d126b3c3a7183935763f482bc908b160c3d4c5930d691d1607c803d0f5115760d3855c8aef0f341e795651aba15dc3a28dfb1b32382c6c782db108a385c1878683061236f416c8df31cba139c009801f1b0e02d42b980e11ace014412695ae9b0f16dc6de803d039e075c0be81b10246124437e881d080218c4703861708ea380a66cc39b19b121166ae87451bf636646c78d872aae36f401e83cd079e0b6407995651c16139416d884508e636d69a48d9d90421eac09048459aba55943a28e0b0ce636646c782db1bf613946c395571b7a0f341e782d9002603cc00f803d1b3a35bc29784d3108a1eac091817d0179367670584e51c06367440e934908ea381a6cec03d0dfa04826c7c3cd079e0b4c6c3cde70922383a3a2cd830e8a4fec6dc4d83879a0f3c341830d05a51d1658893fb0e8a368a588c3cd079e0c2c7504745879a0f2c3a2830507751d160e781d71b4e06b434883cd0e8a1d4c1e595611b6a1c1c3758b108aef35742bb85a30b523b0c6fd93591b5515de6ae9565079a0f3c6c185a51b0e1a0c16c82d3061a0c3c0798e0b0aee36f26c3ce171b724d6477f457789ce00f42ba85770ae6080c1e683cf0d060b4c16d830d1b3255746f581210f4a20fc269852f1ade380c03d877700a2359a6c1c2b71bf63b641868ec69abb559415b8573042235742d095a30b5a16ac6d58eb91db23b1c16d8309061e1a0caae8e7d1d32373c72882470076397413c953d0f8a4edc09084e31cde3aea6aecd5d1b3935ce009801f0171358e00c80b89abb360c6b98d5d2aca15cc6c782471b0e377c6ec8e592aca37642b982470d06358c2d884df1cde376a6c3c5731b1e091c0708d83007e559417b821b0f8a4edc3c88dff1b923a1c2738d869d0f39742b9803f048e0bdc3d34e5d81e63bd26e4d56509e256d46c34d8f9b0635cc6ae8d8f1b9200fcab283cd079e3a1c2738e5d1d2a1a0c16982db2b2539be38086b49cbb0c0c70d821a9cb3378c2728d6381c215cc6b180512b5d363e2b9824907a20f2c156866b1b1d360e6b98dcf1b06367270dc4e901f64ee26c1c0e1056e360c01d85731cfa091c10d87c50f2235dc6ffc05100cd360e16d83031db135ce6ae8573079a0f3caab8ea10b260b6c1838d731d8636ac73e8e991b06091c7288279042e1f143c88d77006237fc1e883cb0cd60ac26ffc57300a20384033422f845e098c3dd4de78b0a164c3184d83879a0f44ac54d73879e0f3475082db25da55942b98de71b06014401f8d732a69379e01f95931ae715cc12382491ae5360e6c384e51b253576ab28573079a0f3c1258d5d007e555497695571d4219c416d887f0f8a1f0c3c888771b063706028806c9b07361c6c98e5d09ca1aaa6bfc4e51af71bac3554d5d856e0f341e78d5d05b63a8476c83031b9d3576ab28eb907da36ac2b985c704960adc10183cd079e0f446ae82d11d420b4c76c80f3003e373c3388593007613a413b887f1ca21ef441f87bb09a618442978eaf1adf12246e04d5d9b5615cc1258d5d10fe085c01d8dcf2aba0c1cacc4d5d9aee1efc98687c50f2215cc2e3824b07a20f2c028803126ed33862e280530bce01ac25c841898df014c6374573ab4215cc24795c098d301ac9f085e68ae735ec67085731aba31a46f38dff04f635ba2b9cdff1af633846348de71ae215cc2d38e6f2b6535c66d5827b1ca133866708dff0ae6169c6348e2b1ae2095c97087c50f22207cad987851d5535c66708d7119c237fc2b985a72b4211cc3e2881f07fa35da6b8cdff0ae6169c1088e1b18d235c410e4d7b99c239646348de71bfe15cc2d395a108e638ac1fe8819263a39bc6bd8d6f091235fc6c1807b0c223ad624b84549cdf20843e38c6919c237fc2b985a70422386c12b8d7110fd39666348de71bfe15cc2d382111c3656842398e2b1d5639446bb84891ae2095c7578eb510fe01ec30884972b7a1ef2670cdff007e00dc0188d5d1aee123cad04c6f892e10622b9ce1b18d238ac7698dff042256843a683cd0eaa07840eb83d10796363c01885731cb2123c24884891ae23b0c2a784af1dc63bac22295b3092e31bc68a8cef19c220840f987c728de087272ccdff0422386cad0848f2b4515ce70d8d8f1b6a39642b995ba9cb3386c6da95c51bfe363c01882112b42) (ReplayFast.packedGroup 6 0x310c2638c409a934e64708827b1cae16dc7694ab38c3218aa558c681023a39c47708ef71de213e47748ef7012204740f1856303a2159428e852315623b44a178e3d01e2363412880e314a92ac63a185630ea2159424b870d1a9113e6774807707d6158c2b28ab109f23b42558cee90122078c2b181d10ac21594a178e3d01e23634101805104a22ac401680e300d62acc3c584cd0eed39c6770809103c6074407885bd00924c1421c86810aca3bc47748aab9b1a2aac7684e15862a14ac35c421d8b4e00dc10e4dff8b864e747684de18d06041418782d69b774e647024db78b5a37fa6a3c5610ab712442ad4d419a8e01aa555c0e3092e2aac55344f989f2125c6a04d9180b2172420c4abb808a16e4ab84aab8ac615842b28aa9098e2aaa02ac0550eed047608e8db70ac22aec77d4ca78ac22aee24885548dfb123c981411d823a3bec2b086fd1d8a122c2aa46fd8dfa378455d82db1b1e1a0c73882e11d252aee37e8de12af600d42b085591b7605f4a7581248dfb024455d81e303a21584ac281070ab23bcc09781a91dda1ae46c78ea50b1a1a0c6538e710a563a4c6c880f105ba038c53b411d9e023bec08e8e150dfa3a4a70ac1071de6561476284e52ac23b949c98e150b5600dca42956588f21002a42c0370b56158441087c7043a09fca8c8ea4a72715842dd94850ab11bf617c82f52ac90476780957b1bc200d49c98ef3023a1bf440e93491d8a55f624593b8823b03ecabe80350ac204740be8558a72755f42b1856107ea4e4c26b8e71002603cc177931102423b1437e881d269155f62b1856109e213a47628ef32622004c26b557baac23b9423b8eec9df3163416a446b8ac615842b2846b08d2007c2c984dc994f158c2b28ef91c06329aabac5610aca02343118470aacb3a94a398e14aac34f642428efaa9d71bf440e83faa99b006405a40c98ac2159423584690022160c98d40c7818e03243bb4ed58b7e089a6a8c5630ac254f26a5c6830d79329e27c8ed4989b032ca664abb9df635449dc848b1d8a36ec6f084730ac615842b28eed1576189c24884850ab236dc77294eb189a352c0d4812f1d4a0eac65354eb80ee00e40be84b701421e6c41083fd0b5a38549fb9485825e5322a37c5b9288935466a88efaa86f02c40784d519aa23b9470fc48527b135462b185651a8215846a8844f1a66078c0e88eed156212440784ab18ac615946a084b7156136ee27884e71e021a047794db180d202846a3c7970f1d197e3b484c1273e512c32f4abb83c6158c0e885651dda36c46dd8d47096e03c455d4dbb83c6158c0e88565096a13040788aa89b63124477d4daf9c6201c26d4c6550c5536866db85a528de36a4a428da11b5e365c01e956507fe206c9868e1f0dbe559435c8dbb06022dd26d7cda11b6e36bc2db8db1007e53246cd4db1a90a53ac3c988752b2e387a6d7c1071b6236dca4285a51b7650dc2728daf07fd041e2b18561020d50de6d0803f290e366a6d0cda10066357a6d0c2db1b6e52142d28da52ac20ffc410881b0f8e4c3410d8e1f1b361bac6dd8317061a365ca1b8da0aac336dc2d295651b2e158c2b095611b360c5c0948dbb09ae13946d8556589e2139c6dd8db10d031a049f8556185b6086c3e2879129d5041e08384d6aa7b0fd49c9546fa8de5216a428da4aa3306a42ac548584b2357aa37d46f290a16941fe882110361f1c9868e1f2a323692a8fc3030435546636f86eb1b761ae416d83130436366a6d7c8210f2653aa6cfcd9f1b5d53ae2b185651abe1e140368daf00a2367ea178d9ea90f16eca645485807e00f46cd8d9728e716ec18894c8a8df11cc9dc8db2a7b315842b2861708d14ee62b085549c3f16942b185651c3e36bca1792fb1b3d3cce317862b0c2e124a396c75f0e593cbe3908179070919e633c8715057d3ca603194869e3f1a6c4558f0da80a1bca75ad51f164135863b7870c98ab04042f3489983925212444c5a32ae921061ae8274907f186478644cf8b9e10ca20bc4cf082e18fe2458fc2899f133c20b804b005600442458f49060613a433980fb024222643d2827f04f61fa47c68f650c3209d41ae836b057e3db2267c4170916012479844178092105c79a80490b72101c267863f1da63c72361c24b0bcd18fe02484e11e5e10e4793843f1e661714339804b1e3616ac100802b07da09ec31f87bb0f7a4b8412a8f208c7f16e43038630899f19cc02580491e3616e40158013001e3bfc78e88411d6a01d413d86070b16164c30a86171e52133c31f8c5a899f3ca433985ab04021314297855102f2133c3de821d05b62222267c3ed263a20fc3dd8459099e125420984f7086e3c9a31fc3890ce616ac1008d6107da31542988f1f043a1ef43e187cf0f7621dc13286ab0c7e1d6c36193d910d93c7e17c8f2091130b5c1768f1e9083012c0248f1b1e3a09ec2d5802b1e460bfc44487bd0f861f3c43b86ad0c62181c30b93d11e520e6c420537785fe09fc10e4f0d86d609d277fc6191d6b16e4318484180ee012c0248f1b0056210423b8f2a908316ac17f827f2afa087220bc41700963ad42dc8eff1b323d0c7698f390c2215540258f4300ee13a433980fb0a5e134c420883108ae11dc7a24eff80963d2475aceb50b723b4c7b28ef584f62262769c6190c613ad618184e901f600ac7698eb52685)) (q (ReplayFast.packedGroup 6 0x3a4e735942f1c41310e7528c429c6f158c2b28e37285e3b32621cc431ce3177c6b24c438b8e171472d8d7d04b23a4c6a885710b86177c2668ea500e633846cf8dd70062086c3e287c30f2221dc55d8e711d3e310c2728ecc9d4b04549fb4e9f8ae215ec6bd4e9b80964c42749d3f703be1d4419f85c70b8a396c2b885c30bbe04546708dd704aa35f4018821b0f8a1e447388e2f00da013c1214e71a73a013c0364d7d8ac615946be942f1ad9398e17c8e5b8ac61594740942f1c49394e12b94c69b3f158c2b28d9e9c9f1fac3c54e4b807e564a6ebc5630aca375a6b2cce100e635946cd8ca71c21391e04082729c3f186440b4d659b2e359416d8dcd194e3a3c16f82f11cda1de47514dcd9b2e01cc6e64da19b420b7c1788e629b4339ec1728e5e9acb04742d380730ac2359470f803f1b42086c6b787c5103e0ff423993b91dc211d47744e3980a254d270fcd9700e6387c6e6cdcd1b65387e37e8e1f09223b0270fc6fd27723b02702c4450a5935966b2811c9b2f01cc6cb8ca71bb937b62dc8dd29bd315842b2808308e1374e02293048ab7069c2ad4dcd9b4256146d64ce180e637fc9fd8d96882b011c11140738ac2159420a957500e64f6430b848108e200446e68dd319c24f9c6f64ce199c215842b2861708e200449f38d689ba312dc6284ce1a7b212042398e1f023a33843cd88210d863b02670ce1f19c236ee0718ee899c34f642b2848108e6387c08e85632b1209f46dd8dd11c1237f41fe88191042206c6fa93190f264c3412c8ce100d63804028942f1bd13746a398ea29b9b4f9c6df46518f6a1cea080c1010ca136463508d58843b00b49f24073806e04742d384152aea4f64239848100e609ec72983fd10421f1c2d38e4b1ce2095410d82f905be396c6e28e4680e710549ec848108e600dc08e85a700e620841fe8d911d6d01ce2b084150aca185c238801f00e600449ec8473006e04742d3879b0f8e0294970821d02fa095416d81351b9536462b084150aca185c238807327b2120401b811d0b4e36443cc87c525c2095473f4d91988611cc01b85a70146130473f825528c64b826bfc4971b2135262e3805104a208ca551c5a726c91b0e2d283fc8d4b04bc2ac441595461054ac28d490d4a00dc6e946a59bfe1584a8c8e390d86381423c81071c1a0474ac28dbb1bf209f46f68d7f1b9a386440e84e50ce621dc6e886ab07561a926e8c6eb1be935fe30c95851b761d2c0ec85b71ba218ac1c1865511460ff46f4881b0b8e4c342f3824f1be91b0e71c811d2b0a36ec3a581d90ac209ec13f8d7f0b6e37449dc855908e606a41fe8e4f0706206c30c88a3261a18ac71486550b8e1b0a6bfc27f1c720474ac28dbb020e15846e68d7f2a323aa26bfc81d10ee0474ac28dbb020e3a0c74f8d7f1cf53a0e2b095189ce30b6c6b2887e9ccf0cfc11e4e39ab0a15846ff8dfd04fe546474d4dbb8b4e38e26a4c4151546561408e8d491ba636ec71cc5a50b4637f49cc8ec89ba700ac01c93e71bf936ee20a8aa31a9238e4410811d1bfe1e6c6dd9585020e374a721c61904e936ee2b093b90ab211cc0be80a500ee36ea71ccd492b0a4ee423983fd1bfa37fe02393e69a933524ac2811d0ac2169c01b85550ab211cc0be81a91bfe20841fe8eb11cce3a6c03b82e5014a1f0410e4dff806e169c3cd87c7014a4b8403b82551d0537366ff8dcd1dbe13947734dffaaca100423d8edc9baf171c2e28dd59bd250bc7004d499ba23544ac2811d1a922ac46e9c5651bfa38647068e050b4a00e4272807708f2559462588210f36028c25b8e089ba31a0c1878d8e9aff19cc17c8d7e9b9b11e41fe4d499a9204726e2c6831b1d370e0f9876d07ba4d9c8c54d499aa256146a48d6584aa095c6ba4d49806e169c2b1856125c22d4c5a887c5103e352476f8eb1098e0ffa6a4c5a7006e4b843e2881f0f3215845a98565169a01dc22780a3096e0ff475b4aa3882a04742b28dd51a9201dc6e98aa31ba2169401c847907fa206498c87e9263a375c24b84191b221154004804f1b8615f430386111b8a0a4c45194a9047a0d74008832527ce0b046df8dc706d637346e5827f04aa2d32551cdd708ee125c2458dd71aca02440f181d10aca038c0788aa29ba710540ef81d11ba637fc6e885b9091638e421c81569c73158c2b2931f086137fe20a8dd51ba601dc08e8479007216941fe881b261a20843cd85650ac650bc6e18d490ac237fc2f3855902fa02842608dd69bff09446b24415882a37726a4c5630aca171c2e28dc3285e374a69ac7430ea21c1ca084c438ac615942e385c5188338b4a178eac9557104422244f98ac6159471c942f1d9d13362b185651c8650bc76d44cb820a0b5a20ac4cb082a00b46c644159dfa041c7788673023a168c770807709f23104a378ec109ca11e42b185610aca34cc69a8d31080213342288415103113e677e811d020e3bc4770809103c607442b28c431d8201242dc93051dd213e477b843901e22aaa27cc4e109f1310e04883f70925310610082071c2239b4558c5bb2a0527c671e942f1da1132e0488ddd15623b8476084930995105698e83eb082a1152265c479007204742d286811de201dc1f585630ac215946208d331a6a34c44f88401099613342288819082b1ddc3dd804f082a37fa620c4790d023bc46a485630ac2) (q (ReplayFast.packedGroup 6 0x13cab1ec6a10d3a2f62b1dc85f10ba223444286f30e6a4f4ab1cc4c50aa158de0428272ac6b4fa42a84d3f9a5e348c3508c9a994734fc3508ca2ac671c4c0b28727288351040c356318d460392b17c213225158b634e869b16e91ec63d89540ac570e84aed5629986212c46175627898e4ae2b12c36b04e1588e3b2856eac43026c571561f85864d425dec4bd177958763d8872cac3704f427e5521ab2e0eb4a905619898212d453356178eca2f8ab0ad0550dd6415ab09c3a72bb558460e983428ef71df43bd546583da0e5ca32560f8a9e15240b993e8ac1b4fcc9e3560b8ed215bab04c7690acd0cbe3f9832eaa6705341224067aa66019ab03c5c51c69100601f8400a7c3014c9f095be9b5f00c46d74ead8b12161c756560580622a8c02987c8829f053c1a05603807e086a8e3c4e5238d550e01f954286db04341b65543aa8655f23e0c0372b121f049704c0182ca3004a2b55ebabd6153ab00c36b063d063608c818b831606e40c646518ca239aa654c5510ab129fe65484b714fd57fe1b583bc94eb2a0c1a48a74abfb2ea41a68b88abf71fc4a93474589e20c9c33a8744abf3296425a8a50abef017c12155f582f20e1aaf9c06326f557c69c78070abdf0144ae953158b8e352498a85e69e1b1a74786856e9b231a746c855ed8d8e3452af5c17902de0efaaf4c0610a1210d21b6c36d05ad579e3c5806aa99b003ca6655e5a2ba0b8c88854c383e6530aaf1c07f032a02f2af0c37104e9577e08282d4abbb06ac05d55dba3164d9cac954c38eda530cac953e1a7c201aaaeccbfd18b61a7462c55d7803e02d2aeac6c70de9574e01995d2989f12dc62755d380d64e3c44a5405a80a15baae8c81f2a69307634e835324150e2eae883a107163072ae8cc11072a30b2ae7c081017130866248c1507223082ae6c6a30d42319aae5c10905a9572601980511a92393c03555c783ee06b2ae2c1f70ab100162e385e710de21cc3f5881f000a0ff2ae0c67501f20afaadec7eb1a9156ee62a83fcab6b2eb41d78acaab672d6456083a7168d56be00c82729dbb1d8476e41ff8b4a07fa6bdc5a31af534563ad8d14893b12dc24e4def85ee37baa29c39928a54ca62909328ab4713aca76539d8b964e72758c5a71d61375601d8dd4ab4316dc315559983fa0552a69c0cb29a555f62d6957c954700c4551478184a21e026f5c03f1bd554ae1cd952aa91707aca45559783da52f2452c3e71149224e1028892ab271db41eb558b822a33829cdc0d3273555f601f83fcaaf755ecabe89c5071e23f2abec391074e23a2abdc9ad13be0e6c4765571841e0834ab2c3bb2ac30f040b68386aa6b169444a4bbd896e2ef2a76c5a907fd53ae29d846ea98f011c0d48311026952160818134a6d707dc9b54cbb8db632ea78fc5cb0b9a1d62743c5d11d0d34562918f1e865b1b1c196483b8ada20ec24f4a9b953612dc68a541185ee0bec7a653f180c210c29dcc1d3039606ba9cec6130b5e167a9c9c05d03c94d960fb80cf03c94cee2b9824b048e3a42780d3ef25b2090a77dd4cf05ad3bce2b280d303c9398e2908e629ddb192c2cf48a78eda229a773c0c5097218dc24f4ee58d061ad276fc08104e93b7638994572926227c0dc94ec9d9707e41f14eada5ee055274fc1651cd53a760f681869ce307c425b94bc9cd707b40c44e638eca5452207c5c1081d395633a82bc9ca70ff444a803f1ad138de25a8c3097a714845e94e3380764cec10d4e2f979612d45ea4e2d81c6294a714c5bf0626088270ec5b71565375e75280729bab0bdc10d46b78a561ada6cfc5b7276a164c3154d659d4a35926a1cd43096e2ad2643c29304dd31e66438c789afb1a0c7344d3588e64ee2064c48101913106017878481e703cc26685df09f33a9467044cd8ac615946ea40f38bbe03cc6cb84cd020e38da266c5df01e601cc6cf8d7d0062169c1008c4307da3104266867309f238bc6eb87bb1a69375e3038de91caa3b2a27ccc41099a19cc1f680f309f2177c0398d9f0b4e08046be8c430ac615842b2942f1ade38cc74e87bb0c0e184470e808104ea375c3e2881f114a1e9c2dc8e9e9baf35f401885a71d62394c17f8dd706d638a269ac7bd1cc63ac2620c0f31ce11e9e2b18565188113e62ef80731b3e365c2b18565020e38dc27c942f1aca13342728ed116f63ab227cc5df1b2e041c71b8e2f1ce2133427084e509f238b421c8d3481e7158c2b28edd09f203cc3d38e3709d2139c2668e6b285e38b421c85bd2b7210c2735cead2afa3b423d3c5630ac21a0426b93f1099a004c00d858d09e24e7476893111d5903ce0798d7d0062095c2d38e6b0f4d03ce07d80f901e638dc3468dd69c53158c2b28e289dbb04540e881df2a953b6e2c685810d793b3e2c08ecd8b1618aa08dc7c5276e046a079c5630ac203cc07d84dd1c6d3b160d289909cab184440b8e549d3f123c3184e9d90de168c6218e9d1cb61bac2f44e9d84aa396a749c4e90d5521063f482070f760afc30388409cd70bdc72d4e2183be07440ae4dd78ac615947494c438b8a171c62181df0ac61d442b285df1cb63a7c2668ea519c2365c6eb82df1cd650bc1a092ed1c4139ae62182db0b8a171c2ef807319c2365c6cf8dd705be0bc473587791d393a7e62185df05f20bec74f4eb184ae086a74fcce11bad38a674e942f1c51) (ReplayFast.packedGroup 6 0x10c2b75c1ef1985591e26392caa8a724e44af89b128a627ba08dc03b0236086a3d4c5b70f5218aaaf9c5950b0e18aaaa2cd87094d491e92392929937551464183a5193555161ce83ab19ed537625c9544a8ef10bc6c3c43500ba1f32400cbf71b0e300a3f1c1e9075e0264600440980921022234c61f08d106f630a862a824b0edc765411f871a09743b58639023e0a3c0de81c129b9047e3f193851002202c1b481b928ed000e0928003023d3b362d7866b1d9a17fa006c00d04294eee18693ba85971c8416555a38066568a758c0311d61349e36a9646829f1b6c0a74d1d8bb657ca3dbc2070f6d333e68e96eb0a3a349a65fc6530c8e0ab25c2cb85199e32fc67d4ccf86960d5c6674cbf869e32fa665d6f5197b332c1a783571979332e665834b19e95bfe917917704964482b7ec7650ad546ae80f91ab04f64482b7dd195048e456ab75c5231a3b34842908d1c8a7f14fc0bd557f943a28842638a14a1ff107465d5005a26e40dc13d91c0a0034f542494fe1a002401487f827d1fc213947f4500584fe09e480284e520194b3613d91baa1f716b401f957ea1d35bac5aa4fdd9fbe11d47ee4fd19fa209f48745001a00243ea923d2cd09ce439a800c27904fe40028c0d1812256092c92356f9807a00fc83856f78106122405e56e3869a2e1aa72c7690f1258228cfd6e329ca095c124919e8bab175411f544d8ed2513432e56f5973a2ee41a68b829b5f169c6d756f38b6a17fa71bce3718715bc64538c1e9ecf169c02980669e9f3d9c1278f4e9e0f3c5c1278f06addf2d1c5ab834d16852e165e38b9f069a2e12b76cfbd1eb2092c7a356eb896a2d32b74cf7122e6094490456e7973a2d241d18acc9107220ca3b56a983e607b4565488391065aa271dc07b1c755b9627192caa37b13bc27090daa1f743ec13e8fd8a20f09fc13c8feaa06740cc899827b237943fe88390fb09ca43fab71cf5b1e92092c7e056dd9fce09247fb4f39adba3c1413e8f38adbb5b8c13d96dcadc73c1c1258f16adc33f9c1288fd0a9cb459c12890f2a46b4bdca094db79b6e16b401f94e4a2fb16a48b550a1a13242a427290a0a1eb0d5c7aec34f18092c6e07d84e716353d2e27293909e6f43d47ae8f4b1e6e093c79e4f5da2fa09541238f5ca2fb48d47bf50f5a2fa0964126825321e945f68be90eb04a2449a8bec257049245f2b6fc5d526f557262ea829b26f548d61258f50a433171c1258e349f3300cc9c84f9584a25722796cf2d09e2139c91a4f2da43213a49084f259f2a3c9479684e51e693e567ca84f109ce3eea7cacf9909d23e52b62c2492d895b767b3824b1e9d5b6eb6d8f8f1e7e092c7a956dbadb644dc12890ecadb7092412b9186905b20b422a56d989622ec2b6bc5af0bfd5b567bd9123049245e2b67d4b90a5957f6afe8be2ad975b2cb6756d3a7fa2d1ab68d6d104b209348ca56d1a45e09448bb56cbada25b2c7a256d1849a094c87756cfa2ee44841248f76ad9b48bc8bb82511eed5b2e1238f54ad9345e491c82511ef55b1e5dc852317654416882825104ae43a2882d105049245bab62c05100cf00c403356c3a5ee0572af8c895006657c2b60c03d09e24e4253ac68d14e95af6b5e8b15183e0e5c66a56bf8a4e4df2b5ed6bd07460e3c60956bd95c60e3458556bb8a462cb2b5cc15502b6051429656b7aa26135ab5ac015004202f2b59d0db09ca4302677ccef19e55ac624b89e2ad5f169c3e056ad8ed60f72b55c5ad2a855aa63b5865ca897512c32d4cef896a33baa2cc76928b15a9e0f996a58eda15bc9b39494ad4702a405781468f8309ec3e056a18396076c07844fb8d8a13eab4fd25308ea4912b4ec3f107de110aa20c71502c65102b4dc71302ca14daa20d4410e515a6623c9224ad2f1a8c65b4f0d8eca3c32b1cc1612c7150163b28521280a398a1b3c1d303b6023c97b432d865a06fc1b3546183e25182b4ac69b0a4632daa30c09b28c159be25b8ceeaa2b016411a5373acde4dca448c8912a294afe17e90d8a57b48bc3749230a45748ac95f86eb257933166458349198951d64428724931f149c4c74a758222136a539ca7314ea2a42539d47506a60d345395475a8ea039254ad48d15295a4e09793ecad2304bc1915673858659cc1c1568f8ebe20eab46c42b00c938c6718806cad17531410b56898ba610dab43c68305a95a1606984a8ad07033c03256818ba610ba60ec3a1183911b630d846ca7771a0c9dd4bbd80fe01f40f24a51977a29442588a4eacff1874139567d888a112c2938436acf702240f256798a4e32e2b31d2f72cc600a2a0ec85f098a5072b3bc18f017959d60f695ecace7074c19f5671801e006405e566fa5de5502b36c3f52a5e2892b35c1f12bd959a630e8270a66b010c99a44419c061102b33c22b2a4d172e2e585feaccb10dc221566382520552b30c1f1096e15baa7ecddf067d0b2e16594fcacbf0cfc19e814b26f558ee3ad81ed2c755976309862aacb7082c107833cac770eb434e963b0ad55966aa387150736595e44b8726acab172c2fe56538b9617eab28c6130c591f2601887c915453bb63278eecabf71d6c34d86f2911757ec445564f87ea0fc4288564d841e0fd4346859e9297252c4a6859eac970d34aea564982864f7ab23c2c7292d59160b784daac871d7c2b3564182de06bab1fc6a30232))))) (q (q (q (ReplayFast.packedGroup 6 0x3c477b8497155214745534c878cd617fa4f8c88f006e1de497087c50f2236ec035477f8efe223e2b1856500a2014c4f8477f9b661dfc3f68ee108ee3ba23f6c47327b11dfe6d98c871dc255d472b8075111e3b042de86811de20fb43bf96ad01fe1fb46ee4c879b661de41f58077111e3b043bf96ad190d1fb673686832f191dfe01b877904021dfc3cb87ec990f16f46d981e303a215946ee807300924c1421d8ee901e23b44071849714cd223e01b87790b5a210644a88210f361fb66dd80a28ef308043bc87ed1d820f9c01f85ad1b1a223c7708c871b8236cc420807300ee11e4b56889528ba013c0288d651d0e38f26e0cc8729a2223c7708d8d0fda3b042d6803f052638f4774824900a211d4ad54c87911e3b846c687ed1d8216b401f85630aca395c03d86111dd211d44168895092e20847688793285e38f4bcf8dc0911f1de4aba8e5704f636e46d946c388ea125c3619363111d210613d8e57102f1864bcc47ed8ef22aec6d9827b1cae1864ad0866b1ac91de677e87ed1cae09e413d8ea31b66205c16d830305da37743bc8e6c902f395c2b08d6f1dc2184403d8efd0ac6159440b8e3d285e2104768482d88ea20b4abe48419dd215846b78ee1092e16ac1088abb1d8211d44168e52902f395c2b08d6f1dc218441f58ee91dfa5e4c2d582012f3e205c7608d8d0062086c3de87bb0b86563240bc47521f51fb677e95751dc25e6cbca87ed1b6601dc30c830300765ab4bc985ab0402077c3a888170f7a086cbcf8e3d11460a4c757836b0032399a40bd5751dc20fac3f48777102e228c71e80511b19205e1ae836b057e39b23f6cefd2f2a0c0cb56979b2aea3b841f597930b5602043f697a11cda205c3f48841057e170cac6835d190e38f240bc303007616ac3de821b2f4a5e7c40b8e3caf4b16ac181803b0f7a086cbd081df0ea2162cbcf8e3d05260cfc11f57a3887e503abd0c081060600ecaba8ee107d65e4c2d5820106d609d413786070b160a4c71e958d0f761ef410d979f84923632ac6c5630aca310c2e4811d1da210ec21747ed81025e6c76087ed107e39b23f6d7951dfa5ab4bc984f1060600ec2d58e4306ba0afcac687ecaf3b041c77857959dfa5e6c30c97952f320472bcacddd0bbe01cc6d980810082069405e84730102390c247836b1d8239b4176979521f55e6e77e85ab1d4609fc17f8db30102534430c8eaf051638f4bcc811d1886092c74786eb264a38d2bccc5af0cd618aab56c0fb01f25ab2bcbc11d2f2b095474757938cea19ccb56ce6d1aa23bc2b0ec75f2c39424eb56909509ca424ab56c4f109ce47d2b2bc5b926d91fc62d3825715465314268432d86920ae438a875b0d3a595c3f887ff0659215668e80dd0be921360f68cb68e635c5c9b396ac8e5f1cc439784c709fa14dc42a884caf2307b49c0578f8b9e10ba9e3c527278d05ce0bb8172a6bf05149af578d861e1af2bc5c5b726d95e262c48630af0f16dc314578382f2527c26c9782af0b05e4bc1c72107055e060fe83e2aeff2284bbec81519854dd6367852526e95dee2db965caef316242cd86b4aeef16dc31844078b7a101abbac64f085212b2baec3f30b6e5d72bb9c43b080d5c763a0873f2e395dc63a0874f0e11263e20e898f0e9e129a0b9c17300515dbe0ea84a30aa11446289851103b61d3c256576d8c2e11babb5c4a709521d3c0ed8518aed307542a857678162124aa4fc179293d1c6638c871d0b3d5d9632387ccaec7034c256565380924c12369d6530bf6173c25645cd8b9a1b4c2cf576185263472bafc04301695d7630b859e907b19943ac482f907a20ba382c76f0d9e1c12badc7c50f2201babacc0e300dd5d1e0209746aeaf020c02080b8aeab122404180b8aea7069c4c8575185160ababa7c01b27d15d36025930680fb01f404187ccae9709546ea5749809216e4240931aae8f0694b7b57458b5a5d0e01995abab560ff2ba0c67b05795cfe37785ecae7b00b4035536f89024dbaad6c0512b59523636f869b0d724b4a9e6c52900e1342e32393cd29512a5654a948d096e342aac1d6692b061f32b9bc3cf0da21d62755c08d1d5517d603197368bdf17d42f7859eae771b3c38352d9a5b20912b10c09d2c415ce67f282ed20255cde2ed8432ae6b30f45fd869d187534fe36b85169a4334fcb188c910d3a34824c9d735143228ac3508992ae6b58c450b869d131558c634d96308d0b1a243428758ae671b4c3ac86890a31457e272915e9c670c0c719507389e241cab98cd3b193e1a7469c52ef8ba2090a1b4d2ef06d15cbe9778726ae5b19fc33e8758912307bc3b3889107b95cae0f483af013206222dfc5bf0d795ca63898724ae4f07bc1d28cc2a89304ac099942c99571d7c35187151956159a746c0cb28913a2e7468e8b03c9226e320822b11355c9636686cb0b3d5c8e30c8edeae431dc4092571f8c6e12e432e571d883a4dd40ed84acae3717e46b057178ed25c5ab8cc41d2a11195e3b184c12e2e217c430888d10fa195c378571783e213042b757158a1a018421a40718d9e145a037c071000201bab89c3131da95c461da950aae1f16cc982570d8c2e11c2b85c42f2d025c0e2eb8758ac7b58f4b81570989265c1e2dc93048b8317049825705825a049c1e8942d03ca05aca57570381ca2f5c3518be6ae03082c15056f580ba) (ReplayFast.packedGroup 6 0x597a344c68909a91c162fc85250e095186a538409035d51760fc83b7036150f6b008322983b2d1c5ac8b57183a2d02a1cc1f52a1950ce0fa9640a7b3059ca3e53a587225a529c4d23122ba0bc492d5379828a14a40ac5377a6ee0bfc7285377a6ee41d41749068a6ef0b9c1809116a6db12143e653638d661c2a982c4b5176148361c89540a2fb184c30a8758947f0e8c51f51658d3658728a5c75f26e5313e6278a6aa27712dc5e650a18e9e1d04386446781ae119a833d1630dd6459206ac3d101aa022c0f24bdd8a4614745ee501da61a0322796c5d70d9e10da77ec47b00720ff277bd3990e15145636785149de312249bc4ee980ee028a772cee506313b862d485a5248100162d280049dbb00e476cc5a50b8e56ea768ca4b069a291a233c4670f993b1e242936c9c9716b47254ec38c8e5a22760c0d32ec93afe0a286cf0a52145275cc4bb289931d61a78c749d4707c4b114ea1828657da04ac67505c60252080c1012a693a660fe93209d1f1c7c1c34e8780a209340364e7dac42298a736c61f0a8211ba311c08d0c4609ca733c68509b5399698c8e0e9caf14ec26d4e5385da0bfc181908e9ca3394417582fd23c9394685c82e5212938f616d963c9c231b448ec4dfb8c8e10ac2564de98ee25e026eec26f01ae560a6edc5830b261af26ecc2572c0932066408c8b071a300a118c4811b31080e3f482030cea03e43dd8777046239526e7c03d1b3937262b194d49b83533c16c4dbd8ce603eca194dbb85324dea6dac50f086d36ce081813502a250f26d5c5ab26ed36360e9838289eb15ac27a8847908e21726c1c76102ca36f26bbc0c529b935c625e946099cf3b3c9d347d58eba5502140c091034a087c055828104de1f5487b90670ffe0b841b24cbb847e08f42c595ae99470eac5404c878982512c9cf4c49872a0cb260ac4892ead2fb613780852cf52fae1ab934c97d31da4b8b84c127492d6e79690a0962358b45be49f1ae6258c4651492d81fe5d0210bc5a7042d230e46194392295230e23b847b2275223e37590469083165cbc447ed8fda406480f847520391fb63f6920f08ee48323f6c47b2d310a0e23d803907fa0a0c05047a5ae1a124a3bfc77f18920e4460a477f874a0e3467347798b5a169c90b46c38b4a45f2340c44f1db915de2c585830bf90fb62c785870bf90ee62c885890bf90c5e2ca85870c510aee1069700845f32ec68e814e845b1b4419f42158b66173c21d8600801b0c5c6fd83cf0ef208bc10a83b92b0e00dc1168dcf001a399476c83030f4a2fd2006c573079e0bac1f6800d17e908b618b8dfb077200dcac3822f042a1de42b983cd079e3a8473283ed001a1b0c5fa400d84060aec15c822b045a24b400643ed879e0f445f482b917d50ee611782150ef20f341e58dab0aee5554aae8e651ca20d7c1dc8e98845f1a043bf8e991b5655dc75f4215879e1fb46ec82db0ef20c5c6fd857304060f341e783d10796558c2bb8eb9006e0fb44208dcf060e555c1878e7d1d3219c42c98ec7048e09c42d582151ca21ef43e18877111e230c1178bee91870e441a686a6911f0f3c1e58c05071e04bc56e4841879e0b6c3d287ed96860c5c6ed8dfa8f4b0c5c6fd857307a20f2c3d2824b055a19ac76147a5879e0f34ab18eb907da0c5c6fd85730aee00dcac380fb04060f4410a87bd0eee08b459f47798ef215cc1e683d117da15cc3bf85771b9239923bfc3171bf60244aac8d708ef30f3c1e683171bf615cc73e824716fd1b0e16f8e7c8d030c5c6fd82790ef10c5e18b8e650ae639f419386c3079a0f3c3408b7f168609743bcd5591ca10c5e18b8e7c8d8715cc1e783d11cfa0c5c732832716b61a062b9824d1aed0c5e2b983cd079e558c2bb8d8316223ae4ac38ec71b9e0fb407d84e9006a0bec6bb820300a254ea079c03503060292064c5c70bcd02562e38327049e17a443787eb0fd208d400482bc808f363434083171d8202540648e11008e3384017888f023a3ba4128935301e6160c3618de91dc11a06023811d062e3b04420953510421e4c0648e1119c200bc447806c862f03249d88e10812b032470893b11dd236cc07181d103c603c40ec80c91c22011cac581af19c200bc44796ad023a158c2b28ec107ce21042d295352ba6206441082510f3638f43f6942f088a230c51a80950eed011e77480c91c2216d43d28ec110821de46d980391b1a038c34088210f561e6c3f693070442011c16d83171bba5ab43bf809502451a063d28ec10ef236cc01c8841019238442da889507f616a418b8efd0d0253244f848419dd211ec4208db29553011c98347a581925d34708477f862e0b6c1f396ad0efe36d477e477fad5a0b6c0648e11061a0c4c7368ea3040e060c09187a50eee223c6c64317819238443bf8efd062e1a044f8cddd09ce3bc23bcc0c926b238422e0c04b0b8103263bc8ec1157603223bcc0c90ef2210477447799b1a16b43bc954304a63a3a420c5610aca11cc23a93891dc103260648d8c8fdb028cac480771cae55d4770477f89e21394bce8ddc819336cc3bf8efd10823b843f680c91d811fb6aba8e5700ea16ac01b87791b761fb4280c501112921063bf8efd0b5636cc01b87790ac6159403b89f12f2e092471e942f0ba23b445548ec108f22102554cdb303c6158c0e885650b6636ec643843f1dd2)) (q (ReplayFast.packedGroup 6 0x4082a29d42923b150ee1d083532b2526061f883f50d8a1b1c4c053678ebe5c9c9b39660a28f451ca29542185520c5a9e0c773024932661da8c98935f0f0c1e489aea77f11ccb0253818736508245cc3f107ea22e2731c76513c20fc41fa86f31cc623be36388ee92df0fc41fa89571c0e25ba9abc37f0702072439e83e2a44f51d442e521f868e599a908c1ed0ebe58ca8abc4e32509451e1f883f3096a5a144f14d83874e360a3e8c67b0fa13f860fa93c1035927864f0851d1fc1278628d89e1228d453e097815aa28f146c1f783f10886279a83dc12f2c613f8628d83ef07e2110c4f24a1d943a0aa44654a058c7228127d7d129236609ec8134fa587a63e6e2ce942928153aee3b083d69b1b1c4c3b0872684cf01dc13d861104cd27861f883f51c1527760ec875893032604703898c93b716b4b0149d7862a0f024e9c6d1067927462ce896a8fa303fc1af82bf0fa24efa4e7c16d06fd01e607d811a80ab01e402a49cbaaea2304af982ae93931d7c9c049af8b3a257a4ccc2c3067a0cec3a38d8c930b5a7448a89851ef626647de825528563d1a4ccc3f31f4a0fc47cd969d0b0e163c2ff95f32d623eba4c2d42b2d3a261448a83f107e6489c90f96d5285255d49ab89e2930b24542c3858f07e20fcc1298259229e451c8b185ff22ae57ccb58495d8b5a4b8249bc6390c6e2824aba897a8b931724a8a491187a60ad2477c9ab1c0e287a460c3f107e65a1218bc31713c121ee0f880e6862f274483d88ef10f61e8c4eb88c12c021d7c908859d12ba0f2418b886b10d2218c40488970ada159c39281b909c214da18bd07b11de21ec3d189d711820c5c4ed875f24221b04ae4891113ba159c42d885d10a6221439286910d4626144e489990e0a274a43dc87b2c020c5c4ed875f20f623bc908859d12ba0f241fa855313ae274449b95af0e4a277434886a3130a272c42d885310d253bc4ccc76f0b3a1b24a0b8999135e0b0ca5349cba4221d7c49b872513a223041f783f50ace13ac270927a926f274446096010ebe48442ce895d0792227c44b886310d2159c36089118a361474b2789d2918321ecb00831713b61d7c83d88ef242216744ae83c900461654af989cf096e23040588911285209cc49b942b13a2272c44b938510d23a34ae4822b13ba38444cc49cb87de0fd439487250d223f8243dc9cb062e276c83d88ef10f61e8c4eb83f32be654a44e7487b9d7621ea729c1f1287615b243dc9d70b3a257483d88ef07e60fd472c874907e2129c4e78641293e26bc2ce875f12ba24dc1cc81c4862f195418b969f2d32394c2ce895d0c721d7c83d88ef2422154c4eb89d10cba5134a72888110f606e4404888529c15a7e32a907b11de5a641f783f32ece0c5a729c3f107e612d472956998b3a257431c88c12aef07c4260944ca4230fcc1fa87152aed41eeb00907b13ba1d6cae4859d12ba0f241f983f503da48442b5885b10c621acaa39576ac0316744ae83f107e618d432084a7139d484629089c90a26274a83dc1ed0ebe167400e83ef0b1e0fcc1fa89d12d32527c4d7816307361c54b0089d30a3a15ac65b885b10ba1ffc3d7952b1d3a0adc08a84e909e2509c908824513320c9c83d569993a20fd44eb944f29df3afc4e9544f83da1d7c28e944f29de15aaaf9c3f107e6555a729d685139d1676af982a70b3939467298e50acf707c4a2649e987e60fd44d8949f13d1597eb7082572db922e645c8e07119558f60e483e28b3b58f42ce56418eca1da4513563d854a57ca8a5c39b2295588e8b4911305c64492b10d73920c5516631b94588b3b1674b02c5870b2a18c2b00c3f51d7d57261f883f50d8e1b144cc8e0713a516762ce88c12aea273c25b81f107de0fd449b89e10ebe52f442e88852b9223bc3d189d70e261c9493f92b509ca27422ced575139e230425b81f1126e27843af856d10ba2214ae488ef0aa6275ca2b972907120e641d58691135e2614a15859d05860c6a2cec91128561674b6555c983e21d7c2b6885d0f5e0fcc1fa83af2e561f8ca8d816113ae1c442a855af8aa6275c4e8958d8d365ca2264c7770272132427e451387e20fd40a285270a25561e1cd954087db0fbc1f8969d088a14ac1f655838aa61e8aabac6532ae955de4d78713293e275aabac3f107e60374257554387de0fd448d4ca1a592139c871491ba58e4a2c27292d08f4705bc650422791ea1e8c11388c907de0fcc249893f13e6027425e9052844f24fc3d1822702de28440b689bb07de0fccaa189d10552246aaa1c3ef07e653fc4b582a71237124c18b47a3844e05bc508816d137607541f783f30f46274448d88c9016227cc49f838d29475a7c92b491b8eda024448d94a313fa12dc49f838d28e1528e1f883f3095e194c4b594ff127d1e8e048822702da26ec1f883f32a8623243d182a5127e25ac12e94a313fa555e32384a6a947539ca518c4c8f47089c0ea95431192246c0f8809107e20fcc50a8769098212a44fe86370f45550e2c38595055202c4316491b87e20fcc06180c51235089e11394dd13154c8e06e9322aa770e1439e8124a9bb07d409781b0a9ab0b0c11654c99342381c507491b93fa4c8c4b54227844e07d40d942279432089c1d5893e844f0b6c2c38227127e44d4109891a82971b441e7833f067a077c0a595c90eb1529e368833d2862) (q (ReplayFast.packedGroup 6 0x98e3b28566844f0fbc1f983f524e61394954420387e64ab20ddc6c7069a1bca0c3d24509ca497207ad3bf037603d434b818711ea1a6c3ad87150406237c1cc96950e4e06e60dc8368840703d434b818711ea0d842ce88e304ba237a0e4d09323d106ee0dd87a3030e03d434b89e1040609dc1138263134231240e4898b076e0c5a13bc7a30d2e061c2cc85870d6a0d7401380230b2a0fbc1f983f50d360d8466d82630b3a0b6413b91f923a20d7c93381a50925080e0c385990b0e1ad41ae8697004616544f9869b06c2167413b896323a2097449d41bb87e60fd40dd85551cb21cf434b818713e60d8418b80270406050c092934084070fcc1fa81bb0aaa396439e8697030e27cc1b08317133a312409289888377154c0dd82030a262792101c55303761a5c0c383f107ea080c36094b884070d842ce85530afe080c4b986410c72280caf98a208aff1a6c3ad8715078a21a444b872484070d842ce83f107e60fd4101976b0f1228144b3420382ce0d8418b87152be6080c2bf8395073224ba2bfc69b0eb62784b4a872703e2227c43188090ace51f424c82a9118d0d8638a81f32749080e9e0831683930e441a695da8377061c34b826303761a6c38a85990b0e1ad41f783f5040625044d1839918925a544c681f3025e0c5c1db925e83771a5c0c3875b0e2a0f144f088d11422283c4d0832d02ce27f40dd881310d619044b5859d07220722131c697030e1d6c38a83c513c20fc41fa8e0704c623445088a0f02ce0cb44fe81bb10d619044b5859d07224ff20ddc86310a220242b5856728fa06ec24b84fe865b2784aba88c12be625ac4648a152e2e18e49d04263830e1a5c34d83f107ea381c192875b0e2a080c50d816712820e64b4a872703e6225c2ce87ff295a25ba101c1870d2e4ca410183991289080e99486c50d361d6c38a96950e4e07c40f98897119e1674aa388c112e61904501418781ea1a5c1f883f5143223fc1018e07143e061c4fc93292b0628920c3c3f107ea080c7038a1f0d2e28640c393291449061e07a88ff030e1a5c47783c513c2098c50687650962159c42d886710d22054320897f0b3a2fac49342038d2e2864196820314490cb634b8765135603d447f818711de286445783c513c20f943d182630aa628344fc84b10ace217c42d8867111a21a440a86410c6e18ec31e897f0b3a0d34b258e630d3e1a542bf930d17d6179a131c0f511fe0fcc1fa8e590e920fc42534203a65206260c48a1e83930d34ac941898a2627ba0c3c3f307ea1c4438b8e59144903d607a82630b3a25fc18b869703da27843b2856b10b6219c40a82030e220fcc1fa8717144a15440ea81c9270a061c1c4836107c64b9c6268a0c830f03d434b81ed13c21d942b5885d0f5e0fd442d8867102a080c38883f30e2e28942a881d302c606240c381152826235404c895084c71a5c07a81ed13c21d942b58867102a0e3cac98357124d080e0f6876511de0f14434820312fe16741c78cc28407190431c8a0d2be628a207ac39b0d2e1d6c38a835d13c216640138a0911a203d44c982d713161c9c196889d1342223437983531f3503d616d81ed01ea28244fe88d107361a5c3ad820312d61674bbe86970eb62284ac342038e2a0f14320886d110a561a07aca0911a20e6c34b875b0e2a058c1e283e52aea2304af9896b119228540f480c30c72285c39d96590f6a1f9c403869903124e049d182912a5601d401a80f504c6080ca9c4a1793c24cfa504c7150d2e0e6c34d89e1109927debb58a0c8ef71dec03648d18d2e0fc41fa88d0938740eca77904e92f7441c7e84977897a07c4751809d29e125364f0907c926f131cb0d48d18d8a1b1ca6447898c6e19044bb469793c21a5c4fb88d1144e12ecb04886110fa24dc3c448d191a21a5c4fb89e107e20fcc1fa939b141212c44a68a23293e270c515875f2c862174442920d2841253634b89f707e223449cd8a090962278415483172316216c41c94d329c1252e81f905909ca418a468c8d112961a5c4fb84bd13c207c42b488610c660274a60897b2aea539c50448fba62e13423c4d6410cb91a5e4a686972c82289c49b88fb0f11252e2cc85870b2a163c4a548fb8d2e289c26088fa929b1a5cb208a2713c25c5c2b388fb91a212d44608a088d2f27841f983f50d2e527c4e18a2b0ebe25342a988fa929b1a5c515875f07ea0fcca4f89c313c21e8c47dc8fb03da0e6c3d84697abe628244f0802307de288c34b8a2b0ebe1c4ca94859d062e1e94a68894d142e227c43194032cc223ec05888d0942f1d7c50b87290e4a0e241d783992c6223ec4e1816d2a7554a65158a2313c21f7c4a650bb892e42ea34bca230b32161c35a8a2b0ab254a434b55af825e5452a94ca2b13c22534a2bd4210fbf1d7c1d2918b0fbe515a83dc3ef07ea49ec27892b88d2f0fd4af98a0911a212dc738885f109254a483d92b92be6282446884b7142e1a5c35183ef07ea434cb60927aa0f7285c4f0811520f613caa94d5f3141239c442e8885096e1c4c3af8a172a5241ec3925529abe6282450b83ef07e20fcca9484e909ce49c2a94ca1707de436427290bea1770fbc1f890cd09ca42eaa8ac3f107e60fd486790d3092e4322a77c4e520ad5386153897aa8b312d4a2c48ef87e20fd436288eea94f0ecc4e751a3a3460bb48e8547584f6) (ReplayFast.packedGroup 6 0x278c4d882a713da12d4b52839113dd0f9600b89e10a5626121e1c0170b3a50a47084369892e45421b0c7f90f7d0cb63b8876f0561098e1d393fc844f1b441a040f58186516cb95402787663b2a011c6a106a6224200bc027004603d41f883f50046381c4f08697002e098c42f888d044e1d941f786f10bbe38144c242778586502a07ac3f107ea381c07a86970d821b144c089bd03130b0ca4b402393c21a5c00b802304ee098c42f888d01ea06244ca86c72bf60d3c486418993c21a5c00b802304ee098c42f888d10c61d940c483f307ea527c19683c70d8e57ec1a6834f0b3a0d844358713123d0d863208904865b0fd41f9949f134e089c34b876504ee278400b832d04c5009e4f08697002e008c13b826310ce205442d938510be2234113818901ea166401383f307ea0b6ca1d859d062e0d8416a836912ae2654a4f89a72a6e239c32c94a686d31b1c1a495fa86c3278434b801704ee098c433881528760c5c16d8599004e0fcc1fa8361293e0b5c7d2436193c21a5c00b802304ee098c433881528760c5c2ce885d110a217c44682270eca0d8439a87132bf60d5448f436183fa1c9c1c483e30e7e514a13bc2270d2e278400b802307ea0fcc07a89c7293e2894131885f111a398c2cc85870d6a0fc413b89ab1c0e589c50f4277869e249a113c6970eca0624011801701ea27841f783f107e60fd434d86a10d3e1a544c989c711de527c512826310be218c427822708a209dc4d583c706c21394298926b093621aa1b0c3f507e603d44e3949f0312008c00b85990b0e1ad495a907b2b5e156213bc3f507e6271ca4f8a2513c20f941f88e070586287c263929909fa47bc20981390f6d080e27e81bf288d062601180170b32161c35a80f50d2e27841f983f503124ae4101875b04ee26dca4f826314060cb642e88852e5109de00b89e107e20fcc1fa95f30952129cbb581d50c6a1d242a894e52afd080e1f883f307ea271c506949f2ed628942638a1e8313008c00b869707e20fcc34d8a0d118257cc25388d5145218d4b3d402381ea1a5c1f983f511a226ec50c949f0eb62844389802303120cb44fe418987e6005c1f7818924e6062400b89e10d2e28641fa83f301ea26eca4f8a1104c6216c389875b11a2008c434863d0c7622b49df83e504ee005c2cc85870d6a080a0c4c9e10d2e005c50c83f507e603d44dd949f1422098c3ad885b0e26234401188690c7a18ec2cc85870d6a0fc424d8189253e1a5c9df88ad07ca09de34c86930f7620641fc418987de0fc4935402387860f244e8401781ea1a5c1f983f5002e23444dd8a19293e1d6c50887130312008c4fe4189aaea0cb41e4896a80470fd41f9949f1422278425b84b511922854a2b893e802f008c00b818901ea1a5c1f783f107e60fd42ac852f293e0d84475402383121a5c34d83f507e603d44e3949f0ab2005e0c48277002e16642c386b5277e1a5c01183ef07e20fcc1fa8369092e0fb434d84e509e227e450690db09265a144c843ed8b32161c35a83f5259609dc00b85990b0e1ad41b4849701ea27841f983f52a86144c1f689b7293e12621f6d5f307d9144e1f883f307ea14b4bb589e286d30fc41fa836909ca4a821b4c3f1254d06260c483690f46005c2cc85870d6a0fc41fa92a72596125c4e584998a26131c5014369831203d434b869b0d4a271a0c4c27701ea1a5c1b4855503121a6c4c984e509e2271c0b683b503ea04bca8a81ad141a02c43c4418986d2155413b80170b32161c35a93bf0312126401e83f502fa3eec1f883f52546014c2bf849120b515fe03b80e31b61126613b83f10b32161c35a83f503124a8c0be8017277e437c0d3905b00ee00e47dd80e300a636c20c4c36904ee005c2cc85870d6a1a5c273871707e2125c76b90cd035249440c48a25096e12d44678a2105520c5c1d289448313126429884c7031227841f883f50eb65ca444f889710c621a436384b7096a462c45c83170552287470389a886d34efc07a83f307ea0da213bd3bf01ea0fcc1fa82770afe0da413b80170b32161c35a869707de0fc41fa87250d36264c512873b24da125c50688c10f1357cc46a84c114511cee34d83f107e60fd427484c7143e5dac09790bb14191c962cc85870d6a0fbc1fa928907e60fc493887178e4a131c38b95f30a251c5e38b851393fe144c4f1471787e20fcc1fa88c12ed61c5c465472587e20fcc1fa8a03118257ccbb588cf0e2f1304abf457f84ee16642c386b507de15fc94886a582da264c1da94dc84ef005c2cc85870d6a1a5c1f783f107e60fd413b857f0d4a1a6cb36928524de131c24b89f7143d1a961f792908aff16642c386b501ea1a5c1f789c70d364a4213bc5990b0e1ad407a83ef07e20fcc1fa827724e21564a4f89b7118257cc45e84c1138109de07a869707e60fd434d89c7293e156200bc5990b0e1ad407a869707de0fcc1fa801724ea49e434d899309d2271c13b90bd293e1a921b4c553293e26ca00bc5990b0e1ad41f9857f06d20fd4958827709ce43440d3904d07e24a5c9df8017025e3eac0718053214616b497e91528aff0da41f983f513261394278812f219d0da61b485990b0e1ad42ac827686d303d434b83ef07e20fcc1fa852f293e271c475869b06c327a40f68513088a26f42ef86c5262509de1f783f307ea49dc95784e52565)))) (q (q (ReplayFast.packedGroup 6 0x974a828167023e201440187ff11f220243f2880b0a7231343db844d1d8223ca195c28d06c60b04190863b004a0cac4ea89bf0ec209749b9432b851a0d8c16083210c7600943898165065626b412e94bb100a200c3ff87b310121f9444b972b0a721f5445f844d13b23b041e4cc4d13990cae1b1872b05810a361b182c1041e083418b837f0f1205b4146832b134a1cac472432b851a0b043b0820f041a0dfc1c0871102da0d8ca59872903d6228446b881506963aea146c63b0f12265c349820f041a0dfc0b696b5012218ec47682c10f12265c0b083810e220d8c01283c9041612448f191bf230a0cac146875f0ca11a4e1b183210c760094104859704165e64487822b0d2643b21b1c2c1064218ec107820d074a0ebc34c89cf11d90b06190863b041e08344ef82c1071a0e8c4e289cf11f90b0649282090b2e082cbcc96da81fb0d8c07e82c08f6f1d84b75948b11611ed6107820903161cb408a95248f4720c471d46b7804a0a2c155432186421e8c31d8025051624d44a7890111b624cc3b08391292a202c9c282ab0d6e3a3449e948310811ade10687b50d6e3d8a3dac20f041600941158931051a551c360833c86431e8c31d817d2af6253c1078209126a24cc3b0948b0e2a058c409880b101a1ecc3ff88851d3a54ac393811505de1a44190892a8f47253c107820d06fe05b446d863b0f460e9c49a47a3841e08341bf816d062e18ec49a894311b61cae0f594928c7716242cb863b0e551e26107820b041a0e041bf87472c211cee012820b041a09741cc916c8397072c1f1472b804a0a2c392c2af0e3f1dccbc046f184ba242a35bc209041608348b6824921f11a5e474809911751a56a0589088b2b083c105940a857705149e64025804a1a5415d85950de212dc45945958b2a0a9c48b84b512410aee34a80250d6e1c7c45982a701a20aec480890f124218d40f9869712160e3444146978d2e0e24a55471f854622ca35bc6b70d2a009448782a50d3d1ade35b869512020e34a5546b78d2a009435b80250d2a1bc4a4a881310c639c449246f18b2a245a35bc3890d2e242a34ac69f0d2a19ac35b4695804a1a7c15282a70de222fc45a81f30eda234c1d283db101a221490694930d291bc6012869f054a165437847178ec25c9a378c20b03e212dc49e89cd0eda1bc45038e11133e282c43283a5101a2214aa09493136a0c5c50046f183e22fac409886313f6148c9ae8a0a8d6f1adc104820b2dfe082410596fa8d6f082410585df2dfe093c12a90ee8d4b444489082e120e11a7e2c485970c551a6649a89df073226b234bc20f041a0dfc1c081d50e920aea34ac8cd062e22ea314c3912dd5165606e86530575009642086990c521a54012859512e20c5c2a983bb025e50ca2cac97d004a256c2ca86968d3325f434a8025077a0c5c012895b0b2a25c434bc699292518a634c8695004a18a434b8317077918a605886288d3300940f9895a8d2f25f44b8802512b61654a4946958416165cbcc82090b2a5b6c4814693841619647f7824b206d1966105820d04f645b412591c08c530094155459da59a40ba2cac929004a256c1d2897c878b083c1049267226a0bb48f142138b36162435b4025841e082c012940b12a900962ca83c5004a256410989530b3a25f447089290e2a058c31e88b70c521ecc44f872a8c7b16242cb863b855218aa314c0991cd5084e012821312b116761078209025e0edc18c4595871200944ac820f041216544a9831b12fa0e6c47097212ef10f1610782090d220f141c491d50636254a2cac02512b20e4c49443c5878a254c4be869d12f200944ac820f0416274c4aa8213857224a4481820f04120d1c1099108878b0f144708691041e08241db831a878b25f42ca802512b2058c348820f041225a43518953063e045474e87ad0f5e1ecc429889f0faa25d415488b7078a25b42ccc52926fd0f160f4820b1c2225540b183c5027a505c4b887b9018203144b2944312c21d7c6b8459592f21a6c4b44025841e083401283b126ad00964be8953041e0834a5388e10b3600942c4801512d21af409a81190d46083c84a820b20fe502c4aa832721510c5e0bc83168b1f005c0fd812d295e54b405380f08b0f1d1c39f83b12c7a0e0a2bfc3b31e5d11b6329846c8a270a1c3ed880289c300cc19385c92b4a1f2a24dc5031e5112661c1837f0c42391a228c25104ae43c2209c6f90dfe1d6205bc1a7010602da1fcc52317a50fd62e385a7049617a21f9c4c1097629921f8c6cd0bb90fbe128918e87db005c38d871f0bdd0f9627584e125090c5e107820d0e420e1a07ac5af0c51007688e911f092e448200bc5870b2a36a44f08985002e14ac07a83e5003a163c121891528560c5a07ac9e1130a005c70883ed01ea278429583ef130e58ac4f743ef802e38440a183ed29aa5a4c4d8894d11e10fb62ce942887cb005c4f089850a5627b21e1c6c9126d0c5e3358f3681eb0f0c00b83f507ca23144d789151d7e07c44f383ed0b3a0c5ca14895f0ee237a4708899b068e04f44c38125076227bc47889391362058c07a43ed802e27841a8834b130e266ca13814305865a4c4d8907d11e10f0e1f283c3002e24544cd81fb06960d1c2ce8317130e1dc415483e313da0ec48a343c38786005c4f083e5122a509c708835103e650a44c395750586) (q (ReplayFast.packedGroup 6 0xba447b82211be923de0ac82e51d2e011c1818dcb00e606a44938da489f3007c13a42e98b7605641728e9705cf011c2b08df5060654646e542e582b20b9472f82db1b890b960ac84f905d20b9c1728e9711ee372a27ccea502b213e44828dca924f351c02344f99cf605660ac84f912130b6c99b46bd801e4dea27cc4f902b11336ad688a482b3056426645578a363882266c931099a011c49582f904a63652266c2db008e158449781591262041c35e81051212383470c84cd05ea37e40d48557026a35a4239802b0092014c6fe806d09ca54c2484c159125224c2482ce83008d1af648289091ced05660ef87511aca16c40ac870127ee53f449341598ea2077c0ac833f0d060b6c35e415983be07444938158925f0b6c497893112660bdc16f8d971b8e16c46a54933925e24cc49882db1b7e0b846f886830d7b1d0c3a886b90d7a1c32499c93105b61ae43808d9705ee0b846e28df0926324c470c82fb1b7d24c617b82f91bc924be023875103be08a41a08927125224ae70c82f51d0637e2494c04705f20bc47418ea8924f011c9768e831b4237c416e8df8923f0bbc73049159b4a038c742490d8b5e092433594011c49242e3358ce692130be46f8490585c60b7c70c49038b9e10da480c5d10bfd23fe33593a68a03038c28045658ac6159421e978e91fb19cc33a8e0d1aa237c247dc43107e123e66e793488803276c2d694a5080123de9cc8df491eb0d5c66948f3ab5a54d212fca8f096e33fa065c0cb0c82097a478c8610c6621ea477c5651de123b62c985850c5923ae0078d6291d3148ca0148e78da2384438685d126f6056c975934a91cb1d3c3a0864f0c96235438447b7a6761eda471c97b22da3fbc13d90ec8b0f1b24b0d41cb8b0e59cc19f873d039520f6336883c91c31894313859e91ab1acc358859e8837106c12c88fa91a30bec6de48b382f21c8479783830c4606dca4f40b5851a02d235bc28f0e6e52b20dcc09929ed02d60dc8907004a0a2c08f88d10372241c2ca8909124a2404459811f004a083c010820b041a00540be8099016a1adc1d8890b04ba3fec7f583271ff9234646b83b705551ade0be811f121e0ef46c18317123906e60dc86b7051a234434a8349124619ac385852b12251bc625e94aa8d6f238414681b911a20b6c01286b70ee6238a35bc6b7004e240437888d491c71cf439448e18042005405a828d11a2083c10488b31202235c04c8fd5204e0bb480748df8606423234ac20f04161a5246ac20f041208348d090f705da46ca469d0e11f8e4302468c2db0b36363a467c28d123123363d7972a91970a3448046bd8b621af2464c5af0c55231e0309392918b05e4390952f09b20e0a460c52b2e351cce0b481ae889f03140f7809d2962113c073873329ae1e7245fc1f527f206b245ed3ef0ba2359245dd13905de442a45cc0db005122de1d194aa916b07c4b4a48b183ea074c0d688af814e02b43e445cd9a3a12ac2fa41218902185c2dc85cf0876102c0078011086a11bc2e68017268e14e2000c00100120482269c0fb09a522b6146890e914316442e885cf00ca00a203fc07f2ced227e0f68eb8913b1d3c3a087068b1f049c2c748978a3a5a9a2f6c0a901e117ae20d80532b5220aa2b8c5ed0ae217aa38cc02f00d9174e2e99702802f005c38c45cd802e17320b9c01702e505a600b81689123005cb924883802e5122436c0172e0917be00b85ee9063005cb61482d802e48d2405c0172d450d9e00b8366900f005cb314805802e3bb2401c01727391fe600b952c858b005c16247e7802e52ba3f2c0172679193600b864c8fab005ca064147802e051a3e4c01725ed052600b81488053005c014459f802e167a3ddc6cf26f214a418a87088e4f1a8c39347b78ae6384c1278df28f6b17e436785251ac11ece332866d0f63075c4ee428d8412082c1468f3686c707b41b1478983da2722314c7610c511cee069936c8e630e249bb414b8ee2052a395c1f30e611ca6ab8811e8d8700fc4ae46998bae36d234bc0db1bf51a4e01b8daa8cb316b436146518b4e5d2a31dc14127bd165e2d997728a731204b2b44eb89225772233c64b08cd0f2600b828b004a50b21e2c39b28810d8e3af87b08657095c3e443218ebe5482160c2571ecd0a4627796e4851b165cbcc426181a61f3212fd495270e0a420dcd7510049047e420802506420f1412f82610c760a340dc89ad023e0d8c1608209065644d413d9035091e12240589257248a494c45d84b710590f1631d828d037226b408f8363058208348df88410657154c4df81f3292506e61b182c10642009410485890b2e083412e873b21f246fc31588410922122c32a84731ffe46d4bcc86590b5a47042e38c552af9047e146836305820c8431d8025023e23b4474825d0e2a1d8490681b92965047e08f828d06c60b04190863b004a0cac4d6825d02c652ec40288030ffe1ecc3f288972e561f5445f89d90a720f22195c321004a0b04a45880b270a20343eb87ff29760cac44288130f660d8c39684eb06c60b043968691051a0c841049135078a09ec3da898289d70a341b182090b2e082c420848b13725e649fe84eb2302242a29cc0d328862102195c11f051a0d8c19080250b12165c62689b5050e18ac42094670d2d047e31d832105820d8c146832b004a23b447b88e90e26) (ReplayFast.packedGroup 6 0x143a4eec9dd13e649a4376926093e71bac377926293df1dbc46a89ed91221c1a4f4c09f013a28d24f3c099162927960a8815302fd278eb0a901e93c304ac3fc49dfa3fa480423a920293bb482c90486e92409025637585a30129276e495863093b316ec55949cda37611dc8dc49c7939a271a4d4c9a9206d275611485730aae0cd4495859e82d3090c0b4814702fd27463a3873d0e0d26d64e889b5162927461d283a3165106860d0819702fd142e28585d9067214ac36e49cb93960e941d18b3c939b0e9451f49cb9a0e0ebc58c49c98f261c624e3ca33075e2a4a4e2c99720e12706ada83a3074a2b5a4dfc6552b7d26f607d8e32937707d442149b9a4160c0c84b4987930e496a4dbc7c9121126d61d78cf68a13142421849b38b4a56ea4d8c5a518aa3bf24d7c0510b8e31a24d6d02d2056125c81749ab85f644e24d4c6eb2071269e3ab80b8934b358438585b71121268e7f386eb1fd126860828028933f03bc076817e89f7147445594db09f526564ca8a62933b0f04aff831e8a93005c2a4497392e6558a4cdc54b2755265e17b82fb22b9265625b8c3093271d342a7498d8b5600eca8f498b8c3258924c4c0371dd101ce03980e4930f0c0c85849858aae0b524c1c5470c3e11c24c0ca4d096e2ec24bfd66f151925f655084b71a3525ee00b854e87db0f341f681d092f319ac3014975a69e25cea3c953c88c305cc230808e82eb05d4014497192e20bdc16f909092e3427c17591d692df11842a5496d992e12d464745f19876148461a450f8a1e17c24b5c08b08dd25a62ae967092cf1b7cb18852325a125965ba966b16d1258e3fc80f092c307dc0ab88b103565a824afc1cd294125761e7814302fd256eab0838092b304a409883c892af07ec068817e9177394445d906c8e3b2edc5269763260912be231871d2ed212ba0e5c2c30762072a4aac69b0e59254e1e482a092a30a4c311494f80be016c0bf494d84ae392a47cc0f905de23e2280c03308f614024a2c05304b21c624a1c5a325f52506a05814f09b121662788859276653b20c7c563031e05fa49fd6b321c924f632387cd095658da49dc08902fd24e63688706926f1c541cd884c926b07e40b683b3035924ce2d781bc926316dc6c78ddb0cfa19fc41e862a83bf16dc3359799037a59740ef8576918f2e045b480e5069a2db2023c047118d174e02385d28243011c090483d808e20f2209c0470825035602380d49257011c8be4929808e399a484c047287124160238db291fb011c99948ef808e2fb2436c0471b811f9602396b68f4f011cb99477d808e3bea3acc04710d91d5e0238bbc8d0b011c3424751808e5cb23a1c0472e151bde02392d88acb011cb9b4563808e52122b0c0471e01157602393648ab7011c78f4557808e533a235c0472a19111e02387e487f7011ca8942e5808e32d20f2c0472659078e02393ee83bf011c37b41d9808e48ca081c04702050746023875882ff011c0f2415997ba2f5a091c3570a46370a08ec047118e10ca07bc0f702fe048a083c57908a904066ce83fa80e7148464940479c4207440398159008e35e40808d5f11de360408390fb08ea3612083c1d103be0474039810703c60762080c1df023a0744039810703b204040f1c247121a35b2080c1d1008e35e4080807302b243ec725847308f224142358d8083bf077c0e881011b2a01cc0ec815918861bac12a8e34808f041c0e880470ac62dec2968d5f087e375a0efc1d100e6011c01f80371af22dec6af41078dbe074403993f7020e36240ef8701265636546bc89050ce6111a0efc7430ea2359438341d1808e15842aa81d900e6094c0ac847321f6077c75b807303b2094c0ac847321f6077c0e88ec90b56078c02380e3092236b20f1c15900ce5b1402987a683bf122c02341d183b201cc1298159008e155c9fb877d020224a475e4101a7ee045402381df0ac20b94380855c80e7077c0e8815d03be07440f181010dbe24246b481591b7e1d5c039811d0e024cac70c8dfd11fa13947cc4101921235a402381df0ac2040408e85651c02014c7528dbf265637f4704855b1c32157635c96930ab1156e02385610b5224542ad8d9a8203077c0e8815500e724246b481d904b2310c2ef8047022a01cc6cd8b7b0aba37f423981011aca1bac70c49299a6a43ea48ac0e308f6428a2aec0470ac21572486c5d111fd22f63df930d2b7d1df6ac28046888f00fc22347579c1a041c6df474b806238d20ecc1df03a207640f1c11502a907664848df51aea00c40ac80470eae1d2c0f181df0e8607440ec87511b96155c7458929125639fc2d689151d2e35942b285b11d02377c7428053067e24bc71288bd0efa01a407080e30486369400c97528efb05643be87bf121a276a497c031049238e2495cdcb008e4cac5bd80731b49245602381071d1200c42b084e529da0ba44108e5b0f26156402981a7122a01a2494cdcb020e3a2401881590dbe24a4380932b1d2e39fc3398f4a925300c40ac811d1886095c71a491f8b52247a493ca4b096e2e82484c1df03a20554554958a920b36546c484e51af123de2e78442888f05646bc93911b290ba6018952305cf4e3c03642e5808e329c6e6406d80620144124806c82b3056416d82e51d2e0b9c73d82ff060237d46e5844719c10b9e0ac82e51d2e0b9c484815905b6))) (q (ReplayFast.packedGroup 6 0x249273dc1fb01e2033c9ca967d0b223a92728c1fb01e2033c9ca8899270639c42458b690b1e04bc39445dd854e18940fd80f12c6e033c066866d272a2264b5086650c4e0e241de89610e8e1c84b8685590926177421c93de8bbb11242ee851b03b24ff44564961877a0e1c1078e8a82af01fc31386250712034c0488489016202a405784911d820ef41e69479108225840ea83750f6605c415386650cda055c50c80290e8601942ec823e92c302c446bc3bd079a267a420c7c902af0a3446b40d383f603c40698d7912bd034e03f81fb01e2033c06696a101a616447528e8a81a7055c3a381fb01e2033c066866d272a2264b5093830cca189c312811d1612167c00b81d90f4e1e941de858f01a5055e312866d0cca189c584938303a207ec07880cf019a2264b508a191d16163c5b480d38a5a258203fc2a900fe21040fd80d31d12210403f80d302860f3c4cf40d3828607ec07880cd019e3a74745407fab3e21040fd866b00fe034c0ab874d19be16e42228e7f2cfa3b046b785470e423bcc45783bc82af19acacf8de700fe034c0fd8e511d52055c779939b083a1b743d94e5183ae3aea0abcabb0cda3a02069c1fb2d4203c49ca80cf1d0a59f203fcde72b3e07ec74b807f01a63b049cd86472e8e35bc336955502ae151c42183f882af07ec0e88ea90dba141c0ab407f9d2e567c03f874d054e08fc73d81951ca139eeacf81fb023a19ac1c48f371cf501fe74b8eb700fe4fe275bce971d6e3aeeaac8eb98d7a555275bce971bce567c4cf8ea9828a1b7441e4e97908207ecb5080f1019a033c74b8ea583f603c406796a11d3b163c9f64e9790823a2e58983c09d1301fc9904e85a8de504a741d1c904f64562740c44503f639c473fc00f1c96011a73dd6c71cef4e6c5d796d91b6139c622285d32cf9202e40596a09ccf4dec0078e4b129d398e68594a9003210da730d59f079e3cdc9bd800f0032017c72594a90aba373e1e083bd1466373a72fc7510d69396e7be9215224a20bc8bd4e5186ea0ef2725d5e31131391e03f88989a7f1e9c69f859e9c7346c4812827b224d38ce8d694752245389636b85dc9c43167c36b8a169c33230c7ee4e138a8220f2706d22d08f6408a704d1a9203209ec88d4e07a0ae09ec8e64df9870e0efa63ac3cd02fd2e065c08c748413010c104831102aa20b46fc80831d81381602085629c032e343c48aca9bfb03bc076899f10864fc26fdc69b17452b2e56a8ac7069a2b2a35ec1a50d7a0f026fcc061028a10da6fac0311be3169c4d74dbfa2e636fc8fe4de58412504c58994869baf22649c18dd701e1377eb1b88229baf011ca1a858b086d373e16183869b8f00fc6e34dcd83f6253a6e5c03f0b8e371e12589b2819731345d88b5d173a09e40654dc18b4e36726dfc033135d2fb61828bec9b7b26d40b68cd49b3b00c46ce4c4d97622d745ce8c4d177526be12889ae9b6b11dc26146bd860e2fb2110c2212602160435e4c4d989a4e1c1ed4d9d84ae4f826b2cd651061234601788d0963b0be4725482f8b5a0924af744c3892e130c4178e3a92330a3449185231231133eadc84ce96130a34489438d9b3a0e345848399163936ce31081d09b635a9c5ce4dad96de2e741a28b828a13011c284817e9b5710bc2188da98b02569a6d2cccb043115168b182591e8d146611f823d0b024c7a26dc1d30a32151426d4c75918e03941ab8c74971b2e345d6834d17cd36860a286dc99fb3cdc3db81e3047d02f6b4980bc99af003ca484b1383f6201ca09438d871a0e94589477f8efe335c1cc8cfc9b3b0e8c1d7839719b933566ce8cf7073233526cec3a5071a33926cdc7f908d5343e1ce83a907562c72676c68b0635337e30a863098db343c6368ced29fe337a6cbc8a719f1271621f8492932f27144cb82f921b1365630b87cc9b13155c2f7433f8db20cfa6c2c6d9292d36060d484929af30124b834d758c2a1c8a6b8c0892bc135469fc93211aa135b62a994329ad3022413a48d79246235c492891d0eca07b46004d658082056a6b1c0af015220b26afca1d070d35462e886f6900f04c4403407f808201fa50dc2c3077907661e681d103b2286a28bc75303ba145a4fbc9f711dd351e90786eb250534d623a904a99c316dc669c92b0c5531563108c54996b1c84afa40bd8eae02f2653c047086d31a69a88f2898ab0dcc1384c438d0a4fa25f6c38707792f7622f87cc97a7143c251817e92731dc449c4bbd8ee250c21fcc0470869037e00f80de82b30fe40ac4b7b929e08f25b4c1f7035d0d0e3a3836f06852996b0784d49497169c08d4a3f8db20742519c74706de0cfa515d12922120bbc8354a298a4e4d7a513c58d27d128961458025032a02b44f94a2383c6090a3bcc77921f63dcc90b931522e928862789168943f24fc2788cda943b185450dc71b0b3d28666e486d70b3d285e21185dc942b07c445a87351a29284602195ce941f12442af42cf859e0e1c39084d4941b07f42b14a018b162802505c4b5154d0fee1fd93e89413429490a84f1247d1b6636c86d50b3d281e145802507a209ac1b887c902fd153e00b81730a9d2816283942e940709d42c982d88c3f187c0e84a018b261b724ffc6190b3d27f60e883870aae1b724fdc37113f3022472149f786e205fa4f9c3d10f92255a4acc1cd03b625640aa450f80c2) (q (ReplayFast.packedGroup 6 0x11ac09989e0838b109c0698627054e01fc0e2848b1b4e1034a5441c5854e01fc06981c50926188c6d341c580fe19ac44c80ef084e034c313862508e619b433282a70552047c32a80e1090a1cec0e282e5093252a4a5b9637003203c411e81f70db21d3224cc499200a25ec2d289ad1b3a2732172c0e12db6153c12d8c4c838b047c68e96db173a2d745d88bbb0ec219040e28b8f05ca23842e987111231153e24c900511c6372c4bd442781a619ac15382a9084e123c05884451a3a153c79b89c08a9f038403f80d308e6109c2478491054e19ac2228d1d121d109621184250a9d25a60eb8992921f46149229135105e3e32213c0d30c4a19ac153807f0caa038421384810916243c68e8969295258dc0fd85ec942f44d47c6825724c925a64b4900512f626b46e089cda05609ec8db49ad9e1609ec7b1497ba1f23f5c898912d1b6a44ba4b4c92512c33f9413e9102924b09fc13c9008921f01fc15480d3084e1894335848b26d6243c8cf89c0921f122c0fd80f1286a369a463d6a127bd1fb6902912304fe4082213c0d30c4e189433582a700fe047cb5084451a3a109c340c6d906811266814912b04f646d2213c2a70cd6111468e96a101a601fc154811f0caa1a04249936b0c461fb44e08499084e235c0fd80f1019a371c58988c68d030a9c33584451a3a034c336866500fe0aa424c85d7142e109c3408925121e2702492c73b1a3a1fb4a5b8dd724265712340c66d0cd611149c184990ba61c4421382a71a3a112c28d80d300fe0aa4b6d86810ab2243e44c811f1053163cae346818aa65aa49fe8e50893319ac22289610895051e0e9808f028d065e6878af9074a2c12077d559121d034e0698abb00fe034c44c811d0b720aa431880ef0c3218541c2838c823b07dc9b59585035903be06985b90c621864acf866b054e01fc07787ed10524dea077c0d30b7218c403f8619113218541c286172b3e0a9c154811f023a25ec4e680ee823b5614ae3855e81df2d7c5cf8b9129fe2f0a069c0d3079e19ac153807f0552567c723811d29a203bc24c81971e6e053c5dd8b9d16ba2ebc3b0892527362ec43208681176a07147978b8e924b0fe421a842f2ce23b040b78d6e832f0a9c1548d1d26f64e6c02f89692ce23bc40cb816f02da528c636411d9c8e0aa44928e19124a5a8444c8e472b3e034c1e7866b054e01fc5d7811d1a3a4dec9cd80190aba2ec474a8acd013e26b208ecbaf11320f3c0a781fb12ba4e5c1fc80cd29523a5408e49259132567c06983cf0cd60a9c79b8dcd26f512666de8c9b19aa0b0c24c411d924a0472723c0d3079e19ac22584451c8e03bc0768e092641392603e84369c8f567c4b0c1fb0a4e0d0a3f6d6db1e72441413e965e81a7034c3f68ded12c11fb60fd866b054e567c11f8f3701a6199403f82a9023e19543f680ed1c8e2e745d794ab27fa5b6428d807d1ac91fb60fd823f1e6e047cb50939701e2033406794a916263a545c18b9d0fda0d145b74e4783f626d466a88af08d52496b6d8925135a2ec270ccbbb074a2e72069c0d32ab21d4c335807f0552379c3db8df31182231c734959c9be739e472482791be5382672389e481a719b4335959f1bce034c2dc8e850c6218544958e091d51034e33582a72b3e08fc79b81fb2d7e379c336866500fe0aa408f88d70896111436e8343125620f407686310b6e034cb3e8ec100fa35bc7368547133e279445883231382231c9034e0983f61b3c295844915760d0a1bdc37b021a0b621c0d017223209ec8d340d380c225a4b38846b01a505c61c28171130a0e026d3d1bf206a09ec89a47ed8fda369a6fbc7212c69371e6d38e09240611ec80b4da791c638e470485c71b8e3f5487b827d223133f68198cfd200e09e47f14cfd84fa09fc88049cda26a40d4492c27b139924762db8e5e921f37dc6d3827b1c99230e41e83178a821c8a08ec8c31c323f6203fc2a90cd60e2408e807f041633f479b8925121e07cc73d83bd062e524c48e4e7b81625a84b494cfd87121ca41468711124a243c48cc1f3296501fe08e86270c4a01fc3b7866b123227b467e89d71cef358cb50941299fb02c444c96a12d2633f41dd4e5b9efa48f412b91249ca32eb4700c75f27fd33f69e28d8e92330a9c3138625041a556462a889110791ece49889ec8e9b484c2ac46bda2ce09ec8e7411d80fe07ec08e959f0ede19ac1c482a729a21af428d852b0e9a1ecc7338ca712311af69de93c90d7a056a3a6c1d70e9a3aea3d9c5b70df2337c41e87b31d71329e383973b0ea639fc21a4b69909e527208ec11d12c35a84742411d80fe07ecacf866b07120a9c46b93832d4222649cb8e67023a4f7c28d89199e6e39da46bc52b089522b616a9564908320a4796459599be104a1a1c89927064e546534157a07609ec8e140d382de4ea203fc2a900fe189c312815701a602c42ee85950db1034e0ab814300fe18940fd866b113203c4153866d019a033cb1b80d310825a4c72883bb0686082c68e858f088a122c5b4484182860ef451989608bbb0f040c483bc82af01fc239866b071203840ab85dd0122122424780b1015202bc248844508960ef4979851b28f20a9c42088d702c20dd43368cfd1c02396a2eec07f0cd6055c0fd9383113203c415380cf16f6177473d848b16d2163c09788ad051a241c48c88c72c56) (ReplayFast.packedGroup 6 0x30b4154807f023a1fd461587650f6a028c15386f3229e1cec57085df03da4d7442f888d2c922142379cbef1196307c615876503f6149c6128c230d361bcc1e7814326425a4c098812915c21fe41cd944f02fe30440bc8c268de730ac362822f180a1bcc115888a8e770aa403f811d0f6a1cec60f4851985608bcaea8c048e770a9c39d47f5855201fc08e88cb01460e243da890f17f230b41d68ae118460e2c0b683cd03f60a9c4738529184a1fd4708932112ba253c06687e68feb2fe45f78c051166487c61387f510a20f0a473c0a300fe047415487b5121e2fe461683ad15c21dbc1c5816d079a0a9c5f781fb11ce30145bd822b068e45e2487c07f0552232c60f85f911ae14ac385815b12324c0a3dac2a900fe04743da8c2b0a46308a3dac2a900fe04743da484195c20eb461647b59846147461287b5183d0476335811c8e77112c22493b11a3a1142322cd1d08890b36619852318750476166811d0c8a01fc051873b06ae370a322c2cd0c8a370c405c35106ae03923d9c99f2a1d191603f82a9059a07ec0979321045e370a08ec0a300fe0474322854e8e772bc41d38c668c8b146c153864508950e3e1c78d66823b146c051807f229e1ecc08e844a859b19ac051807f11961cec166854e8f6f0e9c56d42cd83f60e243db880b1b860d441a58c0317ea0e44a13932102862fdc166812d1b35202e09788b12d251ede28d914f0f6730f41d08bfa8e770a9c46b852b0c8b11249d88d1d1e6d04760518389023904ae095813300511146b768451233609248b1458fa70a3a320fbc1f7286d153e61e83a715c50e7e2dc84810c6106ee1d0839f15e5047655d88990239028e051807f03762d5c32282a92da506ee051807f0a9d028e33581fb0b1e06ec03f82a90c82028c1178dff2641028e0dd864127620a9c03f80e11ee248248fe82510b4a45cc68e939b23fe014c85191fd2406277c0518ef1202d028e23d80390b4a3bf4410879b0146562403b91a70c4648022c7c66b0b1e01fc1548c1f287e21022c7c1bb054e1954070858f1a3a11149d886418c821cec89b82531f1d1cee12a82591e7d1906904911904ae3dc22c7cf372762163c2f8c5f11f1e09348c345f184b2093c7a9458fa41247f47b885a51b7d146628c873b0a3a317a28cc64118b10f5e09881290051082649597768377146403f85f116ae19141548209168207ec46581bb1686050c2c78154837701fc1548b4706a61d9c1eb880f111a06ec3508b4e8c8b07ec03f851b0a424df45a845f180fe14642a7c2a9168e525440688850be219ac2a745f18a365b4a2a7c70b0d221cb45ac45198cd6082403f88cb0552153c3db8f370be2146473b81430b1f0f041dd858f019e24222f8c54f1e6e1edc0fd807f11960aa415389cd1cce4c8411d858f0781153e0fd821f26025a84a5f451985520a9c11e805f07820eec0b6855c884f189431387b2845f43d4615834b181d0826335807f041208bc5a4440da24648e412b8f7a8413103411782090c8a01fc46582a910162464b49890f0bb9103610482a9054e07ec0a1815506223982117c2090c8a0aa4153807f081a2d5cb69851b0a4208bc5a8440d881a082403f88cb0552109c40584032d26177431286d8884f0a9c20693b104120aa4730440d841201fc15482a7088a112c68e851b13260c142a7833a8413082432285190a3601fc1548e7b2da610342f893fd1eb9082628c82092762146c15482a700fe07ec4e696d2841301fc46582a9054e26b45a4820903f639ec1de83cd1cee0c4409881291e6e1fe45bd80f102f20244213454fa7f65a82104c9ad0a32146c32282a9054e01fcb6981fb139a08242a749cd9e6e1edc11e8b7b001e392a4d6c5190a360aa4153807f088a347410489939e6e5b4a104c1fb0622504cb5093530b0208222f8d3fd1855146603f88cb123217c49d8864505520a9c03f89930a323cdc5a449938892104468e8f37168e2d5c5a194950d8e203c42781fb2d7e4f7c5a881370a4213fa2f8c07f11962464322807f135a191c22581fb0c764df4b4485f1132526b6322807f1196112c0fd863b27be4ef40ad937d03ba5a8440385f1132601f46fe4993855201fc2a7d39b2c52332c2a746458cd619124bdc155115e5a8248cc63b03f64f7c0ad96a10152201a322c07f11961dbc32286250c4e27b418a8e768c8b01fc46586430c8a21044bd83152aaa24624bdc07f0ede567c32288410a360aa40fd8ca7273658a4b538c1e90831dbc03f88cb05521c344d286cf0c4a185c7609629183e30d444b8c328c8b14ac42046438c86191446a889c92331acc2ca48418f6a01fc465870b2e364d8c35886cd2eba238476084491082380a487c6db0a59238ea9784d919691d36114823f03c715cc0f1473b8a4619062908c528a9f530c60f44c38e4220f224cc5d307f1109e61e8c1f15c6360c61b440d9b8630146158c2d184659d457042e5a3324b3c8b08dcb251501fe03f93fb2d424f9c008800f1bc907162d189ae81a749fc9e5903e819745d41288f7280ff01fc154865501c20a9c33580d308e6109c0e28489091e02c424894d11d8226d448782291a3a0b94206849904ae032a24cd0f9226244b4261912e881b493c8e0925909864952172cf851f123e1c2618f62838b109c03f82a9038a2264b50811f136a335464d81f72b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa941f1823d28e63cda73fc40d1cfd3c7e25680db29213c4e317847327f61244206916121f64a2a1a1c34308853c1e0a7842f27e2175c1a04f019dc659441504efb9e26417c81e88f31fe53bce04f809d14593bb6930916304fe417a774c4730c5d3b9e6a48f950f960274ae84ed7891e18ba71fd5ad112915deb648e3f0aee3d62764cbb7149a2a045dd4ebd8ca63b2271fc24f049a3ef22bbc259049a466a2a2c2a5076238fa211c0e314991036206854504aa15da118c07f016a112c22485b91a3a108ca1782310955114616d8773024a19ac228807f0caa2934566809920be3f8c7f98ebd1e2525de03f865517722d745268acd12ee026482f8fe31fe6372c81e4ec981ba0a82760cf7b224645e491c85a713c13af62d38eb10b8e518a701c09d133f380c7838259049a3fda137c29319760aac0e58271133e09ba211c44908464bcc4ea93508197032c90b4cbb852632ea75dce891e6d3ae60e885d30db914fe00c801b0a7e011a75bc3b105465532080c00902013aa615582b501a20a82034c03300d13a96019803d1e413a7e85392172482247c8ee4e03a04a3c241288fec8d5f190471c8e0304ae3f5413e90f68d5324fc16c417b82f6011a2bac6af0aea1aa26dac44d1b69277e4ef942e817f5c7c05f8ee69d3b1d743f14e979566023a74ac2a51a393a369178f7704ae4482745cd4f07813a269d8844a9d0b0bfc901457784a63ef207ac57701e93a0667390669cff48e47bd91230ae253147584e7b989a363a73cc2972cfd39de91882ed224139b6402826090f321e479b4e678322253a5f4c07f14ed21ce01883f500a2171c43788730fd61e441198be900d50ab61e582ac9cc3026474f4e518ee2394272bcc6d119139463b782b4937326e488c4e4da246481417f923a9c9724fc16b4e039e7a3dc413f8f089a0f201425343d18982296a156c3d105570ab415548d39f8e455c4694cd9a7aa12aa626c59318992c667018b1919b2341a723cbbb173a0e445c74dbd9b7a10d2713c6650cda397a706c2ff257d261e4c391309c07389c58c4dfd8bf20ad26f2d27f2b02456255fcabf096a13045574dd7a2aa13948ae4dcd80fe18ba45dcfcb08ee42ba3e8d2b523924aac3e891f0855b01fc15647318e6222ea6e3c9cb18b6308c1d38ae89b7f294c3788ba2997f32fc1504dbda756174a65fccbf2d1136d60b285349b5319b43138e5e88bb107c22e859e9b3b1894391883c9b3712aca1741a3834606640bf47b5936a1ed26c4c1730aa1360e4e58dc31845353e0cf819502fd2afe55f84b71a9d24fe084893e9afb039469a8b75291a2df26b3cb491876178c61c4d3fa9d6164c72b4c75ad0e1a0c086c10d021231d41694d3581ca2dbc2f18c968c3f186c30f4d31948a13045bc4d0f97aa13045294d05a9f65e1a53fc4bd0976296253dca7f098212d453d4cfb96e612d45bc4cdb8aca288a645c3af0746322a66ac3cf0da224aa62fcc5f0c45307e63680f48a9f153c60f4a3f879e28fa655d25720a6060c86a4ca788e6326e2af80d291f313c447c4c8597762e3c49b8acc98db162c2c185fe98bf54249984a1b8646286c18f43f387e63112347c74f0e921a3c4024c59948213045aa4a0194020742629caa5098234da58ccb0f167a0e4458c4c4d8b0a18aa59bcb37158130de1918d7d06312cde5ac8363168928f659b84b7147930d6afc913b098257e2615c8050959309e5e284c1149d309659885e3166530469d581e297ef34e45df85e31a6d2fbe53484b718950fb63b783ec8e97095c3a548d189d22342227c4b3089d008e28f80228e4f0eb43934bc38ebe1c9a5dac1cd280d01561f480548eb307d43ac41bb9a1e06ea5afc5d7264d0e7e30b839e944b029c5124859807a216207bc03501ed22c608f88b08bdb03342f6463d8c7a02d2154c68b0551192e0f6935c895f192c257496f82ee25ba589c1432d2523a63b288e8960b00fca9148e1960a238205bc487016d1a6625c946886f71a2c1bd406180c21a62582c07f0169078e11481e295f317640e8428186ba0a0250fc07f0555286612c973e872b0e5465549e184a24c52162d65b0589277e2558d1c84bf4ff412f42fd85fa0bfc85449cd9a6212dc5524101807a040247ac8f519820d3c6824997932e54fa3c4cbd90f122b4219fc33f04160cea069c0d32556414c23c927e935b26b44e6835310162f1a4e6cb9f06aa33ea4d6cb71101632124cfc58b00324dea331c76f041e198c6c44993a7d615424abcbd72dc62e8a49fc10d02fd1fe608f87f892331dbc383490f8d060e0a473c14519721d4c69f48cb9c1a48520c5d4e903150b0693091331f160b0492648b38d0a1522445ccdb143e507c49f48518ebe4f74b2148418ebe489c2b640d381a64f2c69a482987422d62400ca1903a11ede60187b717f11fd61c58800837706ec420436387360d8a3dacae3187a584c60f47b39d4207ec4a7895726f51cee11f8da904791bce1aa880b18550aa61b782d2854f253c9bd411d8b5e18c2051c53d0aa901fe03f82a9023a2d1c0518b5903f60e2446583a1074e0e445a08ac1168a04bc1e6816d11621eca08ec07f054e0aa4051811d0fea1bcc5fc81fb0712232c616838b075a0f34570816d0e76050c2ae899f10511cee6158bf9185a1a741aa8bef180a2dec11586b922fd1bce03f811d0552) (ReplayFast.packedGroup 6 0xa2c1e08131077a51cc1c48bb5059a32ec5038ec103ce2e349fe8dfb2c391a5e0e7815b277a1a5c3a387210e36583234bc66d0cca02d441e83871b921b5c13588e1005251bc34b844b152a5b1c91542e580e6020c0e78bb5059a056c08a93bd05ca4bac4dd812d025e2e040ac93e70d7239340728b7d12ca2912172c9c1031627742db8e270f510b0673b91d68317270456a8a5b175602640c5949480e7020c0e782cd02b601cc16082e516ae2d3c3578ac1025e06a45ac86b912cd1abe1c488e910ba22144aa8b588583020c0e7815b058204bc35789310e151abe3f6807f016a1aba3f6c15b058204bc35c82cd26fe0564096807303fa05740a092370106073c6268ecf0c5e090c36e84730fda5c1c6be8e3d25a63efc946923b233a2ee45db85e11c7d1fb622585b907c2334a357c15b05820b349bf815900e60ecc0d2812f025a51cc0fe815d246e020c15294b71c660d9cba4844b08190b0603992370106056c9de82c100fe1abc38593c925da0c5470e8df88d5f01fc039838903fa020c166869f0c5e17b4b63845197722b345dd8bb303da4592160c0730106073c0ad82c105cb1c2c18a893085830b940fe8083039e2ed40ad82c108960e0e024856285830b040398389059a3b22172c2c1016a01cc1c481fd02ba05049bf8083176a0b340ad93bd05b6201c0ac862f05ca0e0c2dc84811d2d0e0e2258ec885cb18bc041848f1e250b060ad807328e607f40ae8141176a073c9bf923701060b34152823d05820b942b181590092112c4bb42e583fa056c0398bb5039e040c35f42c1a46e07f40ae8141054a08f432a80b502b601cca39937f01060b3409883b102b252dc160845106ce5d2422542c18176123c248847305c901ce0ad8bb5039e07f4081923701060b349de8de90e3e0f8c39e8c4d00e604b409787a927ce0b548ea838301ca2d045be8b6b07322772039c71f03fa313431783e30e7a37a408f815d0282056c5da81cf02064dfc91b8083059a4ef40398b5716a2148459b838510f20abc2f68b4880e707f40ae8141246e1c7c7678243189a18bc6f4811f02b62ed40e7810326fe020c1668073055e03842f696c7086a1abca438d9f05aa47545be8ac5075e0b02357c2cd0106047c31785ed2d8e0384239815d0282056c16d8131100e4f9cb8387a901521fb41608bb91df609fc740407383fa05740a092370e3e3b3c1218c4d07c61d0439e8de9023e056c5da81cf02064dfc04193bd054221e455986af13b20b642db85b92a020c6c22580731a6a3bb2481cb8717460d145ba45ed82b617b4481844a93e70c5435c4903809220c2357cbb502b61abc04081fb1ac9208e350940488870a946358773004e315413896691401077eb738db08107242c3358083039e056c22193df272e010448696f704c2077cbb84083810619ac4858bb51046110a31dd6212c4609ec8d144438b5e073c5da82b5055e07f491b815d03be2acc0a0977125de0a82041cecd010618ec9ef814512062aec22140838cd6242c05a81cf056a3b5c0418ecc921b069408f88ae91ef2f0428e8bbe90f308341358383100e0b52384cb4716aa2904560949916b1073e0e781dd02b91abe1068041010255743e481e48aef2d5c5a18349168115861f08c5503a110365dc8b8306922dba1a1ced114b50b36166834302b64ef42b082ab081a1c2c9e493991e6e0a4c2bb89d70c820e14b5e457782b64bac0fa812f02ba3b6cafb4561859a0ab40ad93bd03fa48dc3b8840d0e164f249cc85611e6d10361a18ecc859b056c6ff8709081a21e4155857705260d0c9de86af02864bac6e782cd136a1902357c709081a0d0c16693bd055a21e42bb86af00fe239e76787b28d5f239c9de815b055a0d0c3848879055615dc14c840d25e623dc1499509197a1abc71c8e8d13ae3ebc3748d1891cf4ef40ad82ad06861c2443c82ab0aee0a6420688f7051a0104473807f0f6627cc054958e91cf21e42bb92f30e121034155829b051a0d0c15a80bb0cda189431388e7199d202e4058cf506aa320a47bc9bb199d15de384834302b615dc79b9487061604bc188940b059a332c4da96e890f31c240ad81fd246e05740a08f3910f23b3cafb4879a6fe1c241a18ccf0aed1c261a189788bef4c0c22543438bee0d0c15693bd0e121ecc2ed84488e1321e415585f705360d0c15a82318cda08c2379cf3f1e1117de1a18eba8be7202c3798bf8888f302c1a58c2286870d0c2e893bd055a1ecc43c8dfd121a0d0e43c83430c761c221a1c87902b60aac14682ad11ee17e415a93df03f6034409f834300925a84014844701523aa49819770868721e414688f70bf20ad415580d10bee17cc78093df028a07ec1a185ed1ac923de43c815b05560ab447b85b30cd60ad4b2a93df03f60344b5084471d5123de47b88fe8e1319ac15a40838bee07f40ae8141246e4bbc2f985f90ee237a409f81db26fe056c2238d65034a39b415780830d961c2418a92d69cdb069409f81db05424b5c18a977090f33a240ad8e6d1dee21e2736c15b03fa05747a380491d1217dc2fc828d26de2acc55d83668107020c73696649e8f3a242fb81fd02ba050491b92ef0bf20a343b881db055a077c55997710e120a8446486cb055e185c736806108853cfe81282571fa9303e1aa8347181d3a264858e8910f348dc43c4f398ee6)) (q (ReplayFast.packedGroup 6 0x245607196d08f5707f41e5895f27f2210c23996cd01963a7c2d283fd000320843d58c430b4a2b240008f2116363de2000c5a504a224540009076924f2e7c5e48263159d20467cb824d23190c2e5c289ad0616502c4a089990abe2c649dd888a8fbb29045608b591c8e2cfa3edc9c11c06271a166c2cd1696502c74c8ab11e6d0f561d394aa837307c40dc4287a956279a13bca6114de0e9c517421984322d22136cb85135a09dc5c841e780fe02ec24486271cc619b4332866b16d6024405a80230a363a040f381cd03fa5d9450f897705160a844e0825b04da0a1c3ee87db10c620441ea8b8d0c962b2a1eac07f0caa28041ea89269d030ab4011807f0176122460780911b5e4fe44af88432eca39fe336866500fe36a4621888b14a62b445ec945f179539f615689e49cef2e745dd8a4d16924d9c5d84e6d95965474a128ba69cc701fc63d4e4dab6e1542724c1450f4d391e061946a86a72d1c5ab8353168100f601e80331e4538fe36c91d89c730c8c18f83b510d938ce6d996929c4f0ef41838cb49c33470c8e391cc9bfb04bc45f4dfb8f924fb249dc085127537e6155895992b20a82607c0132bad079656488f481b303640f245778aee303c072834f17e9373e06b87e69b6702cc05587c8950b2adc1a78a849b5f05446d2c757132135f665a8623293d27a61568d7c91f727a49e744cda062133203ec07f016a087cbaf94cd13de01f447d48d18dd6168c46840b9808602e26d1d0291fde40dc4798f0a936b38645a4454f936a153a4f4c9e91cf92b262b48b5a94932b2404c8a488ad33c94126918e88fb12f40f8856910ba218441b863308fa1abc43d844d01821f326c3d3e916b535f63b786f90411359679b82ab067a0a2c42845bf8ea216fa414c8f7067b0cf45a08829168d34668098ff520c202548314cfd99fa12f452e4cfd897a290a3bccbbb0e522e3a002c2db0dbe1acc1898f371cfe0aac209828b19be11cc3bc911b21d6001489349e793ce2a3267ac07f0abe2f044658f37133e51cc504809f187d33b63e68d0701b610d2549ca93096e3402667c75f244e4d7265dd7850aa92f064658bc0993728bc25b8ae698273bcc5678099149d302e571839b18251c063808022829b05346054c2383e24d72610cced08a109b6a68826d2e45302e06d968c981355746d98ede940f281c4b24bc180fe19544b28a07149d2e8e239863108e6185c64d4b9197922b3c1b18b90828f076c0a34955a4b2490c2d2895496db3d3c12c824d22dd290e5218a49145a09748a540b9817200647244b6ba7f63cda503cb6b16da281a5c1c66d18aa174c7314b6d81c63dcc76e8f50940f3c2480c8033140e3fb25b5cf7f01c640925b3c4b71699281e2e38a0696c309741b18b669587155c3a8831c940f40944d9901893c3485491e8f7d13c245ea500d22f241e45dc7bb89e18b4a2782428d20923fa1694428433d867a2eb41ce8b7c90f3485491e8f7d10f245ea42cd215247e429442c91da93bb2b0c12e8ac892ef29045a68ac128be2d624b3c573001a3a4476e8da292cb5b34917920f22ee3b7480f4469aa163cbc234477f8efe30824aad2591f12490c71f918291ef48247b891fd22e621e60198ed890a348247b889e122e520c65a78bd91746294c9b38bca867b0eac1d28b6c84db09b451f86d906f20cf2405d6a7168d1fb66e18ba28eeb0f8c15547298e2a214238dd20f21f64482384d21521f64492266d029206e3fbc2668f0a80cb075403246d7a7c6179a185cb85135a0c2ca0546af90f6539c0618b608d2f3e041818f208bdb1a1426a45458a8a0be41718f3a8a8b3dbc16f8f4c88a30c6caa88322882b202c5ce8b6f06a62ee21e2cbaf173a293472386f086c3361cbc7434d845e5bba172c2d70e610b366238b4b069e3022118c35b06c2086a04fc231013e027451d4231965a02645524219949a026456641f3854a15149aa41cf83c60a9a0c5c5f51e0d020e156891c80e70314a6c4023a77a056c08a82cd010601cc011870b0d22073c08f818b168e1db40f98b5904622b0410c83a7242259241e28b5325da5e145a2421995822d1c0f9876d023e4f245ac8709078a26945a286190709073e9e4870b062a1ca410c418b831601fc04180230e1616dc8508073039e4ef47678ab30f663aa20c5c08300461c2c0ad80b503160c5410c418b816a020c011815b031608c609782198e16363c6ed89a51899062e05a808300461c2c0ad939900e6062c15a89a50c4a186405d8cfc8317020c011815b00e60b3405a82b5134a358431286170d9e02eca37855f01a623da011c07301060b340ad818b168e2d5c01180e127be050c0a28b4316a20d3429082191ef648e420a8daf2245008e166818b148208c4166818b16ae01cc5a381cf176a056c9de89bb025e2d445a78023168108c60c582cd16ae01cc5a38ac1169e23a4433881529162d620c5c0730106073c166818b00fe4f7c0fd8c4d0d3e3b3c31787750286051436e85ed02b23694669418b80e6073c5da82cd02b64ef405a82e528e6062c97581f5137604b409781a5170220c40ac83bb055609ac719418b85ca01cc04182cd02b604549de83c10316275c1de813102520c1c15a82ab0d2e05641188143281609bc6e742318caa020c039866505560e245da82cd0d5e0a8411884508d5f01cc041815b0556) (q (ReplayFast.packedGroup 6 0x2e9cb18964684bf07d4b5f812d025e01fc05a83cb0e3e24140c88445008e373c21b405d819607d4096812f0cd601fc05a86270c4a38fc2228b8107961c7c48281a500ba097c24941ab817219ac065812f290e008c0a88f37025a049c03081f503562f0435c807f0d7e573c4d38c6b1be630720d5c0cb03ea19ac05c812f290e008c79b806100fe02d432a8473088a06ac0c881a512ce124c4f2804704bf021c3f341ab8cd6032c05c812f290e3cdc32a8c6b105102e605c80cb01df07d4b5c40b980fe02d406593ed03ea01849fc81af1b66379c3358b6b027e55544af884326424fa407780b9276a222c5c38bd706922dd2077c0cb03ea4fe49f6813f00fe02d403081af1b66379c990817d01724ed416a88588173555406581f527f2257c42193ed027e01fc05a8061035e36cc6f3959f0cd605049908c9905b2257c03f84452cfa3b0cbb280b91b720c7a039cc3319e2343454c8d2300e6344a030c0cb0cd60b34030812f0352521c0d386b91e6e008c60e833d01de0c2c1554061859a032c0fa93210356332c06593ed028255540fa895f264219ac22280611bce567c2aa8b5f2cfa384cbb240618cd611140ad80cb27da0504aaa81f512be146c990807f0aa6124424288bf2eca0e24b3e80610b1a20f46ce87112a1e29cc0f893fd1c02331468441ab819607d4b5c80cb03ea4c849f69555059a19ac222834d035622fc1dd825f1bce15545af84c284bf032c166834d035622fc1c4815b0d724fb409f955503ea4fe44af88430a3619ac03f865508e6154c242896509ae5d945ad825e8357032c33586550356087c6b2434d81964fb40a0955503ea4fe44af88430cd61114761813f26420d346f38e6916be19b471c85bb13b50d3606581f500fe55549fc895f108619ac22293ed02823b0c1a6950f0aa61214bb2866d1ce24eacb3e434d8356124461b959f01710c2e093812d03260f244f242cd819607d403f80b507961c7c3b98125004e06a40d5819912be4fb474c8843088651440268367090a185c6f3959f0dba230a154c8f512ad09b60bc9785059237da117c4b7164107ce81290191e123fb42d2803300a2171c36b41e7a8a23cda0f2c5bb28a218c430c8958819707940658665055a008c15581e707820ef44ac89fb1da60a541b589e50b6e16ec18f41e78046146c0f282ab03e6032cacf866503ce19ac03f822f055209b416683c513321052166c14f088a157c4a0938b01a60a84755952f27a90aa679b85f10b762e8c185422f970a0d343ed85f10abe15a481a41f383ca19ac06582ab051619542af89e083cb07cc0658de7054a1c7c0f3866b00fe0794a0591d91d320414183836d28e6157c79b822f18261f74166422f826a4d14008976d1e2a40fc8308ff501a623ca0f2c1f30046146c0658de7054a1c7c1e5866d0cca079c335807f045e079460986c70aed0796065871f0cca008c28d81f300fe19ac0f3866d0796379c1178a470a4e111475c959f0dba08240fe82a51706157c0f287ab13ce0aa468c47ab8abe257c1fd888b08fa2efa117cf37133e16ec47d8cdf088a149c75c41f38196079c33581f30abe2f020f9c71f1e6e38a467a417b9b7a006400d817a83cb29043d583b11401032e03f80b50c4e189471f822f03e6332c11781f3019601fc05a86270c4a38fc0f28569869a0d0c04c8aca83cb19ac225851b03e607941178389019601fc05a86270c4a38fc155834d06862b2c5c6945f0ebe4ff45d0947f1cd908be065807f016a189c3128e3f0ad1079606581f300fe02d431386251c7e11cc0f3866b045e0792144d42515120d8c54942779f1e3d4c76e8f82845f0d341a18acb138202646d141e580fe195450388f7138e09da065c1f300fe02d431386251c7e19b433281e70cd63cdc156899f055637fc9f394510022004c16d89591c8608bc1828e2906e620040008c4303c90006b6680cb1d3e3b840008efc845f19ac79b93e7002637fc01181e7133e0ab40f9807f016a189c3128e3f0cda1994144822f197a17c44e38527122a36a46218f2511e90a263358f3728a219943368dff055a2b0c9f3801303e60aac14580230caa214428d86650f6a149c6d48d871b0507ce03f80b50c4e189471f871f054a008c1c4851b03e615a414486c70aee28040f8809914862b541a48ac68d8f0e2403f83b1166e29243d5809915aa2b5c568871511690a2603f80b50c4e189471f81f30ad2008c28d871f07120a941e5866503ce19ac5238527088a1b1c6d4841117060844a288305076225dc59b89dd16c20a245ca8b7f16d21f62523cbbb159a10341d88363171d1b1e03f80b50c4e189471f81f30ad2008c28d871f071207f415283cb08e619940f3866b0caa149c2228da917061b1c4f38a0103e2290c71e8fe9208241946e58ff8948703945be962d2c39280652d8a47069229124f3c38907620c1c59b897713ba07b45b08b9b173245945c949779ff640347f5809520151eae5218a5c8d8f01fc05a93f9009a055409f83670f921214a408e7e8ad311cc0f3866b00fe19545038a5b14ba28b452381ed0d8e345452941f38046146c0fe82a50e3e0f2c03f80b50c4e189471f866d0cca079c3358f37133e37fc9f3945103e60c1471493f912be004c01582db0762210c3d58b6d188615a4542897701322c3c12e8af692ef2ba462d8363182d) (ReplayFast.packedGroup 6 0x1a4683990748d131cdca26468794621304580456783da15ba223c44709764b722b1c8f10acd037e9a5856301be04d2321cd9b088918861fd8e5c8ae708a42b9858d2a661e9a2f9cd390a4234ca2f8c4a9094e036cb6f45bf845208f42b98e67269515a652684c1176d143e55f869d155913e6250844489bf29fc61344cd8eca1d7c3b48d5a8987035c45c447d80b612b2223d2df1a21110e49f886c885b12d451c4427898229da0ced1ed08f240520c9c19d032605fa1cbc3ad072d105679280d50f02463a0a4c08f0291103694092b709ca4b121f6d2f3048228fa1f2c68b2a150f1632c85ab0b4e4a4a1cbd1392d5649221bfcc1126f50d4e9d7836704ae0d4a1bcc68527d50d9e8b4915f227d0d4e96a928f09ca4b220c3c18724cd0d3648d83e52522137c96542cd8bc6196a144d2b52586139493f4277ab2208fc5bd837b03c509ae01c8fde84bf185c4b5410d821a0b52104d50925e63af20f3c9871c1a4574180907083bb3c1412c8fe6833708dc0cd41d98be60d4a0cdc1430eb24fb20b8c7e727d9034e0cd89a6819716042c5858d0996361202ec25304b2459a002c397075e3392000c66500ba19ac011852b0a36032c00280010ede384403f80d30e0e1b2c36688e128a23cdc5268baf097a05c2069cd8f01a61d4479b83cb1b5905c65c78bb317760e545b740d38b7e4e64aaa40cb879a01743b780cb02e2009c02e866b004614ac00280011c225144069417180ba19ac011852b0a3600143b7807f07820a94332893128a21c1c79b86cb0d9a23845d788fb08fa293206ad247250e437427290c2819701746f4866b004614ac1e6800500021dbc70880cb1bce363c44e89d102e2186431885bb01a73cdc6d640cb80ba19ac1e6800500fb1dbc03f80b5084d0016002805d0ede19ac03f80b50c86384403e80cb077a5a4c0ee813f10da008c2948c4303b604bc29580d30e0e274418f86cb0d9a143c2dd88e113de12b430b8a9500e639642aa888a81a75a4c0ee812f004601fc05a86f90d6227a46ce8db31ad9032e03e8389000a017433580230a56146c065876f00fe0a94b908b3701a60c5438386cb0d9a23845c88cfd0ef1034e02e97210796001433580230a5614a428d80cb00fe02d4321876f1c22566409f886d01a61c1c18f86cb0d9a16ec0f388e117462e42069c05d2e420014011852b0a36032c06a407d80ba37a4002866b004614ac294851b019601fc05a864300021dbc708807d02a60544094812f01aa553c3838da510da1b2c366831b11c216ec2af86310c2e034c676877f152a255206ac691190901f602e8de9000a19ac011852b0a52146c065807f016a190c000876f1c22555456180d50e0e0c8c18e86cd0b76136443688e113de04fc6b9861727da2e8c676877f00f90356335805d00fe02d432195550ede2b0c4af8de9000a008c29585290a36032c00086f9041211cc4708d9d07e2510c9f8843127da006ca668c432d7a01f603f8655099a255413b899501c60a2451a4005800a0ed402e81e50cd6008c29480cb00fe02d4321876f00fa1c1c4e886cb0d9a238405d855f03b24faca9780d483b30ed49fc81d90b763b4c5f641d9a87a37e203ec07f016a190c0f283cd0046104c1b98959143d0016335805d000a1dbc03e87070d961b3447080230a5204bc2af88c500fe054c0a883cd1b4a079406580b50c86035628d89270556329c4ac826b2ed901f603f805d0cd6008c002815302a204bc1e68da503ca02d4321876f0b6e1be4495921303b218c42ac866b00ba01fc05a864307e2124c50f80d508e210b440340058cd601743b7807f016a4fe4002870713a20c8c36683850b7618644f7400580ba19ac011852900fe02d432183cd08261dbc37c92130d1224ac2db93f903ca097c186837f00fa001445f407d8cd6017403f80b50c86008c29585290196000403e89b50432133212fc31905560de44ac41e5876237a20d5c62106f213e443640cb8cd63cdc02e807f016a190c5b58dff27ce004406581ab03ea543c7218df88357032c02e866b004614a4156807f016a190c3b78f3727ce004c6218b6b133e37fc2dd80011c2206ac4f68ac90c4a027c22341ab8196017433580230a520ab403f80b50c861dbc79b93e70026310c6ff895f0b7614ac0008e110df20c4c49585f10c6227bc1f88dab288615640d588111942093c12c8f5a8357272c22340cb8cd62dac4cf8f370b760174011852b0ede01fc05a8de92e4238a44f6862511f5001605a8a111c664cd2000c07f055a017433580230a56146c06580010ede02d432a81ab1e6e51446ff85bb0cca0aac0f2862513da0014b7488bf0f69032e33580cb16d600040d541f3802e15420f3c5bb00fe02ec312807c8357008c5ce851b1b85032e46b805c800319ac02e876f079637a415286650046146c294852b019606ac79b899f03ce37fc9f38e2905b60c140098000835701746f482a50cca01fc011851b0a56032c3358655149a2d240f9809d140d032e335807f0caa02445b584eb149a11f443c40b98cce0fb2030ce3d1622039202ec0cb0cd6018405c812f024e521c35c8f3700ba348491f840d082a502c8ec8773004e1a1a02ec66b019602e409794870046146c79b86b9024e01840fa807f2d7e06ac02e8de72b3e4fa412f8b81067a26b4a0582d71b7e4ff4a978bad174a)))) (q (q (ReplayFast.packedGroup 6 0x1fc31dc1b319cd0e1608f8384836716bc37d870319a503460fd80f101a20334a5481fb01e2034406780cd2d42504c9ca9383113201fc15588230aee0cec2dc8049036625043d9433b9d9e59f20d9d6a1282637fc79b85270a5607ec07880cf019a10e4ac2804912820cec0d945778c7a201a0d9c1fb01e20334b509413019e25046ff939500fe1ae42bb81b30c7633ea411d6a1282637fc0fd93952706226428d807f0fda239c79b47ed959a2edc5d881ed28b11ece0fd8b7b0f66162c19f4577969e2b045ab8b51168243a42bb81ed10450aa615487ec94070dc41de417582a2083408189e502ea23ba500c5b713af0ab437f86f919a5017602e8e5a8a8f2d645a78ac116a2513c5a9446f8a8e11ba1f7c351068e301206ac3ef01a910562db89d71cf60ef4767869f27f207261848d5e81ab463c5ad8f2501aa01bc3c587930fd621d420a82f5064e07224ffd5f100ce44fa4fec36700ce4eba4fcc19727fa2fe20f3c089127e0ddc50141bb85fa32ac0f38ada832f06ec0cb49ab93562d02489cd630c5d227e9fc83cb03f601fc1518b7b1e6e227c4898d6293eb260c6d84971806654c403447b7806656c20cbc1970f6d00164b8800516520e64585485190a247624b8cc0b18791a964b886a4913f227c5d749ef85f6391244fcb5d159a227c5db4695851a1a524f5cf2905423af4b4049e98e8e1cf467049e78b723b8a44fc639113d044e0ed8113098501962a880651b1114fe29f843693c3175c21b49dd8ebe15ba4edcdd114dd1a4687d8a2106ce4fac34841979916065a4c2cfdf20ae0c0c7e6477f8efe2612069c0bb0082034a4eac2ad19a5272e52284b716e5271e65284b714f926e625b8bd0923b0ab4336891c90030ab4400415782ae44f21f7cf2507de03524d6c3af1c0126ae5a28b59168631245ab49a9957e1a6c4934149934a38fa038c14900e1269e11f85d527562be2258c4b1097a2a9a4d2c3531b0926864488918933f3c8c85b825720d9264e7728322930f093c8ad49839d1a260c7d982551e89260e12c825322b5017602e8fc104aa3d224bbc48503e615624b5c66b134925a62228d1d0001259e85b906d21063c8c7e585a70d6125963c88e1692c3169cb4585e892b31fec1ac47f1a5363ec48ac87f12581255e17984cb23a9133e21c84ce86171d7418542f5849e0bd2234d33108d1234e28d88d2872701fc316416b89b205aa1c5c3930715255605595068c3b0ecca65429f8c3a0a7a4a1c08b1305250610789a0924308344ff491b816a01fc4fa48c9816a01fc4f54781816a01fc5094753816a01fc490428187120a0226dc3cd13f905a6105816887cb005c4c943a98e8e136a1cbd5551aa10d4e10789d4831f01040c7430b8972538a17fc3cb14190b3e3a98bd282d7043c16740d982d618bc24482af09560ab424784911d9e339c06c94cd2cf9036605a8db3015659f406c93f482d718bc0b585b9091610e421f840509024f9cb2e84a715660bfc436891485ff06cc746805d1f6106ce9168fb125864b0494d905322b200b437585ab27c905ae15782b503fa0f8c767874102d651446ff89d912b23a840aa416b856a339c6268ecf055e0a2c0fe83cb0a4e18bc05a816b03660c2c14a829307f63cdc17f8c591a1e0d4c464430b892607f41f187410796149c23980b5088a1d549c5845b08be082421087e51d32201c436830b07ca37921a9c91b06cd0c2e1cb864106a60ea457441b3816a18bc15a82af1d9e339c0b581fd07c61d0439e8c4d0796149c2428559095606cc14a83fb293e27e42a841b38a4e1d54222416b83fa0f8c3a083cb0a4e22fc185812d024e11140b587810ea905aea6581b302d6390a1cbcb5915820e5c5ab49279a86130450547818ca61a063c086c6828f051c3404925a71a190a48dc27f12951e062108780922b58646274905892610e425348f7a4fe43ec8ac486d90da25846d3414983a6076c0a4442d947a13042168a3c91eb3c4412b905491e33cdc61a43a987520eb462d48d79352405a464d0351f1a49148c28ee724c90e4e1ce8393075633721cbc69d072d230e30b88c887cb2ffc2608a5e85a30414aef83e505a11cae5708aef0e5628ba04dc09b14d1167604d8b4a835706ac0e843f387e612f425d8a6a8603037415842fd85fa0c042ce429f853e58da45cc29d056121b64928da6860309fc13c900285fb3f7c87e827d22610bd6375894285e70bf443682f3135641b2179c2f505e641d217ec9b905fa44a4180906a916722cc9c482f505f244c2322c6451e6d21e691588792579138612684e091674e24742912090f31bb437792c4870b28741c2486d85ee0bc417c90b890b3351c94048518e9e254a414c357069e2a0a408d0d108ee3f3a3f3c93f05a11f7678884171f591d569c5942f054107860f087550f991f6e20f864f094d023e0b5808e8fb316344b488b285ff4b0c8ac919324ae4b047d885a305fe24ba3dac7cd0952193c21a47ab8d1a04443d54427884e325a2f8c4ab1a3a17c23d5c4c30f4f20143e646598cb200d401d8fde8cb341c401b8fcc8a934b0c95a84e921a908ee87092d109d24b1a0b9c5490a9608ec0b943c5878a19648a185a322811006922840122691e0626184ac8eff0f3416847798ab2124a36bc17303e51b1e01484c317b91ac607187c0879f0f3c2ab93d70f99) (q (ReplayFast.packedGroup 6 0x35c0ef800d15de13040f0c005145d077e0ef848115c9035e13084ab094e28bc20881f109822b8c577841d001a2bac21c8ae90a3a2bcc9ae885f109e527456e92370555003603f8c9b03be008c571852b15e2149c57586c50eca2ba428d87a10c8e01fc51781f115ca236cb7e885f10b6213c4298af30d3609143e695570fb607840ea81cd03b6035c208821302aa13ec27f81151322201c262813b09ea124c35c800d12ed0916226845b15da1c4c299421395d6104403f8a2f03e2236c29096fd10be219c4278815293a2fac56e8ae10ee61894313814883f7116c2498c7f0fb6100c00b41f7800a07f40fd8aef0ee62bcc0fb83e283f700140f38af283ef1d941c48a2f03e2077c2b6885d110a07dc56d93d30e6a2b041aa8d1515d107de51781f107120ec456f87152d2a2ba20f3c1e7145e1d7c0ef81f10ada218443e8ac1059a37a457841e783be001451781f10712515439b967a83bf12ec25e8aef00fe28ba0c2c7692c2d05d618392fe82e300dc9704085806238c2027c20d0f92084a006c5830b42054c0a88005016a0fdc0068127025a013c0ef8213003202143ac8174809f0fdc006812f024e1684a4381fb2d56013c0b8400d8b4200340a98151000a36940f3803907fa20843e3818525c207da0c2c5a1030a07de2dd81fa801b0034ba18d92830b16842c1827b04fe077c12289fb2ab206120b8c5a102a6054400280b502e209cc0fb81fa84e709ec13c81e7034a3a9c3ab404f8b0616840a8800f009e00649a581fb0426077c13d827903ce0694122cf912e864922109c27504e60f2448441fba2865d0c7a641f7825e04b498041e79e325d0c82041dfa38a5d0c7b44185a86a27920aeca9f01322c9a0a6c60d0a62134c984845882830bbcae04113852609bc9aa40f19c4611f412240d59872130453140cf83aa044a066cfb7082e3c5205ececf15660e12058c369229102b676785b90d3e2acc6af40a9ad4e2b82053d573185902062e38234800b0ab400281fb019a02b4040812f0299020600280cd01aa02a405380ad00fe020441640a9819a0354002807f0162047c0d280a902b502c600280cd014e02c405681fb115e05c441680bd019e063a066c0d500fe395c06a800503f65a8444c855d02ba00140fd80f1019a5a8403f852b077205c206ac00501aa06140978140830b035400281fb030a02b40a0814d824e05320a0cb090281061606a800503f603c4b5080cd019e2c240b840d5800a07ec06a852b02b604bc0968127029a14ac46340d5800a07ec06a812f025a049c0c2814d921a05320c2c1fb272a03c44b18bb5051a1a544678213120e1d4c49189170d420d2425a923081ab00140fd80e102b6257c0aa814103ee03c44588015041616241078a25263603541db82aa829b063c35f87f8828300140fd897a820735a41504005800a008a07ad1f1245a0b743e840eda136488c274921c8117022c23787b081a331e41a88347198102be2c09652810316442c485fe808333641044029ac625734601400583f6034407680052aba061470289e5010239e413780af005238440f380411d6e280a057c18501a20014aae80ed03f638144f293fb00fe5c8c4fd83770f520c6a020d3fb063500a6aae86f90dfe104c1be8c08800b034407681fb00fe00142d780290082054415681030eae22849d3852b0bfd00a600280d100fe00a407a852b183d00a603f8d63005202a629583b8805307ec03f80a9015e358c75685910bfd001606893fb01a22aec07681fb00fe038415680050a56149c014811f02820a8c1f186450e82283c3178c4d0f52053423980a9015e0fec1e282ff020615dc34082db009e23dc4ff93af1c5d050601480050a4e14ac15680d1157603b428d81fb00fe0aac0a080411c12040cb7b8491124a3cdc75488510e9231343d483fb2c1e151c15489c1030d00a60028527055a034455d80ed0122146c0fd807f01c20e2401482a30c8a0614020815105fe382418a875705b60ec424883c50aee31342b9804f07f627f20c2c0d1029b01fc317869f1ac500a61c480050a4e14ac15680d1157603b4048851b03f601fc07082ab082a05041e0828b078a01040a88e0902062794ba382db004a1d5c239849102c224940148f37009e1e24626869113fe3e5a002c51b00fe05340028529140222746f48ea91e52153c0ef4005829a03443d980412dee18f4076851b03f601fc296818505460f8c3a08ecf0f9a1fb479b8641047e587c0024185855612ac3f689830c8238dc67783a31d69053615680d101da1ecc4f2816103f605443ab80412dee045431e80910a360c54183814d0a5222744e894270f9a061415185770ee21d0c3a69682830b1f341c4807f0309053631e87b3060e0ab406880ed13ca05840fd81510eae040c048851b00fe14b49a88823054615dc1f083a91e6e05343f64823860e4d441c4811500fe0aac1048185830a27d23d9c63d01a207ec03f96b914020c7c10789128c7b0ab406880ed0a3607ec03f8e0526425ae4500889f07820bcc31e45738f122e4c0b18ad081ab149c2cd88cf04260fec06a4141888a07ec990815502820aac9798cbe875334742ea874d0ae60ea20efc64103bd06166778eb503d606143d7880d29291c7692192591f12460c479920283bf01fc070871d03bd18f657d8bfb284a320a068c0d12706) (ReplayFast.packedGroup 6 0x47a42d99567263610fc008801323ee138c8fc8d3f23e90996042917100a2040488b824923e6424cba291f908f614ec6b79014824302148b880510202445c12491f3024247a423a9744824302148b880510202445c124909523e6165c8f58d7f139220aa00ad09523e602148b88101222e099400a91ed1ede092402882dd23d216cc21d8121267240540718477055209ec77591a4824310ec2d991ed0242374c80a412188e616cc042917100a2040488b824923e6038c154827b234a19ac55940159ede005416e848123d100561328e751ede0b748f485b30876102c00a812085bb02148b8810105d2445a154c03b1a822622132c66b04ca47a415491eb1ede47cc042917100b2425438c878b263235fc29c91ec855302148b88101222e09247b742658202445c84a803b010a45c42d683ff10421f1c8ef82471ba9052e029973c810b02148fd85d102960a6c73a802311fe23f43358932810b052c14991a50202445c7b7825705fe008c8ef808504f640541329095063e0bdc16e800502fa0f048f982a51a61099673a81a5040b054c154408582960a4c8d28101222e3dbc12b82ff0046477c2d3828b1ce62a8c3de87c50f7e1f3c40f930d112647b45a4836916820c7cba39015040a09942bc860f0c1625842f387630dca021430291eb1dfa0dda1b4cf6f02960a4c8d2828b0202445c55187bd0f9e224c8f687bf261a1f143c891df04ae169c73982f7212a5d1c80a820504ca15e4307860b0bd2179c3b186e52eb2181217fc101222e479418d91d504f22d02159c5a704ae22f455140858b4e095c029808482973dbc0a591fb0202445c68e91eb05662a8c6ec87bf01c20bfa159c2ab0566405408091171cea09fc13d836923ca46941b8837307be0f840e742ffa61a0bfa1bbc43923d10da6080911704f652dc8d242ff829647ec080911704ae169c68e91eb137e0aba159c2b305df001439282aa85bb040488b803b0b4e095c758811b12ca1f12166c005024e303a159d1df029647ec08091171ede169c73a8d1d0556008c8f583df00a637bc84a81a5055300146d7423f800a0aba0a5c5d1047e19ac47f893302960aaa102c07700ea08148f6427380fe2902080c10128a108164a891a4833b4ec4000410182024fec80a411789d612446e6410185b6477c15491a5056609f48f288571ede0404335827323e647ec12c806f0f2620848fc8e9b23d211eca9a41019ede00d4a398075040a02442dd93b123d20f9c8fc8ec723e606740718101212613b48fb82cd00d21e2c3c787770f2e045c05042cd80a601448f591710a06277a080c10112e10ace15982a9234a16ec9f38f6f0056001403a862b0c5e181c23982af051609948f987d301c655ba159c07f23be19ac7b791fb04e6096452042a98b7609bc9d8828d80022aca139c0e323e508d62e3882b26321e1c3e3886f046a086c1a483f484c31c541cd951a848b0004159415f894e1f3421c815e81eb03d492b40d181a2240a115c05104920212109c0b50026006c6b9873283ef323c6418a77089e32520f3c507093107864a982ae83bf1dbc2fc80d68137026c61f413384f646c2091c1330099040e0ea816d0205039e0b29414801b003457440a98caa029600282b4801b001451780a5001a130457740a5800a28bc0f880a50a36148c28e8af115d62b8c36782bb028a4dd42088ae7018a2bccb4786372e362bba052c005145e07c40528aef15e6277442f885b0fe64e1405480e7000a28bc56c8add158208ac44d8ae715c61e8411e91910a4e14ac5758af1069e549a073c0a515de039c1528ae081cf02a456e8005145e07c457989dd10ce20544328ac08153001451781f115e6277443388150246077c57886d101ce02a20efc12315c2001451781f115e62774433881517d62b02091c005145e07c457989dd10c218cc0528aef03fa1dcc1f182a515820e2456c80c301d2008c57185270a562bac5748af10d8a1a6c9898259142902960528af1000a28bc0f8960b10c221f41668ac0814b001451781f12c16219c40a865502462b740528ae11c821caa052c005145e07c4b05885b10ce20540918add10ba221442f884f15e602943678aeb0b0e13140f08adf0e2a077a0f0c00503ce2b946f48389107228bc0f28adb03c21c4c576949f089a116c34c8ae6814b2bcc6f483890ee20f2c0028a2f03e2582c42d8867102a048c56e885d110a217c42780a503a21c440ef81e515b607865e18ae883bf001457981e715ca1dc46f481fd078e214c3b48adf077e1eec57586c9293a21a420886390c6e2b645739323089a116c9ec8aec82471da40528143284e1b4409181fd1bd21dc42b28a33077e0c1c9904123800a28bc57096eb01cf2b840028a2f15e6065c314818915bd003603f80a5001a326a06bc7070d961b3447040a595c61d3c06b8aef014a230457840a58246001464d8ae7014a28ba06bc65503be048c5738005145e12e4052c0c503e2035c05280e683bf2bbc0ef8af10e821d3c295870c83bf001451785df0c6a197a091c6470ca61c3c0f040a583be07c406b9361018a1d9431a8ea3093a216c41c849f0822014c751885f109e01dc016874f11ba2364b3c8aeb15d21b1409180a509921e52091c1f715c2048c56041df8a462ba206bc0c50c6a1d3c3ce86331072218424f8ea308221484b3c8aea801b))) (q (ReplayFast.packedGroup 6 0x4fec83a806b0b4e387c845824102e2179c43a87c715463ac413c90b904962aec222424b85b619ac8738f3527f641d40358de30bb6018c68e92f31b760a941998e8a82e319ac8738f3527f641d4035866d0cca170c2e290cd1a3a4bcc0b8848f0c4e1224109864284834fec83a8b4904f242e411ac11721c9032606490750cd6439c32a90d9046a41fc2e389b12762431211acf3521b2038c33590e7019241d403f86550226108c52093b128a2422c862844505b609f42d28efd136211ecae992f3217220642bd8009064a357442b40c98cd6439c79a865500d643640718dc1019243320b8c07f11d602ec0b895dd21c905c679a82932116084485c827902e2439c12b832305e62d020b8c28b004a066c97740c982e2032487341719bc619ac499938d048223f401140c982e2032412a90a882e309ecbb0908a8193169c0b887c50f32207c77e90c504661204064423381224344408898901c63cd2064c5b90416337c30b85390cda0fb202cc24b0b4e016411a8d7e810b4fec7e7406ba0fe436403580c9218a2aec06490c50b4e00c47e7881101c626bc32a853880d700c486c907f04a2171c2d3821100a20dfc7e780e3135e5abc195806b0caa422c13f878b0c3242e43f5823305165894042437fa0fe43640648abb2189032601882510b4e0144ad5805104a2171c0648233051604847e785a721ca534408b908b217209e4361832b0f7e12fc80e40c980a2095c2d380310f961fac3c8881f10de01ac44a84bf01910cce19990a905a30b7c00a42cf9c0e45720e2c0e303890a7e8e9906504f645aa122c1d5039a06ba109d35106a6053a0fbc5b700c6176c21a8507086638ac10586ff1256167c33f8dc90ca63472083d31d2632014c24b8107083107867948ebd2dea27aa0d3c773054a0dfa086c2ad021a0814011410d825e087a069c1a718f502e60518ecb18d61d040f040a3856a0aac32482a0810f16bc76781b30bf501f61c58c810fea0e641d28c7c80e714ac0ad4047804605b41e68005016a14a403e8047024e04b44f284c300e606a465d846909b20912039c07d000a14ac023812702da0f344f2812d07921024097815103ea034c971861d00e61b44519883d056101ce158876f00020fd437b404780fa14a4295816d079a07d400280b900e6011c04380a3197615541d98721293e35f4232846d2a12104c16789190569028e002807301465424196807d010e07d403980a30aaa00142958529008e12bc05c81f7264204320fbc005016a161434189ec821b0f3403e808703ea01cc05185550e425424002852b0a52011ca4f8c5f2e2215fc08684a503a200141f382b08147021c03e855500e614a40b681f5079a14ac1fc864f0b1a3ca4708800500fa011c05a8721293e5dbc209846508d604343e483b52a1e010c1914087800a07d4295852900fa01cc023816d079a06bc64c81b128c2084ca9783b30146021c79483f91c223be2043c00503ea14a4295950903ee4dc42c5861b264203c404341f791d61ed425395571171028ea9780a303ee3aac09f41f7aaca3a3c3a49371094d028e1e6959f07f1011e0b683cd09b2011c10984d727d21c8465a94890b1a0fe462f404789b20f3405185550a760e1c255813f07f2011c2c596370f6904fe253829f095101ce039813f03b64fb209fc52900fa0f340fa8de707f501ce03e80050a5605b40fa895f08d6257409f82d1152a0ecc1da80730aaa1c84a4f93311bce22b2039c3b507660e240b681af2a5e01cc2a48c751daa1a940fb8bfa85a306c42348245a93e155205cc0050e06009c05c4087800a091203ec1f5000a02d404382d108d636cc49a807d017302d405c82b480fb021c00280b503ea0b442358db3126a0f34a87807d056902e637d80b885a3257c043c16d079a049c09689e507920ffc2958529025a05b41e689e5024e0f2400280b50986021c09781f52a16273c39e82d11c220fd415343ff82a207d449d94a8810f06940d49709010e188c47184710f4a160cb2943f59db650c21f3c6cb0d9a1d1c1e685290a5623842af8e6f0aaa07d41fc83e71e5e14a436686cb11c215541e687470abe07d42958e6f07f20f9c65a86d103520ed44af810c87cf186462f94350c410ee600f94a902d5075e0e981d713ed0ea69608fb122b2253493f437da4064964375925a86ef00dc13d958886e701fc5aa437184b257c21b4c7150ebe5cbc33043498ce63a4a17fc49105d35ddc6f386131cd20b762db859485532a646868d13096601ca0fbc1f7191903c6794950901e109962de8dd28203095cbad865080db01b415740858b4e005415780e12d8a0b7c7d7806d8c32377a00ac101222e00548fd808522e2092c2e38f6f0b4e01b4497878b0f261fac43a94090bd20d248ef4015800a005413291ea824311ec071882e802b02148b88f6f00a2040488b8249006200548f9812123d20aa4035878b263235fcba491ec855304848f485b31ede47cc0809117006202148b880e3202a477c743878b263235fc24191ec82433dbc042917100a2040488b824902420052132c08522e23dbc0288101222e092400a826523d204862d681212e85099600a85b30876594a090d1f308ea11ec8fc91ed016e405200acf6f010a45c408091170492014400a847302425d148f44121802a122c8fc4015802a425409091ed04ca) (q (ReplayFast.packedGroup 6 0x355a11dd09b213e041c84e4085847602148de806a8b3b09ec4494235846a1672175ca2b0b8e01ac17580148b8f0bb446f459d94ee320c64b8d77191d165e9d68f308b2b3ac4018878c8b23278c2c885950dd620fc8d54595a2ba09ec41f91cc8b23456c13d883f2395091eb7f8591048e09548ca4591930e43ba156c2ad0d5106ce15681b28b130ab431d4087855a021a2c0c2ad1275079e15681e685ff0ab417f42e9855a0ba216ec2ad05b90e0e15683828aff0ab43f3453f855a14fa153c2ad054d06ae15681aa8aef0ab44d34379855a0de20c9c2ad0325037e15680de88870ab42214573855a17b20bdc2ad02f5068615681a0839f0ab40e74565855a310a2b0c2ad1c951576156893e83470ab40d1455b855a27a22abc2ad1a9d151e156861e8a770ab466d4533855a198a298c2ad1cbd142615685088a2f0ab451144ed855a26ea275c2ad129d05a6156816889cb0ab449844e3855a174a26bc2ad1079104e156841289a70ab449544cf855a24a2264c2ad11f912fe15688ee89730ab43f244af855a1df2254c2ad0d091286156875088bb0ab44214459855a156a211c2ad0aad074615681d082ff0ab40bf4397861e4bfa1c7d0fb07fa459c7a495ad21e50e3618883e285cf0be403542e59872026459242c7858e509c1728dc4858f0b9c6f482c685cf0b9436882e7055a1dc466a82e52f3224c449c42e78bba011c1dd42e5855a3844a1386d105ca07f46f4951106120c1c49c8397054a18ea172c2ad0da2349ca138005016a02943b782e5061a0b9a172ce1105ca08e415542e585ca509c0528e11071a0c8c3b78005016a349c35987d506a50e3615686d1014a1dbca1381891a4e001405a8de105cf1c1c49585ee814f0e3405342e5a84e0c24163c6d1000a0ad43358918814f00341c780a6857b48b496187f10dd64b020e4c2ad1ac20b7448c41c588ba1e9a0a5c1c9077904fea848623027d00f632395091e3d001e79180071f962aec85582ad0466001c7e593fb133e41b48589097004600f42398475216a42bc174861700d61fbc58e84e5216500f60038fcb04664fec4cf90b70b4a00f4af84007846642dc08f81c520da16ec17290ab0b4a42c40718efd08f6206441087e9263a1e4c9f394510022425c16d825911e6574c0a59079000e00248568eaf05064bcc2ed908302fa0c9417386170b3e19c416382bd211d0b9e857955b0a5e156485a42e5838a4ec483641c585ca08cc85b82570422024485881c50846259a0e2c2e700d608cc172802d01221284239845913ce188c32a829303891286173806b2162038c11990b705ca16e412b84a1215e041c8568ab3046600b404886552ec20712250c0050902293a173d0b101c608cc85b82e50b72095c2d38211005a0244250896705ce42b49f081070caa14e485744a18122108e1cf845885cf08cc85b82e720f226bc32a8ab285cf186408f8eaf0bb6228c044859f143a243a172c233216e095c2d38211012242ac85880e3024211ecae9907912ce014cbb090ac84670ab43358232807b41b401e82e720f100f6791803d08463f2a01ecf2320da55f441087c71d62095c070881b261a206498e85ad007a387c25489b32b7e170c85682e5092242d2172c2ad1c3e420c16d80bb1ae612bc24a8e3b215e185c6b782e509423cbc336877d2eee1cc2257c063086628a4a1744a9a106038432a82e5215e38ec25c90b085cb0b6cbaa84891ade004c476978b1e5e0b92173cf2305ce54d20ebc2ad0526315415583df07c2075c0e744a5800a2a6204fc8031139026e04f809b00190d263e188770691127eb2985851ad512662d28efc8907140cadb447d860e0db223cc6eb04b21342238c4c3095111be29096fc84a3094476c446d83f206b2234c4c10ed2158a232d03b0306490a230c005152907167e590b72162071483c4459917642c2227c43f0b81108e07190b088331ab444388a4879759a41e5410780a6041a1fac32512b1008601083f4831f0ab40c741d783aa075a102c2ad040910560198e86881716cc267440980b636ea201c61928690ffe128887287f7201467643cf8daa0f3a0b9c20b02e50fe671383c087970f2c2b043f580321182107c20f0f55032e2c880ca86c30e6439442cb8b9e0d82136c2cb04d90fb632391970a4e1074b8e85171c9223821f3c00514810f3625e84bb14ee01fc64b438b991e25b425b8be8870f012497c437f982600342ce8a4086e31d8c3ae8d2e86675c8c80041338266449a195c1f50e650a467419052849714ac01142418482456c2d2913c8483169c2d69280846b29dc04c8afa81930dbc1914085852208ea036d3b1063d01ae03680850192378c03590e7046718ec011406ba15208cc03590c51e6a169486c80e306e108ce03685bb00d64314064847308f218b430b90d080db01ac86290d920ea16b479a90a904a601b487d82f305be005411a8fcf01c604843e0907f21160a4c4c5406d81923ba2035c06b00da05c621f802280db257c86c806b0192056cb87806d001e00142d98d170da614a424087b480db559c035cf35019201ac29c90d080d7439c9d8907500d62a8c3e2879915763f3c226823321b101ae87393b120ea01ac55d8fcf019209ec845829300d9041e03b802d01c6041caf340c99e6a032433590e704b242a2064c66b21ce3cd40648fcf0caa) (ReplayFast.packedGroup 6 0x56ca11dc57309523882046c34310520232090c36f062d044e335858881fb14a49f4408d94b62a441a58a8680a3014484f4069904a383a028c0511f9201a430d40519e420234853866b01c601a484c8539213a11dc0b8866b276241ac2d9890120ee0144124973d0f1e1e5c1bb8250811b03f4034909901c600b42dc93b1011a41ac84e82571b8237c430b8753213641dc97986d90bed03f603490990caa023429c909c811b01a484c93b120d6095c071844d08ee08ec0028555149901a60348655011a044c84e80fd13b24202089c5bb0c2e18aa07ec1131f9201d40348233214e3c842d280fd112a206498e8611096a1152089d3fb011903f6046847b05063f22046c0690caa3ba411990a720d602347e480fd2afa20643f5811308324202089cf2129a2387c1458d4920ed02367908233214e095c034865508f6044c09090fb210241dc757808d1c3a0f1c84e425195664202034c32f210201a47e483f71c3e000477480691f920cbc8408e1f20ee18641289799214d0cbe0348fc9065e41ac1c9841984f2187484b4393865e01a47e480fda0d63c841c996ab04ae03f21c9d06b07ee11cc23a909d214a185c08b87ef2eee2d6c1798db68507010c141432f80d24fec7e4428388ea42742dd8392822701d42d6827b0a0101a603480fd8466429a034c499103a21dc410879b0f2620643f485a508f600e4790825101c618d483b825720d6044c840802300ea562428d828328a209f40f682db265e425c182908d01fa26b433c800900d103f633a85a508321a9c47494190dc2217c0df832f01f918d62d280e308f657c2128cf211d4a09422e9ccdf0ba518b60028e508c430b6c27246138f52199448e41b183f206c21e3c2110bf20bcc1e380e30c25187e63784970f46209a30dcabb21310f1e10885f904ae01ac2d582f305d60b6c30d861f1f921f04840836b1c860f1c00f84af05ae19b4626461f84220bcc30ec1172149186e23b8613a14a045c7e4460b807200cc01f8f048bf317e417386968bf33cf4a088f1a82d3176c03181688bef12042dc853919be135a2f9c5a327c915960b1825d0d6d155e39b828e8aab10e401143dda6d21ee20f7c3dd00fe28dc0f885570aaa07bc59786c5166a345459645578aca2c1c2ab83dd83de2cbc2aa8005146e2cd429083dd001915962aa834f159d155e03f8a370aae2c5c2aa871f159e0e241aa8afd03962cd45868715116a2cb22abc5570aa907be58f81ef03fa5afa2aacb3304962c7a0e4c5f90c8e1dbc3d082ab095607243a386d1073e182a1eecb3109825c5c430886710fa205432d8717162e0f746f4838915010f766128ace83df149c58b81ef1666155438285f90bee16020f7cb170aae1b7c2b2852719721b04b5d8005146e07bc3b383dd101e223436f85270dea177c2b284488b03149c0ad456596661d9c0028a3703de0f744098863083a2cacb5d96608aaf0d5c5674555966205140028a37057610442aa8b2b26ea2c7a2aac76b017d15062f985230a3a34f2285cc3301322a62275c1f128b113765628b41148a2de45be8e9d16ed136e8e8906304f645a2065c12f0c3a032a269c1fd0fc10c0e374803b0606263471a87c30af621dc44444cfae320aba221c79f13b9005e26785650a0a005a173c2f705cd005e00b81d087f30fe400043fb8d060c2435d422f845e28d21fcc1e326f50fbe00280b8868b02d41a240258516009432643c7852e59a21a2c7d505610ce60a8802283b303ec525404f83ea160402741a383b2068c16383ef168e0d145a142ed89d6090a0d1cb4117f207641a582c717e9067e91f912505da476a08ec39f0c2e0474acf8de72eee1994222844b0002018c336832b033e068c26b85410aa9068e0008507140a1b7425183390346157a195c9d10a75067e03f80b50cca0e7c30b811d088a0004031866d1d2a067c1cf8617023a112c22286310b76567cbbb852b0a4e59f4251832b1cfa4ba412f8d7107f10cae9fc804d06560f041de899d063e286c1b784da833f01fc1cf8617023a111400086651bce18c474a866d089616ecbbb80bb1ade3bc40cf8c15032a128c0bf850b24260eec18f814308850aa609e83c710be216c42787832c72161a143c1ed050e22dc67b8a8d2b2e06e442e81c126d1017e33585ef0b6e01fc05a805f1ac24f244b586cb0d9a1b3c30b8625017635cc26984dd0aae2aec6ed82a908960fea154d7210882118415492bb025e234a2abc05f1ac21b3c365807f016a25ac3128d730bde4f2430b80bb09a6137472e44d382de393202fc07f09a60a9455d8001058e08f402d805f299a155c63544d38bde16dc3b786f909a618c4244807f0c26287c25588e11576146c00085db088a39dc2f793fb05fe0172309c5ef0df2183e33f84d68c17145c00045ef957619ac3b780d70bdd17ee29484308bdf19ac03f88eb0cca1dbc4e8853b000117b62d884a10b3d0e4e30b975509120e4a187cde1061e0e5c02386b88bd331b4ad045dd8ab614f6b2e84130f5112fe22c8600893f10e424f437989520de49f985050a7a07421e5c5a929da4e4440d857b261d0ce619c800084e309c41e584bf0b16164c0a18da08ac311ac2b041b182da0ecc0d841a789d6069a1d0c1f526f900f621e843f007a00021cec3a1073a0e9465943a198b60e845fe45d389d6145a2e3ccaf1b22))))) (q (q (q (ReplayFast.packedGroup 6 0xec4a4d8b44819707f438f8de90bfe2d5404e869b0a4624dc32b8b450bbe359c0e581791e5e2d0c14a845d16a25e0ca4e847f155502e69fc81ae809f08dc8ec40298172013c0148127025a0ce40fa819102fe0f2400280b5098606940d4812f290e0abc155979909ca0ecc16b80cb281600046bc946f03be3cdc4d58291033e272a065c191034a06a409781f50b7e032c15340b9809e00a4093812d067207d40c8817f079200142c582a7055e1894a378000809f0ce4093812d0c32013a014c10f0672049c096812f03ea001405a818f00525c1c05c81a305560ad41e4875906d205fc0c9801902d205bc46595090f4a30ba014c3a5021e0ce4093812d025e07d415583c908d6064c011852b0051063e19c8127025a04bc0fa818e821f0ce4093812d025e07d4087818f831e0f24177410f821e0ce40979487024e04b40fa8005016a0e9415582b507921d641b4846b046e008c2958b8100fa0e021d2c12f000a37a463584e501b2008a087c3a5017337a419c8127025a07d400280b5004617fc63583e30a5a0f243ac8c4d0e7e02e42768019021e05a4b6743a5855604b4b838339025e521c09381f5000a02d41e4875902fe063c0c9801902de02e417e81692a121e94230402980fa1ae40149266843b168c10e43698c92254a1b2c88f20890d361a68d7901090b8e375915c80130b8c0044335825e01ca105c66b0bd1079e2d1847882171d1c0f3408b8a8e022a010c59b0415004600880208187042c0614331800a02d20f3c73f03cd053633b814c861707b44d6420b8b0a1f620cdc20b03350b861e083bd06de0c7a16ec77f066a0cba16bc3e1024a009c25782d70cca1614b2e42a385c60bec834428588b617c2140c06b002a0b84175425d8bee2a7a0fdc67d0c1d07062fd83f0837316dc31882dd1089056628284d6826f01fc05a84131341030e2868a272e2902a6250975c813b027456a8be716ae0ebc0548bab0a76056403f8bc70de2296a054cb57013a2f9c56a80a917c601fc52d80c301d706e4acb81c1119a2172061cbe7013a2b540548be300fe296c5ab8099075e0a945b280c301d62e64a3284bf0f5903ae07580a917c62f9c04e8ad500fe296c5ab809928be2f3c1528d0b01522f8c5f3809d15aa01fc52d8b570ebe32d43f18be081d702a45f18be7013a2b5403f8a5b16ae0264a2f8bcf0ee612f45e38bb90c8e1d7c21188e10fc61f6c22d8be081532f9c04e8ad516ae145c00283d0813b02a45f1807f14b602745d58b5717ce0e943788159178d02a6054809d97ce2d5c151839917320eac07281cb171605b40fd8bc70ebe0a0412e81f907c61cf4972950b056e001412d8be316ae296c157809d01d64e7c6439577052a217c42e873902fe008c3f987d7026e146c14283ff06610a8e1408be3000a2a0452d428198d609760fd8bc707120ecc5cc8be70e2a14c40f884bd28a907ee5ab89230546001452d83d1096e2f8c5dc8bcf0ee6191c63582a5004e04945f3838916ca2e646ee80e50e2a09741b4828103f60c2a140c95504ba31ac1c48773024a0a940488ec505020fb4289836487db0b7c55e42a385462f8c63583890ee6009c5cc807f14b607c45f3871528a90da65f3855306172f8471e836885472f9c0fc8b5707da2d941518a5b03e20c2c2ec86050712328c236812f01c917665ab816d0bb10c2e0f88b571246024405980ab1b660c2c5e780dd136e05fc2eccb9902de0e64a8b8be087db4d6c298415982b22f9c1d28b5682b352ac9fe807f14b612dc5e78bb907da056229dcbe317ce2eac56a94990a63001452d4517875e07b4a2687372a3512a6acf937a80db260c25496ca802f18bc335801700da145c1cf853b0e160b44a37840f2aae14c229dc5170c5e199416e80228a6301fc179832314f212dc64e45178c5e01fc28b93b100da005c33686650b722aeca37839f132614c4aab89f105e6327453c831701c64f6a28bc2d1004501b600b862f0b72366403693b100460b44aab807f0cd63cdc528406d83ae16e466f84d70bb219b4332946f2636003c9bd85170a760a9419a808300da55921d4ccab036a0bf400640178c5e4ec433585b92636260c011801328de195448d866d0cca0e7c318959f0c2a005c1d4841301050ea65df8e5d0a9106ee0da81ba85130a241d445ed98d2274a21ac58d086909ae33385ec84a30944160403f84d600fc01b903a84d709ac89e45658c1637ac7a0802d1fb1035e3b780d683ff17140ff44bfa70a1ffc2b2419f897e067a30ec00514f510ce2198525086d12c625889cc8c371d84bbf8d8c8c0b513439b9454805300a4aec45d59a3a175425645ff800a1c92285cb23000a142a238c4a708e204143474349800a345a040c349131900263f487eb064e093c72a80090101105620a95a28bef34bc59394f31a550c261848d4a861f0124187457385f21bacb0344638c1a1812136c503036e54f4b269563085e0c14231826c882b20843c9841488b3173c22c45018dd60f2a0a1c1432b95100650b8400899b130469544c9800a036225fc2512c4512d6a84823e895316ccbd14459887a57a220cc45b131d0f1e2ff93ab08b10e4e9dc93ec86ef132425f410f821e59121a1d0d5245a4ad47d892c111a24b0a197c1d106de12ba18bcfab092e3e82168c439291d0a0e266856e84a30be416842499382) (ReplayFast.packedGroup 6 0x37ea15dc4191a3d0a8e35e9060835b07d401481b5035a122c7374295805205d2147c029070d0a0e68b8447091212aa09ac503026909ae3f58251a50246246a48f9280d301dc308806883df19bc13541699e8a09fc788403d9a1a00f41258d38807b05a42938d330d8a146c36f825119f200145528bbf1a760a0c1528c3f002e07bc258803d12d107be0f880eb03de4f0464f83551e190a0e0028aa503e234dc6298bf728960a0a0b4c25119f200145528d3b02d20a946298c3f01d607bc014815a82d31b7c1288cf9000a2efc11f8773187e0a3c0928c9f13e21ae40b483552c5d0a3e61f8d3b0dbe2a940f780bb0136157c075902320ba12c41a7854121fe3332128c28f000a09441e982a309620a546e142a3851e09441e98d96852b1504b8c82aa851f0f4c0028295177e0a3c00283d30962365a14ac1c905690a3e1a582c719990a1e2a796f1050e229c58a428589560aaa02dc23d00b61752130ca6d183609846334281899a2a7a0c2c291057905be52284bd16e105165f28185071205bc5ef814515a62f540028a590e260a120c2c0a517ca2f540b78bdf000a29640f88de9013a22ac42e8885030a56320b7c00514b2051456981f103ea00a45ea816f17ca1d7c1408127035a154c0488bc509be52f442e8837051e2ea46f4809d0126148c2b192f506c203042268b9709da5e0a147c00514b2051456981f117ca05bc14081270aa6137ca5e8867102a1c5c5aa428197ca0e24147828117510a3e1c48bd5028a2b4c0028a5907662e5c38a8285916a02740ee8bb685032f540028a5927fa1bc4a55851d178a15a461a841917b505165ea814517b60a0404e851f051e0a145cb428f850202745ea828f16f21a8408c814517b6147c0028a5903d205f40c288ab10be2174424888509e613142638be517be0aec393428f828a2f6c140809d0d8a2f5428f800514b207a40be8be50d3622aca27931310be2f7c2ef884f0546072c1d88b89118a5e0ca4e855f08fe10442228bb6850305145ed8bd50a3a0a3c14a8b7903ca0a045d44295851e2f540a28bdb0a3a05f40028a5917ca1d7c1d6944f0d460a545ef884d098a0aee0bc87210a9a527c39b855f089a116c24e8bcc851f2e5c5ea814517b61474142c36317c905165f2800514b20a3c0a281e906c62e5c5bc8bd52c3e2e2414284c51d7e0274af695fd03fa0ec41f1873f278e15a40758b54850b192c42d8853270a2f540028a5903d25a6c5ef8179054607f40f283b108ba0274142869b0e6e333a151c263175105165ea8145000a148c5db809d26ea166461a83d517510a3e3af8bd5028a001452c81e9075a0a3c04e82bb08222edc9ba8bcd186a031441d95970e6e21744428bc2852b192c423963e851f2f5435183ad000a29640f485232c390a160608f2f04b60a541478b62850350945aa4251977e0d5c69c423797960d5c6a24221956e2a3c1ab8a528407160c2c986171a0d077e31b87690939041e23b810683bb00a403941c38ee25cea0c3c255013905964c189012d9504f622882d28277061c20041398a4a1c2a09ac42f08621634ba7412d8b9e506a087c52709b103a633787032801039e0ee825504a63c5a04bc105005204d2049c09318ae0014535823718ba07c428e83f318ca4d7442d885d10ce214c4428815012e00340738c19282e1c543148c611852154c074838917860942073c097001a315c0028a6b03e208dc62e851d18ca4d7442d885310be213c049891507e6011c63186c5021e31842a9947a812f315c0028a6b03e208dc62e851d18ca4d74433881510be2124049891507e6025ca458c611852116ca4d8c192f06527c0968220812f315c0028093122a29ac25b84bd046e317428e81f102ca025c63182c7181a04f41e1872f1096216ca01409782ca08dc62e84c70a3a23a4362932909f6217c42d8411109e4e14429950909fa14d40738bf3038620cc2ab4093800a0ad411b8c5d18ae024c006851d012e0edc1d98bff18320e546324097846e317462b8093001a14740028a6b1bd2318c3628ea310be216c4278853012e3114074855318c23194087c4c70a3a080a074cde918c600a462b823718ba06c40938c1902de4ca46304097800a29ac0148c5708e6077c9fa40938c5e31940028a6b03d2315c11b8c5d1292251c28e959710be2184427888d0c66043c63186c50d3657ec1409313038604e409d887b01d2025c04982590ef5043eacb8867102a522c614823718ba315c28e8de9021e0882140c23718ba315ca278c610a3a001453581e90d8a1a6c98984ff09fa24dc2ef8411098a3064a97949f08fe111461c425197fe0edc110800c838b071461542379872149c011422197fe0d8c1d88c1883bf31942af81f10ebe03841f9856d10ba22140ef8c631bd25c84023838917fe306438a8bc283bf00a40f881f926423034af6834f16a9068e16082512bc9064e175828105f20a8a0c8c539095608fa0c7ccd7260d05a611282210001049e01494f48197156406583e716b22d3c0938b4b001a07b42608b6716922d5422d82850fb6555c3238411083a2d4428e935d10be219c4278815293a522c5a18b470ee60f3c470412d898a58fa093c4bd09760dcc52040cb81962d1c12494aa819700345ac80cb16822d3c087c6a30641032e5a7800d16b2565c42f884f000a29042ac855f0196)) (q (ReplayFast.packedGroup 6 0x5c3c0078c73102e4212044c0cd2196422407b80fa80af4cac24f9759005a1e1494e400780aa033424585b9000e4cacb2984392582041c952400780aa16ac0668473000e437486981070d62432484380f70815001e02a802d0b56086c3e188770ce61aac36f800721ae10fc4bc4007819a11cc03b8055005a086c3e2879909161204247810701c61ac44c480a104fe05f40038057138a10e48654057819a25e4865908901ee27ec201899d07be142202ac0cd091603b4044805500ae10e45a4827b1ec9015e30c80cd091e016478185f90112015402b85ab04361efc98687c310ee10e424580f70bea03ec2cb81011ef23d5cbcc82f51f71040633997991efa35ec7e040fb887204d207bc619090216e449e8ab280af18fc0664055819a122c7e18089019a123c02c8f0301da122c24080551f4e165c2fc85ab04361ef498e87e908e601dc02b8f9d1f62056424b8e3b08aa114c7b286070a5e228c53a835d02823db202bc0770b2e17e42d5821b0f7a4c742398f2b1e4e125c71d84531e3a14bc09f8a75063e2dca02ac0cd091e016478185f9011203b4245848108e604047d38f3100ee0fac2d5821b0f8a4edc3de931d040203dc7be8d8b1f3a3ec47db849701f64d0c040814d08aa1ddc02a81810dc61b9c3048057038d0406066848f00b20224076848b090211cc0808fa682b34c743f58f7d1f623d6c24b85c908a60c9c2978a751ed904067ce8077098a3c0c2fc85ab04361f0c43b87c5276e1ef498e8f7d1b163cc47d880f7092e1154229857d0c12183429b86ab10121b8c373886a811303342458f4880b303342458f49019a122c7be80ed006e16e4b29843926560124066848b090204047e28fa11f6a3eac02c8f5f011220d43e3887f05b6025c2a24089819a12047d585b92ca610e47da831708e638ec7b48eaf0806022473e41019f3a00dc2b98fc081db0334247848b1e29033655d82d101da03349888e9b2ad200ac11b81590fba040400b839f08ee088211bc01701ce260c1cf84771eea3d0c12a8fa88443105c7d141019e323c147848f170ae63c3a066cabb0b724c6c0768159019903b62078abb05a251bc0769569002e08dc15c822102b2040215ccf0301ce3f9c7ed8fe9134617ca110cabb002e03b411b956928de11dc1cf915102b2088211bcfd5224211dc1cf911e8203456c8ae91552242234483840ed82b216e477f8d99157651bc07695690b7208dc66f8e5c81db0564a37801705a22aec002959b0b4e095c01882bb057204040289223243a03b480d89bd02fa026a080c2570bbe00c4173887f0f7e4c342b883650dd6038c080806a8577169c108899710fe1efc98695bf0ae2486c375929e857356fc9f0886f096639920acc5b92636004c15c8de727d2337c0ac42b9a91e16e498d801311da149c9f442b18b4e1d2c2bd86aa846f418487191cf25923bd496a4221a2a64534468906e81cf039c379420b8e1621e40d180e483df18644b58ab2837f376c4b58e7a836306c41054195844212dc0ca41b18496001405a85b12b2a21140f785fc834317247278c40832b08dc67f40d1856a02ae05580471bd20e2401e80d119d62a0454540d1815607741638cc7007a37a41c480d117b22a0452940d1815607740239721058e0abc0688c910052011cb9082c703fa0d1c15c895f0afe475a055c03d015637a451d838915022cf2055c0ab1bd20e2401e8c5b28da2ae2068c041124d02ae01e80ab0982092c54c40ab8a2e092c619403d807a2cec0028ab51ab202ac0758c56807b347c6ac8005156a07c401480ab0ebe15b442e888501a2340c3178093007a24d467483992a8103460028ab503e202ac3af856d10ce205401481f507a606546ab83350a561f8465780d107b106560028ab503e202ac3af856d10ce20540df40ab81560b04681403d9ab21d7c01e8005156a1e040488db30342030472980ab0602249a01ec0290f0200f4681862f0362024c6748d5907320ac46d981951bd2355c15d9693195d0ac601e8d031ab200a40d88ce901260e640558005156a07c4a1995171aa9065601e8d030c5e35643af80290156001455a81f103ea1e0404881951b6605fc060887b0c662184aa5856e807b001455a81f10eda0ac401e84bd0ada219c40a82d31ab10ac61758d59000a2ad40f8802903ea249c68f82b103ba355415e8ce919320e742e3861a857b355c0028ab503e2059c15e88130c510ac600283d328fe0ac2175cd59000a2ad40f894bd10ce2054169c3db18ad0b060028910857b218c404918b08de146c6a9841d131e382c22684c50a6906fe5f58144815706fc59d80ab195e00a40028ab51a3e249c1258d57012612f401e81f11ab20af42a98d550e26171c1d58cb7057614846748d53126a121c4c740ab8052001455a84bd007a0edc0558dfc857b35640df8b3b0052001455a8d1f0496355c04984bd007a06c46748399057632bc1db80ab03690aee6ac8715000a2ad40f88d91189232dc668851b09a506fe04982bb1a3e092c6ab82bd037d0aee1d78d58837f001455a809928ca33a425e803d124e07a47358e61037e05846aa87210576116c6a985510d8a11bc290941c857b1ebc42e87ad10a6001455a81e9097a249c01e8d1f0496355cb7e846f0a36354c20e85110576263c2628db51aa90aee00282bb124d02ae05580b30f02) (q (ReplayFast.packedGroup 6 0xdf404e81710e16025e21f92590872492c2e283e91f12025c9d88f89157640bc01692030872492c21f9259226215cc07a925a812f51bc2dc925900921b7c07f91310e960b6c04b92da81ff1b7c92c93992a06035c92d91e10c56168c10386750c0e22a207ec0290e3e092207ac5b90d6a07ec3d44071873e16e40249303061e1bf4038867f0cfa135c6264071a732047c7348701279201c40f782fd01e901c608f955329be5e1464484251c8601c207cc1b120ad02066bc800880b300246bc8007801201d40408049004610e470a947300b22aec0148175034603dc0039121228a456c7ef86eb0439001eba48abb2b0a045496085ab0062086c3df930d01f2001c94a81e7244903e64f184d1208503de7da929f22ba165496240d3862a034a079c5b3281d034e0df86b8819f0b3435f40c78092025a03cc07924050206995802280f7407c12c8f10806b00d4004407580ea002203ccf8904b2496203ad3b1006900eeb6896cd1eaa093c7d94035ad96260c2d9866b004610fc48040198826008a004c03b006a21642db80092386186400c88a30519006603c920f007600248e1807b01021ef43f5801905160a4c1284019800a52a415582af00321dcc1fc403580ea00ec9408035227a061c907408180764a0401a913d1d623e4a03dc009238600d489e82f105be490c1b591e680f301d401d9281006a44f49078255019e1d2439e808300eb00ec9408035227a483c12a80092386090436f807900ea27442ad867f0b6e195402f8921007e170c2f288750f8e188410d40798cca5dec44e407580764a0401a913d241e095400491c308061864002820d00ea0cb4a6894a90c46074401f80190f9a224479685b724d615cc94140758012470c1068075250616dc20981ee80eb483c01a913d05f200248e1829323121b7c01d928104aa486400491c30526462414580350076090499292808077002440b91c2801300243358ecf11fe00243358ecf04965b5a004d20f006a44f4940825500f21b7c01d928305f201ec85f86510f861fec06980c7241e4a0401a913d00f642fc32887bd0fd2095403c86df048200ec94182f9010249ec03a9243036e479c004814123120d741df83bb24fe07e45de819905d9034e1928358818f00ec03d8035063e483c89e928104aa01e436f824125060be485f808124f60444385868d01f901ee9408035227a483c12a80752486096c93f81170352055c065403b80ea490c01d8043862a139201dc075248616dc01d830923cd00ee9079281006a44f485f86510f861fec17b80790dbe09541ac90bf01f2483c9408035227a19443df930d0f8a1e443de931d0f9e0bdc01d807500f21b7c12a824104023acc19480d32b4218bc303861708e6010c939828b07d601ec71d955b04d2167406381670462046c0f583dc81a719542b84079a41e00d489e80752486034c2db83fb23ce0b7c9408255048255b493d867b01fe27cc85f86510f7a1f143f48791125a0afc1ae807902fa0ef43d482a50085034e9078035227a4a0412a80cf90b2027203ac0cf207601d433580f70c5d01d6067903b00ea483c01a913d05e20e2442c80f308e618bc03f85ef01ca0c8c069927e81e700d489e827900ea2164067903b01e603de248927e81e718bc2f78c46819f033c01a913d00ea4a0c34987c50f321ef498e803704f218bc04984732b1249fc24292732aee18dc71d40cf806a44f403a92830d261efc986920f0caa19ac940885904aa15c203ad20f006a44f4178827903624a041208255042e1ef43df87cf261a033c81d807527a215e407986550cca19b42f284a10dbe39a2079c035227a09e4067903b00ea483c17881b12502095410b87bd0f9e099c93985b71d8e49fa03ac0cf207600d489e827900ea483c17881b12502095410b87c50f320d741af91e71bc242fc07984730712119400682e91fc1033e01a913d04f2483c17881b12502095410b87bf261a3e4c93f803503620904940920f09220bfc317927d0caa2862021c325064e4624711926b128a3e4a01ac00501ee00d4a3990be806b08cc90780f71c524a0c17d80cf055e0a2c15a83d3008640ec01a928110b2168c7c98259013a4f941ad893924d61fdc979826a808703dc067935900865c4c002810d217e087c11182b50b0a0edc607885925064a049078f9300460964468809d01fa49ea07bc1011f26483c07b903b26b24a0412c81150086008c111955f043e16149418859063a234404e927b022203f207bc0f7020337fc85f40f78122490c08a846501ee470c13e88bf001903de2dd8ab3019f4fec81d920f019e06c471494f927324a047c9800124860c3485f825904de060c8f391c306be09f45a289cf0019033e907866b0cca19b49f3928110b2003c7c9800104b20cac04e40a1888a2932044c0cf0f4d015e9208f8122520acc91140518ab616dc29e4007842201440038051005a16ac10d87c50f225d642d5821b0f7e4c340f380cd091616e402b96532e0e1524863800f0026140c21a93e880af16ac10d87bf261a079c21c929a80a300b42d5821b0f8a16e402896530872015c3c8975880af00b410d87c50f221e1490d400780aa00b42d5821b0f8621dc00386eb0561001e0668055005a16ac10d87c50f22122c003805721aa033402a802d04361f143c8805708e6041c3588089087e) (ReplayFast.packedGroup 6 0x740ca83552782271a037c02300c2010c2dc8049263619ac79b81d7087219b4332805f02ea108c47081e305c20a941ef8e9904ed015e03080430b72012498d866b01ae4c44044802300c2010c2dc8049263619ac21c955708e62aec32a805700e601bc79b81d701061a6c3508c51155e32b400e809906ae2ce41db8d00810732c4071808314cd01ce07380ed17a21a6c7f4904720ca171470785a72b85015e0118061008619ac21c95571576015c9ed80e70d3626e452e40578046018402185b900924c6c33584392aae11cc55d865500de3cdc0eb80570d36021404686eb00e6276a046cf9f092e3ea2042c0e314de021400e4057862e020c02b808584a609640584083803a096414f406f8b72012498d80610cd6010c06b8023262201540718a5d0d361d6c91f806f0032149c9fc810f14aa152cb238a5680df146c03085b92636189405a83f7022a0a540378d85011a13d49e081ed1459010e2dc83090086006203ecbcb096e294a024c5b9080a012400c8309019a008a025c04b0b3d01860348d790b820064aa48ded0b722acc06a8061061221b2034c62f091e122c2dc965d0a7201a4482802280d34ec4317848f091616e455981bd2cba02d448a80610f52104c436830901a60062030c5390b7218bc2458061091e2acc315965d016a01a43e6846701b60914971812b00920a5403740699a2e136c4d481dd1559018605a806100d201f40b88d1680fb18bc2458c4d0b7206f4b2e85391a0e1f3463f843b059608540ed8a75010e1452034c5b90a722acc317848b091e0184034965d09b6020cb83807d02be249a041c48b080a056203ec62f091e122c2dc965d0a725c1c03e8905041e021203ec9a9155a14ac3854069809205d443640618b722acc030855500bf006400280612b0a05c402f819100ba30d202fc0192b0a00140308abb02e201a42dc9445073e017c06b9557015a020c5f789db0d3601f496a825522d1020e04184da815b5614044c05d0139020e37582a280fb561496a92a722d21bbc2ca805525a101a603081710b720064ac28061073e5114239807d0aaa48848d79229247a187c7be401d80e6039c099825721ee007488f8069223901f62dc801900c201bc18d8ab313f619ac2aa84031cfa1122039cf091ec209ec79e406f80320a3c0308005016a5614024805f0b72008c28d80cd08721204247847114f6189401481530706037c1529435078221b44fc40619af20066037801700320c7c02f802300fe0e7c21c9557019a19ac06b848b00ba03342478a4500aa01845b993db01c603da00bc06f00320c7c02f83f7002e0e2c03a8b6e802f005c240895f2ec9005e00c831f00be005c083866b079a082a037c00500de18bc247848b0b722acc0de8019063e017c039807d010607e405c40838c5e122c29c85b9037a006418f848f156601bc02f8427037657ac1fb807509b901f6ab2895b00fa06d411a8bfa80e701bc317848f091616e4559965d0a72006418f805f0f9a075412280ad077e109c1d4406f8c5e123c24585b9156631340de869f0a72006418f805f07ee0014202806f099e2994044406f94f601d41488b408033006407f8022803301cc00c86650cda01bc0419549296a003c250810711c202bc0fb8625073e0e2403f80b50b720fdc05b82a51b0a08f205bc665094e146c335807f016e030e02e8980816f01d46d840af873e19ac3328529015e0702039c0190cda1994250807f016a101c312896b1cd101be00c83190cca19b403940198b72156cb2e80190f51017e02f819305b601bc73d405f80de0b6c73d805e80df0b6c332866d00de01ce2508d8e80df064c02fd585033d005600a82332229012e2718d06802b00547e980c900bd00568888f3b00960054884825901c601bc3c988212a6a01cc886405f802a18ba025cee9002b4444889804b002a44342dc8017018612347e9401580fe4424086847508f6443c7e980b700be045c834831913de1ae400a410d809619548848f3b04b254d440d8023261a0ba42b886eb0029012e02580c91fa644443368665221244342d2849910364c3408682591e75043632a85710bce1bac2e1801509422382064c4912225030e1cf910f08ee4442039c62f0097122c889404584960324a13807307ee0014b838049009601140ad895f02aa146c29493b9028605340ab89d1063e064c2138075018612b46488a771926325c63b8c8f15f615240f4960b018a077c25c844d0551030e061810c82af05340ad855b082505363a78741113a16f44ea4143ae0e0124089815a821b15245ba40c9819235e4064804900520e5c29581710e150326039815b0a5213644af93f9264205342ae81430a56170400281670b661c0c08685cb02ae03243bf41678686056602e856882af16cc38185cb06ed05362a6952f0d160ab20a1c15b0a52136429585c100e6001408985bd0d060994184815502860b6c02e856921aa4b048ac92b519560762068c00501a101ceac280732a9102be3e69545015e257a0a0c239134904d6296802282371a24420410d8b6655e438183c6820f101c066410184721924728822d065616dc1a940fd801201d404bc059010201c60b893b1012e008c21c8071000a040407e80d882032aec2dc94452b0a035c559818480e3561403880ff8a5603d204bc0ff2b0a025c03840ff82e2)))) (q (q (ReplayFast.packedGroup 6 0xbc012905100ea0004002901f0dde0bdc4888230804b009402cc0592076020403a8070804b40ec7e680250b7a00042ee4025a07600bc03a80251fbe3c4422785c10872410c82b90550b46278c9f24025a0ae01d481d8211004a413c031932b1f9a19644c28e1b1319009603a903b004a016c82a4063a0aa01d481d805b80b6025c7e64025a076415c03a932b087e5c3c7e6800f131a31cc3de90432632018c26c84f7004a03cc4388ff0804b40ec9958211087e415c03a8fcd131a5c3c00989850f86018c26c85050d1a29d4788800f18e6410c02987fb0b6616ac36f8703203e019c1ac835b01c20c941e982d9242600941a2406384224cac00c405ba0ae01d481d830320a2414c24580cc80af095480f4049800218ba021c0010b763cca017c02f1e2100d601a8b25004252aa01ac047005207d46718d2d26f20e446928897007900861d18092803b058c38a839b0ebe14742b59791109a217c42d885d0132213c3ff87af2a564e0415b84e9284e161c60340178b6e000470e8ecf0295000600b8001003a199433580210372112200bc66b000200740108449019a1112000c023006a01fc00b802100021224aab849127f619ac0614001802e010c01a86250c4e146c03f800100ae01b424980730ee60124117897d0ee601fc05a8665054a01bc152807f002e26543b9894303fa018a024c6250c4e008403f80b50c8e5424256805b08b607340ed804880e700841559509002e01fc117897d04c625fa036c0570cd6005c01080350c4a189c03f80b5090a555c036854f0cca19b4117897d12fe07b4a598711100204dc296406d80fe005c0108035090a555c02b8043045e25f44ca877300021894313851b016a199415281fd07c6018c036806f947e1d32036c1d30a860dd4024857680c7073c388830a80af010c00080350a36017c2a980570ee631ac0fc80270332069a02fc0290725015e00b802100fe12142a99557153626544be87df12fd010e00b8021006a0e7caab848b0cd601fc9d880c2806b008400b84612b3e191c25681cd03aa542408382a70001005e3368035002e008432384ad03b60734a84807f016a080caab80430c4e116c02d8049947e0cfc3458d7514661dd2021c0170042191c01a84ad01b6542425440358042005caab80350902000201ac0350b72000201ac021002e01fc05a82030c61005e0248023002e007417480cc802f199433680230a3601249d885b907ee01fc6f695492ca6005c01a8423149a010c10c93b9048a39dc9e081f90ac10126335804880970b6c4cb81a31166041416e404980421114336800100fe01244c185bb27f651446ff8055009623ec9fc8b1303ea174a02ac07b20a9012e0108001088a260ca288dff0b76088c007866d0cca012c02a898327f60cac18980791bfa153a02ac2ab0c4a1994336807f016a050465e80ef050d012e1528e990e750126011851b00421114000822900fe2ec40508bbb1cee07c44ee82a510b6163c5ae404397762ec40628043054a1abc0f8844280872eec4da8b9d0ec251c2010c02100860074acf802308720004031843d2cf9010e33686650cd6008c01085f50002041c31285b92ca6123c245848101f6062c03f819d1e6e005c21188e10bae138c0d5837b0a961c8c1b78981075100860108647004619b402585db1e52215497985cd2bd2141c1098627011605fc0a98f290bb619b497982130b76189c9a884230046141c26b807f016a1734054839f0c2e018c9bd80552bd2040474a805702420c8c17980490085015e74a849b00fe222c02b80bb05c2371c04d903480af4bcc03185db03364dea025c647004219b4011807f016a00040ce85b92a92594c083848100321894bb28285084607540e681db0b3e012c08583e3068210a41b789731335015601185af0cd20ddc09686150a6617b49798001033a594c00b40218cda008c21c8001003a379c20f864700fe02d474a81c9050a1024bb08617004202a431885bb00aa0b6c17989571e5e097c73e4055803a185c31885bb0046008421c800125e610f44b48e9500861904024831b05860c8c01480a68093185c31885bb0c82066c0cb40438c2e18c42dd8e9500fe02740218323067a05bc1be4043805230541bf824911ad008608e801d8cda1994335801d0c4a189c03f80b5088a00842ed814925e50086000801d80fe02d43128627003a2244460401d8042010c07a866b09160e7c03f93b10e3e0fdc00e8059003229d41a140438046146c9d880f50cda1994010866b091e0e7c1fb86250c4e01fc155804300920a64149808f00aa0e2400e806d00b2202c04e85910031015624781ac8093123c245839f0046241428d93b1016a3cdc11d81031062049c1fb801d00b21522021c2ab2762008c07a866b091e122c1cf83f700fe195402e809d04920154024829300ae010c02c899c80af0df489a9265230a2c0c6fa40498cd6017421c807f030a010c581886d04e50086332848b073e19b401088e101ea51e43358405091e1894313807f00464ec421c8049114609d4712801f27d225ba024c439030a10e4a3c80b50086017c09e8147021e05ca021d3b1003b008c030866b0872555c55d8057003a039c03e401d80ae010c011801d1c5a015200ec0610cd62aec02480230872555c2dc931b0086035c02b8d4d08e63cdc0eb806f17de) (q (ReplayFast.packedGroup 6 0x1b606a8bfc807b0f7c0008c4d06da3714011851b05ae06bc088855d01221524060803d08d201b204ac0c7034a360201dc0950046000401d852b099100eea288095116600ea04acdc50033139400c9451034600ee011851b0002007403384eb191d006627280230a36000400c9451034606cc01d401980321394011851b000251449c681a30077260c01d814480c7067c07240198046014400c40158012091c0d1871b21f600548ae90ef012a456a01dcb7309d6018a00cc01900460004004803b087a4cdc0d196cb0c5e11cc38d90fb002a3d1487784e1228900ee00c8001088a104401d9301001e0cea01dc03b0002068c5b9814500c602fc3ae8b7c80330fdc11280fd0031037e125890a81b700045598ecf03a60cdc1c283e113a90366104834880a731c45f8805329e62bd206bc049090a32a206accb3007a2bfca79806c81a713649f5831c80c301842758c4a80a3000402840cd800218acb2e8d94804300845dd40a1814230ea064d15b018b0b8c890404fa64608fa002c005009d00be002802e80d3001403440178662005a061c00511e102ee00282808173001412e40b7800a098205ac005050502c600284ce8157001405540af800a1372056c00501a902a619881c4813f0cc404f40a3800a028a053c33107ad0286002815c80cb0cc4032409b8662362204cc0052c31025e0028686811f0014213408d86621b1a045c3310dad022619884c2810b00142874083800a15a203fc33103e501f600294cc80f70014216407986620f9203ac005124d01ce0028c3480e30cc4441406f800a2ab2036c00514f9019e0028a7680c700145224061800a29a202dc005151901660028aa080af00145314055800a2a5a029c00514e1011e12186db058900d6002800105690096000823e804300145268acd01d62d2200ecd2d008e0074679934d101a2214409880910c6001401280351a2e111c54e803d1846146c28e8d2507422c940108053192e1a8c396401d800a2a740f88025007a37a402b859900b20e246928b251a5a308c00e885d19c61ebc0f28c9705ca0632023c025007a0154023802919c634b402c8cf307224ff428d851d176a4f0c2768d2480b300f401280051a5a011c6718715153a07c46f4972100ae0e24b4b8c9680ab001454e81f1004a00f459280550b32349402c8c9703ca34b400e8ce280b300940a28347058e332202bc1fd007a146c28e937d1a49015601e8b25000a2a740f8802519e61db401a84471a2e00849fe8cc30a3614744098d251012014c64b83510289014e46480251d7e2ed426288e51a5a4bc4b4d8d28804333cc0108b24804b009401e8d2b00aa2c94291805700b2325c696869b126e338c0e5805280b334ac02b83550289015e6968d2b007a1a6c02a8b250a4607b468a963b126e57b43608c9719c606246644055805203ba029ccc9069e0512012c2c119e5000e79b8001000a0b6c01182b5055e014c30c8403052e000c09f87cd08224f5429c89990aca00942b48a7f09be568406c8139090a313419183c527d602ac384813b12960d9c9d7838f04fe08ac8c640258516008c28d80011e6e051416d811f004a29045a1971710be2184427887d293a196c5a897192eea359c46a81c2804b000477480090482159479b8054800700140298001055e0a2c011851b1e6e051416d88f1009e000c3178ab3004a11cc2d085b90012015638e83fd21f605a440c915b2b7a43ba029c0010046146c1578f37028a3af447882fd009f29042758b4c807f141c4f0403785b643ec7a2831306220c147da8f2b11f23daa017ca3509822c92016c001005700140304025806e00b47a2400b800208fc001c023004a1b7c0158f1100163f7c80f802f20ae0be4001402fa03e1b7c788800b1fbe000c16d82f105be40bc808802f05ee3f32017c6f90dfe4bb40828edb009e0cbc32984328007002c7ef8253000616b41fb803f125e086c7f887c307ea4bca015c0250dbe044c821800b1fbe415402b800300163f7c2d683f7007e4f947884025804a00bc301800b00563f7a017c00b1fbe10f4015c8f5013a184c4f14025804a044c00183f7088900960058fdf0c0623d400183f720aa410c0058fdf0b5a00fc78893e50f0a014c2ca87932e860b6c4108473160a1a8468290568017000c1fb802500164c2c7884025804a0152005c02b20ae00bc01289e3203e4154001809d0a021c2c44e800b09e23f34829862d06f100be80f82db05f6521c7e6402b8006009482a85a5273253e4aaf80231f9a0b6c009802b1e22015458d904f2b6e120c27b85eb2085002e00183f7209e270c273800a804b00940c780250362415c0018aa91f9a17442da829b2846008c074891f06a64042012c0f91fe22aa47e6901f0b6a00bc19280591e22009482185cf08b210f4113860080b3000c80f8ff120a21054788402f9fe23c44001901f15523f3402c90110b6a093420a802f20a2413c02d90430b9e10f4136405b89e216a43db8c4080b30bec3a2402fa03e2aa47e682fb000616a458d4025849a0682005d3991f99000e02c8fcd004a414402d905700ea018c7ef898d0f8a4edc4c284ef2ad6002c00187c310ee1ef498e85ab207600bc000901f0dda08c42ba86ab03d61d841d3857d0a7230048248ee908ad018e9d8903a80b740ec9d881b11fbe41542d380591f9a) (ReplayFast.packedGroup 6 0xd4009801700a2000429584c9076e000c26a82db0252006c1fb8069000d006e0018559009200043bc88c30512111400d842109f2023200dc001285e030a00bc01301be004c22480130aaa112a009c00309aa005401a82db000601242398001002e14b436f87712e4202ac0f281fd0ab206cc0bd804500ba004c9d7803106cd005e09a803500060004b9080ab0ab20d32009c01321f6459c1b383cb22d1004e89f928f2c0e49ba007c0b30245002e00084c90a59000e000823f0092009c024800b000600b4000823f28fe3b3c00985af0b76003c2204013800231340de801f0c55003e00085890092002c001802d047e51fc16d8473088a50bc79b80c311ed000e00080a500060ec41ef8ecf189a08fc00580492dae008c028852d13a224e40228c892c1e003c721845b03c203644c18016801f002c2dd93530085000e00080a50006004c011400380023b3c052823f00160124a3f802d0006003c2208de911fd003ea3c802d000208fca3f8ecf0226000411f8493088a0ccc32184372716003c00d83ef00f9000e00084890c2e230c31584450b7650bc001402d8002313429c85b9037a583a00fc6172c1d005e16d804908e600041a48009006e43ec019914522b603240ff40139bd214b2005c017001601242a98001001a032c11f80a528fe004c6f48001012602640028ecf189a012424587a9016e4e9c28c80d30bc610340304013801600040498049002e08fca3f8099014a154c065800d1d9e122c1ef801f0f5202dc9d385190bc6004c22280610a7e103200fc0170496007a00bc0490072005c013d47f0009007e02485530016003400080931d9e313424280ad002602dc011851b00a2027caa2805709d630c2009c0011d9e1b7c3d4852d283621e2005c00b00264f9c0008c4d0016007c9f584d900220056028802280230c7c014400b801601240008c4d27d23b3c242802300a24fe403f85bb007600a2005c0230092009c09885530002313401693e90922122c0288153001614b426483bd060e531c4858445002a1084a3f8089014e09c400840158092122c2398001088a50bc0618014801705440a9804900a2009c09880011d9e31342a984910916121429581b3013e5514a3b89d106921544032800b001205dc0528eaf0a161dc470c838d04f6375a01dc01f00921214a4f8001189a154c18f832305b20ef41ef9320803f0124242949f00023b3c2a98013003e006c045809b0b6e16ec3a38029058a30841de83df00760c7c0848154807701240008ecf090a006c009808b0b6e16ec0948028802f01240008c4d0aa612140bc802d293e5e0c1d882c927d605ac00b89d9063d00e60248001189a154c242802d0772527a016c72102f24fa406b854c8053009c0128023000a000431784b50872313401484c9014a08fc1ef80dd095602a422f8489009a3ab2014c023004a0014000862f096a10e4013841d189a08fca3f84ab09aa121444580d0804f0094011852b004600940008d9f0992009c1c480050c5e12d46268d6b290e045421c843d019e00a424984a31cfa058423e8063033e01b41449419012d009e0028001004a18bc25a8c4d004635ac21c8491035212143bc949f077d00960118001005a0004011808700723b3c01d800528a20094a8495e9007a3cdc11380a50c5a01040138020807b000401c8023010e001401295091e52070c05240398072019c01d8001003a008c28d971710c221f469a865a807300e4024803b007a51444cb81a3012a22ca01ec0490912121402f40398076000401180870092001401c84ab01ba117c24480cd001616ec05081a3130622cc2c88b48807300e401d8001003a0dc4011851b00a618e432e888110c600f496197350d3a02e201ec567165100e601d8001003a0dc402484730046021c002849509161244242800900160284690803924623bbc96292ad0bc21b9403b83fd10324c7422a860908c500ee0118001005a00d4002802300023b3c043803b0ee224e444e973b01e2551430b862b0b763cdc041403b800202b40118087003a0064047800501761a74a28823f0106542405a8f370bc65d8414f402d8b6e275c35c401989820162002c00500020d24011852b000231346c7803b00323b3c002802d0046021403a807b023201ac9a581132cf900ee00c8001189a18bc002802d0046363c0ee80290a4e01d401d8a0916b6154c26a403b80de0d54039401980021874002c0191b8a514401e85af0b720024002898300765be4024847321f6457483880c922b613c41e5403ba8a200f42d78983000a16e400480190b0a3714aef804908e600d449c80e521f60322002c03d003200ec6e29451132e1614265836b2bbe16bc00c803b1b8a51440118983132e041428d8001014a051416b8939040a027400280c923560be4167403d803200ec6e2945100460004315965d00923b3c626861706da00d41f0803d132e012c06395df012a053c10280790ef100f6000803b00325144626803507c227541b6862b0c2e3b3c024965d007a0414aef809505ba1b6c03c96cb015d00f6000803b0032313401a83e107be597401e803f095e0b5406d8154807f000401d80490916514401a83e113aa008c00d803f022611140b28b6e807b000401d8019006a0f844ea862b0c2e008c01e850512e900f600c803b0002371401a803d0a92))) (q (ReplayFast.packedGroup 4 0x124004848529ca18e431b80530956346c02a80eb16410026002922d25823ec412c8020800f000c01185270046000c2948005001a07b400080ad012630cc61d8c3d0d36046a002c0050002001c1da816d017a16dc2dd9690800f000411f80050092001c2488035076e37f4002400780060014003812f0b01001e024800b000e0a6414d80011d9e00140018011002616842db85af0b76003c00484ad085625540234009800a0b6c00184f7009211cc00083490bea00244c190fb0e363d148ad9145018a106a009c00505b6012423980010c56240406686170692124c9a9898311ed004600083f7091e00ac04081b5076e00d2005c001156616e41994007800a001c3a0829d024a028a003c001000a0a840ea807128ba0292002c003000a000405880248007000400180072cba06f400580230002104c6cf400b800651440144007800616dc2dd80288007001c00089d90b765974767862b0c2e000c11f84ab0ea9000e00a803500060edcb90800b0045000e00380030046044c9d884448007000c2ac800100220d240038ecf2de600d41e982db1f624b0c916929b2582079c12c86eb10ea1ff41ad4011800e00042dd862b0c2e013a003c001189a004c00b8051006a000429584c907620edc00882050262001a008c1fd0022257c74c82ac800f) (q (ReplayFast.packedGroup 1 0x149c0014001800a0004004802f000e000400e8019075e008c028851b000613040f693fd2c3a129402d869b038602ea004c0050002007400380230a36) (ReplayFast.packedGroup 0 0x11980010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36996 : (runProg 6 (evenMask 217) (s36996,get4 s36996 0) p36996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h46 h48 h68 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z6936,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4630,(R Z7635 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,(R Z5338 u86 86),Z1737,Z1737⟩,⟨(R Z2697 u84 84),Z6200,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R Z7070 u92 92),(R u65 Z226 65)⟩,⟨(R Z1097 u24 24),Z4824,(R Z7751 u104 104),(R Z1097 u24 24)⟩,⟨(R u118 Z1956 118),(R Z5531 u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2946 113),(R Z6460 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4190 u84 84) u86 86),Z7197,(R u65 Z434 65)⟩,⟨Z1307,Z5112,Z1307,Z1307⟩,⟨(R Z2215 u47 47),(R Z5731 u126 126),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3111,Z6708,Z3111,Z3111⟩⟩,⟨⟨Z682,Z4372,Z7343,Z682⟩,⟨Z1495,(R Z5236 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6000 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z6828 u68 68) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z6977 u92 92),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4700,(R (R Z7656 u46 46) u92 92),(R (R Z912 u84 84) u86 86)⟩,⟨Z1798,(R Z5364 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6244,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z269,Z3879,(R Z7112 u92 92),Z269⟩,⟨Z1181,(R (R Z4867 u36 36) u126 126),(R Z7783 u46 46),Z1181⟩,⟨Z2015,Z5557,Z2015,Z2015⟩,⟨Z2981,(R Z6518 u46 46),Z2981,Z2981⟩⟩,⟨⟨(R Z483 u12 12),(R Z4242 u84 84),(R (R Z7231 u92 92) u104 104),(R Z483 u12 12)⟩,⟨Z1339,(R Z5149 u36 36),Z1339,Z1339⟩,⟨(R u48 Z2248 48),(R (R Z5772 u36 36) u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3166 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,(R Z4444 u106 106),(R Z7411 u92 92),Z712⟩,⟨Z1513,(R Z5260 u84 84),Z1513,Z1513⟩,⟨Z2541,Z6052,Z2541,Z2541⟩,⟨Z3397,(R Z6855 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,Z7000,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z4768 u84 84) u86 86),(R Z7686 u92 92),(R Z966 u84 84)⟩,⟨(R Z1865 u104 104),(R Z5384 u86 86),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2826 63),Z6290,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z4008,(R Z7133 u46 46),Z300⟩,⟨Z1261,(R (R Z5057 u84 84) u86 86),(R (R Z7827 u46 46) u104 104),Z1261⟩,⟨(R u48 Z2050 48),(R Z5601 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R Z6556 u46 46),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4292 u86 86),Z7254,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1392 u92 92),(R (R Z5194 u84 84) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2329,(R Z5817 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z6754 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,Z7441,(R u15 Z732 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5279 u84 84),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2577 113),Z6106,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,(R (R Z6878 u46 46) u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7031 u46 46),(R u65 Z129 65)⟩,⟨Z1027,(R Z4788 u86 86),Z7724,Z1027⟩,⟨Z1906,(R Z5409 u86 86),Z1906,Z1906⟩,⟨(R (R Z2885 u24 24) u54 54),Z6406,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z353,Z4130,(R Z7163 u46 46),Z353⟩,⟨Z1291,(R Z5077 u86 86),Z1291,Z1291⟩,⟨Z2139,(R Z5664 u36 36),Z2139,Z2139⟩,⟨Z3073,(R Z6616 u46 46),Z3073,Z3073⟩⟩,⟨⟨Z618,Z4334,(R Z7283 u46 46),Z618⟩,⟨Z1456,(R Z5214 u84 84),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5957 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4552 u126 126),(R Z7581 u104 104),(R u79 Z754 79)⟩,⟨(R u88 Z1647 88),(R Z5305 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2658,Z6160,Z2658,Z2658⟩,⟨Z3536,Z6911,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z6942 u46 46),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4644,(R Z7640 u92 92),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1760 u106 106),(R Z5343 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2712 49),(R Z6208 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7079,(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4838,Z7758,(R (R Z1102 u24 24) u54 54)⟩,⟨(R u118 Z1960 118),Z5540,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2955 113),(R Z6472 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4202 u84 84),(R Z7215 u92 92),(R u65 Z446 65)⟩,⟨Z1321,Z5127,Z1321,Z1321⟩,⟨Z2224,(R Z5752 u126 126),Z2224,Z2224⟩,⟨(R Z3120 u92 92),(R (R Z6719 u68 68) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z695 u46 46),Z4388,(R Z7355 u104 104),(R Z695 u46 46)⟩,⟨Z1500,(R Z5244 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R Z6008 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3335,(R (R Z6832 u68 68) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z6982,(R u65 Z34 65)⟩,⟨Z917,(R Z4728 u126 126),(R (R Z7663 u46 46) u92 92),Z917⟩,⟨Z1808,(R Z5370 u86 86),Z1808,Z1808⟩,⟨(R (R u118 Z2800 118) u126 126),Z6252,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z277,Z3885,(R Z7117 u92 92),Z277⟩,⟨(R u88 Z1228 88),Z4877,(R Z7797 u104 104),(R u88 Z1228 88)⟩,⟨(R Z2025 u104 104),Z5563,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2988,Z6532,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z488 76),(R Z4254 u86 86),(R Z7237 u92 92),(R u76 Z488 76)⟩,⟨Z1344,(R (R Z5156 u36 36) u126 126),Z1344,Z1344⟩,⟨(R u76 Z2278 76),(R Z5780 u36 36),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3201 u46 46) u54 54),(R Z6740 u68 68),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩⟩,⟨⟨Z716,Z4460,(R Z7424 u92 92),Z716⟩,⟨Z1517,(R Z5265 u84 84),Z1517,Z1517⟩,⟨(R u49 Z2549 49),Z6060,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z6860 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7009 u104 104),(R u65 Z70 65)⟩,⟨Z973,(R Z4772 u84 84),Z7696,Z973⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5389 u86 86) u126 126),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6302 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4024 u106 106),Z7139,(R u15 Z318 15)⟩,⟨Z1267,(R Z5061 u84 84),(R Z7837 u46 46),Z1267⟩,⟨Z2087,(R Z5614 u36 36),Z2087,Z2087⟩,⟨(R u63 Z3037 63),Z6568,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4303 u86 86),Z7262,(R u79 Z551 79)⟩,⟨Z1398,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1398,Z1398⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z6760 u46 46) u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4516 u36 36),(R (R Z7470 u46 46) u104 104),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5284 u84 84) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6122 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z6889 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3765,Z7040,(R (R Z163 u12 12) u36 36)⟩,⟨Z1049,(R (R Z4792 u86 86) u106 106),Z7731,Z1049⟩,⟨Z1918,Z5418,Z1918,Z1918⟩,⟨(R u118 Z2896 118),Z6414,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z378 u24 24),Z4142,Z7173,(R Z378 u24 24)⟩,⟨Z1295,(R (R Z5081 u86 86) u106 106),Z1295,Z1295⟩,⟨Z2146,(R Z5690 u106 106),Z2146,Z2146⟩,⟨Z3085,(R (R Z6640 u46 46) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z645 79),(R Z4342 u106 106),(R Z7289 u46 46),(R u79 Z645 79)⟩,⟨Z1471,(R Z5222 u84 84),Z1471,Z1471⟩,⟨(R u48 (R (R Z2476 u46 46) u47 47) 48),(R Z5964 u68 68),(R u48 (R (R Z2476 u46 46) u47 47) 48),(R u48 (R (R Z2476 u46 46) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6792 u68 68),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4572 u36 36),Z7596,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5313 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6172,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3553,Z6916,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z6964 u104 104),(R u65 Z20 65)⟩,⟨Z864,(R Z4656 u106 106),(R Z7646 u92 92),Z864⟩,⟨Z1765,(R Z5352 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z6220 u46 46),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3864,(R Z7100 u104 104),Z247⟩,⟨(R Z1154 u24 24),Z4857,(R Z7765 u46 46),(R Z1154 u24 24)⟩,⟨(R u118 Z1970 118),(R (R Z5544 u36 36) u106 106),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2965,(R Z6482 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4212 u84 84),(R Z7220 u104 104),(R u65 Z452 65)⟩,⟨Z1331,Z5136,Z1331,Z1331⟩,⟨Z2236,(R Z5758 u36 36),Z2236,Z2236⟩,⟨Z3124,(R (R Z6724 u68 68) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z703,Z4416,(R Z7378 u104 104),Z703⟩,⟨Z1504,(R Z5249 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2533 113),(R Z6020 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z6838 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z6986,(R u1 Z38 1)⟩,⟨Z937,Z4754,(R (R Z7672 u92 92) u104 104),Z937⟩,⟨Z1813,(R (R Z5374 u36 36) u86 86),Z1813,Z1813⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6262,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z288,Z3978,(R Z7121 u104 104),Z288⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4883 u106 106),Z7807,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 Z2032 48),(R Z5570 u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2995,Z6540,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z499 76),(R Z4262 u86 86),(R Z7241 u104 104),(R u76 Z499 76)⟩,⟨Z1367,Z5162,Z1367,Z1367⟩,⟨Z2312,(R Z5789 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3233 63),(R (R Z6744 u46 46) u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z720,(R Z4476 u36 36),(R Z7431 u92 92),Z720⟩,⟨Z1527,(R (R Z5269 u36 36) u84 84),Z1527,Z1527⟩,⟨(R u113 Z2569 113),Z6080,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3455,(R (R (R Z6865 u46 46) u68 68) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7017 u104 104),(R u1 Z91 1)⟩,⟨Z980,(R Z4776 u84 84),Z7704,Z980⟩,⟨Z1885,(R (R Z5396 u86 86) u126 126),Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z6310,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4044,Z7151,(R u79 Z334 79)⟩,⟨Z1282,(R (R Z5066 u84 84) u106 106),(R Z7845 u46 46),Z1282⟩,⟨Z2105,(R Z5635 u106 106),Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z6588 u46 46),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4312 u86 86) u126 126),Z7269,(R u76 Z595 76)⟩,⟨Z1405,(R (R Z5202 u84 84) u86 86),Z1405,Z1405⟩,⟨Z2347,(R Z5838 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4528 u106 106),(R Z7485 u46 46),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5291 u84 84) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,Z6901,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3794,(R Z7046 u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1071 u86 86),(R Z4803 u36 36),Z7740,(R Z1071 u86 86)⟩,⟨Z1923,(R (R Z5472 u36 36) u126 126),Z1923,Z1923⟩,⟨Z2912,Z6440,Z2912,Z2912⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4152 u36 36),Z7183,(R (R Z401 u68 68) u104 104)⟩,⟨Z1299,(R Z5086 u86 86),Z1299,Z1299⟩,⟨Z2156,(R (R Z5710 u36 36) u106 106),Z2156,Z2156⟩,⟨Z3092,(R Z6660 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z656 79),Z4350,Z7331,(R u79 Z656 79)⟩,⟨Z1481,(R Z5226 u84 84),Z1481,Z1481⟩,⟨(R u49 Z2509 49),(R Z5978 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4593 u106 106),(R (R Z7614 u46 46) u104 104),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5317 u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2679,Z6184,Z2679,Z2679⟩,⟨Z3572,(R Z6925 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z6972 u92 92),(R u65 Z24 65)⟩,⟨Z887,(R (R Z4672 u106 106) u126 126),(R Z7651 u92 92),Z887⟩,⟨(R Z1788 u36 36),(R Z5360 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6232,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z261,Z3874,(R Z7108 u92 92),Z261⟩,⟨(R u88 Z1161 88),(R (R Z4861 u36 36) u106 106),(R Z7776 u104 104),(R u88 Z1161 88)⟩,⟨Z1980,(R Z5549 u36 36),Z1980,Z1980⟩,⟨Z2976,Z6494,Z2976,Z2976⟩⟩,⟨⟨Z478,(R (R Z4226 u84 84) u106 106),(R Z7227 u92 92),Z478⟩,⟨(R Z1335 u92 92),(R Z5141 u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2241,(R Z5766 u36 36),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z6730 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,Z4428,(R Z7388 u46 46),Z707⟩,⟨Z1509,(R Z5256 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6034,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z6847 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z6991,(R u1 Z42 1)⟩,⟨Z961,Z4760,(R Z7679 u92 92),Z961⟩,⟨Z1846,(R (R Z5379 u36 36) u86 86),Z1846,Z1846⟩,⟨(R u63 Z2815 63),Z6276,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4000,Z7127,(R Z296 u86 86)⟩,⟨Z1236,(R (R Z4888 u106 106) u126 126),(R Z7822 u104 104),Z1236⟩,⟨Z2040,Z5584,Z2040,Z2040⟩,⟨(R (R Z3014 u106 106) u126 126),Z6546,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4276 u36 36) u86 86),Z7247,(R u15 Z525 15)⟩,⟨Z1387,(R Z5171 u126 126),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5800 u106 106),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u63 Z3241 63),(R Z6749 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4486 u106 106),Z7436,(R u15 Z726 15)⟩,⟨(R Z1547 u86 86),(R (R Z5275 u36 36) u84 84),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6098,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3462,(R Z6871 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7023 u46 46),(R u1 Z104 1)⟩,⟨Z990,(R Z4781 u84 84),(R Z7715 u104 104),Z990⟩,⟨Z1897,(R (R Z5401 u86 86) u106 106),Z1897,Z1897⟩,⟨(R (R Z2881 u24 24) u54 54),Z6338,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4125 u86 86),(R Z7157 u104 104),(R u79 Z343 79)⟩,⟨Z1287,(R Z5073 u86 86),Z1287,Z1287⟩,⟨(R Z2133 u106 106),(R Z5656 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),Z6598,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4322,(R (R Z7274 u46 46) u104 104),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1418 u12 12),(R (R (R Z5207 u84 84) u86 86) u126 126),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z5851 u106 106) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨(R u127 Z3263 127),(R Z6774 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4542,(R Z7573 u92 92),(R u79 Z750 79)⟩,⟨Z1629,(R (R (R Z5297 u84 84) u106 106) u126 126),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3530,Z6907,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3826,Z7057,(R u1 Z207 1)⟩,⟨Z1081,Z4817,Z7747,Z1081⟩,⟨Z1931,(R Z5514 u106 106),Z1931,Z1931⟩,⟨(R u49 Z2930 49),(R Z6450 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4178,Z7191,(R u1 Z414 1)⟩,⟨Z1303,Z5104,Z1303,Z1303⟩,⟨Z2191,(R Z5718 u106 106),Z2191,Z2191⟩,⟨Z3100,Z6680,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z660 79),Z4362,(R Z7338 u92 92),(R u79 Z660 79)⟩,⟨Z1491,(R Z5232 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R Z5992 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R (R Z6823 u68 68) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R Z4620 u126 126),(R Z7629 u46 46),(R u79 Z787 79)⟩,⟨(R Z1733 u36 36),(R Z5329 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2690,Z6192,Z2690,Z2690⟩,⟨Z3582,Z6931,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z6939 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R (R Z7636 u92 92) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1750,(R (R Z5339 u86 86) u126 126),Z1750,Z1750⟩,⟨(R Z2698 u84 84),Z6202,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,Z7071,(R u65 Z227 65)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4827,(R Z7753 u104 104),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1957,(R Z5532 u36 36),Z1957,Z1957⟩,⟨(R u113 Z2947 113),(R Z6464 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4194 u84 84),(R Z7198 u46 46),(R u65 Z437 65)⟩,⟨Z1308,Z5113,Z1308,Z1308⟩,⟨Z2217,(R Z5735 u106 106),Z2217,Z2217⟩,⟨Z3114,(R Z6713 u68 68),Z3114,Z3114⟩⟩,⟨⟨Z688,Z4374,(R Z7346 u104 104),Z688⟩,⟨Z1496,(R (R Z5237 u36 36) u84 84),Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R (R Z6002 u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6829 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R (R Z6978 u46 46) u92 92),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4704,(R Z7659 u92 92),(R (R Z913 u84 84) u86 86)⟩,⟨Z1799,(R (R Z5366 u86 86) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R Z6246 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z270,Z3880,(R Z7113 u92 92),Z270⟩,⟨(R u88 Z1216 88),Z4868,Z7786,(R u88 Z1216 88)⟩,⟨Z2016,(R Z5558 u126 126),Z2016,Z2016⟩,⟨Z2984,(R Z6520 u46 46),Z2984,Z2984⟩⟩,⟨⟨Z484,(R Z4246 u84 84),(R Z7233 u92 92),Z484⟩,⟨(R Z1340 u92 92),(R (R Z5150 u36 36) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u48 Z2254 48),(R (R (R Z5773 u36 36) u106 106) u126 126),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3175 u126 126),(R Z6737 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z713,Z4448,(R Z7419 u46 46),Z713⟩,⟨Z1514,(R (R Z5261 u84 84) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R Z6054 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z6857 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,(R Z7002 u104 104),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z4769 u84 84),(R Z7690 u104 104),(R Z967 u84 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5385 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2834 127),Z6292,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4009 u36 36),Z7134,(R u15 Z308 15)⟩,⟨Z1262,(R Z5058 u84 84),(R (R Z7829 u46 46) u104 104),Z1262⟩,⟨(R Z2053 u36 36),Z5606,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3023 63),Z6558,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4294 u86 86),Z7256,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,(R (R Z5195 u84 84) u86 86),Z1393,Z1393⟩,⟨Z2331,(R Z5820 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R Z6756 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4508,(R Z7446 u104 104),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5280 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩,⟨Z3493,(R (R Z6880 u46 46) u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7033 u46 46),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z4789 u36 36) u86 86),Z7726,Z1038⟩,⟨Z1911,(R Z5415 u86 86),Z1911,Z1911⟩,⟨(R u118 Z2886 118),Z6408,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z366,Z4132,(R Z7167 u46 46),Z366⟩,⟨Z1292,(R (R Z5078 u36 36) u86 86),Z1292,Z1292⟩,⟨Z2140,(R Z5669 u36 36),Z2140,Z2140⟩,⟨Z3075,Z6618,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z621 15),Z4336,Z7284,(R u15 Z621 15)⟩,⟨Z1464,(R Z5219 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6782 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4560 u36 36),(R Z7584 u46 46),(R u79 Z755 79)⟩,⟨(R Z1655 u92 92),(R Z5310 u84 84),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2665,Z6166,Z2665,Z2665⟩,⟨Z3538,Z6912,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z6943,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4646 u126 126),(R Z7642 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1761,(R (R Z5345 u86 86) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2713 49),Z6210,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7081,(R u65 Z238 65)⟩,⟨Z1129,(R Z4842 u106 106),(R Z7759 u46 46),Z1129⟩,⟨(R u118 Z1967 118),(R Z5541 u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2956 113),(R Z6474 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),Z7216,(R u65 Z447 65)⟩,⟨Z1322,(R Z5128 u36 36),Z1322,Z1322⟩,⟨Z2225,(R Z5753 u36 36),Z2225,Z2225⟩,⟨(R Z3121 u92 92),(R Z6720 u68 68),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4396 u106 106),Z7356,(R Z696 u46 46)⟩,⟨Z1501,(R Z5245 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2530 113),(R (R Z6013 u46 46) u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6834 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z6983,Z35⟩,⟨Z922,(R Z4732 u126 126),(R (R Z7668 u92 92) u104 104),Z922⟩,⟨Z1809,(R Z5371 u86 86),Z1809,Z1809⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6254,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z282,Z3886,Z7118,Z282⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4878,(R (R Z7799 u46 46) u104 104),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z5564,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2989,Z6534,Z2989,Z2989⟩⟩,⟨⟨Z491,(R Z4258 u86 86),Z7238,Z491⟩,⟨Z1356,Z5157,Z1356,Z1356⟩,⟨(R u76 Z2288 76),(R Z5786 u36 36),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3202 u46 46) u54 54),(R (R Z6741 u68 68) u104 104),(R (R Z3202 u46 46) u54 54),(R (R Z3202 u46 46) u54 54)⟩⟩,⟨⟨Z717,(R Z4468 u126 126),(R (R Z7427 u92 92) u104 104),Z717⟩,⟨Z1518,(R Z5266 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2550 49),Z6062,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z6862 u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7012 u46 46),(R u65 Z71 65)⟩,⟨Z974,(R Z4773 u84 84),(R Z7698 u104 104),Z974⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5390 u86 86) u106 106),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6304 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,Z7142,(R u15 Z320 15)⟩,⟨Z1268,(R Z5062 u84 84),(R Z7839 u46 46),Z1268⟩,⟨Z2095,(R Z5615 u36 36),Z2095,Z2095⟩,⟨(R u127 Z3045 127),Z6572,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4306 u86 86),(R Z7265 u104 104),(R u79 Z555 79)⟩,⟨Z1399,(R (R Z5199 u84 84) u86 86),Z1399,Z1399⟩,⟨Z2343,(R Z5827 u126 126),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z6761 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4520,(R Z7471 u104 104),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5285 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6124 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,(R Z7041 u92 92),(R Z164 u36 36)⟩,⟨Z1063,(R Z4796 u86 86),(R Z7734 u104 104),Z1063⟩,⟨Z1919,Z5429,Z1919,Z1919⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6416,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R Z379 u24 24),Z4144,(R Z7176 u92 92),(R Z379 u24 24)⟩,⟨Z1296,(R Z5082 u86 86),Z1296,Z1296⟩,⟨Z2150,(R (R Z5692 u106 106) u126 126),Z2150,Z2150⟩,⟨Z3086,(R Z6642 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),(R Z4344 u106 106),Z7291,(R u79 Z646 79)⟩,⟨Z1478,(R Z5223 u84 84),Z1478,Z1478⟩,⟨(R u48 (R (R Z2477 u46 46) u47 47) 48),(R Z5966 u68 68),(R u48 (R (R Z2477 u46 46) u47 47) 48),(R u48 (R (R Z2477 u46 46) u47 47) 48)⟩,⟨(R u63 Z3273 63),(R (R Z6811 u68 68) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4578 u36 36),Z7604,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6174,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3557,Z6917,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z6967 u46 46),(R u65 Z21 65)⟩,⟨Z875,(R Z4662 u106 106),(R Z7647 u92 92),Z875⟩,⟨Z1782,(R (R Z5353 u36 36) u86 86),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6222,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z249,Z3866,Z7101,Z249⟩,⟨(R u88 Z1156 88),(R Z4858 u126 126),Z7767,(R u88 Z1156 88)⟩,⟨(R Z1972 u104 104),(R Z5545 u36 36),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2966,(R Z6484 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z455,(R (R Z4214 u36 36) u84 84),(R Z7223 u46 46),Z455⟩,⟨Z1332,(R Z5137 u126 126),Z1332,Z1332⟩,⟨Z2237,(R (R Z5761 u36 36) u106 106),Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R Z6726 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,(R Z4420 u126 126),(R (R Z7379 u46 46) u104 104),Z704⟩,⟨Z1505,(R (R Z5251 u84 84) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2534 113),(R Z6026 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R Z6841 u68 68) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z6987,(R u1 Z39 1)⟩,⟨Z940,Z4757,(R Z7673 u92 92),Z940⟩,⟨Z1814,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1814,Z1814⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6264,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z291,(R Z3982 u84 84),Z7122,Z291⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4884 u106 106),(R Z7814 u46 46),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2034,(R (R Z5571 u106 106) u126 126),Z2034,Z2034⟩,⟨Z3006,(R Z6541 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z502,(R Z4266 u86 86),Z7243,Z502⟩,⟨Z1381,Z5163,Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5796 u106 106),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u63 Z3234 63),(R Z6745 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z721,Z4480,(R Z7433 u92 92),Z721⟩,⟨Z1529,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1529,Z1529⟩,⟨(R u113 Z2570 113),(R Z6088 u46 46),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R (R Z6866 u68 68) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R (R Z7018 u46 46) u104 104),(R u1 Z92 1)⟩,⟨Z984,(R (R Z4777 u84 84) u106 106),(R Z7708 u46 46),Z984⟩,⟨Z1893,(R (R Z5397 u86 86) u106 106),Z1893,Z1893⟩,⟨(R u127 Z2852 127),Z6312,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4046 u126 126),(R Z7152 u104 104),(R u79 Z335 79)⟩,⟨Z1283,(R Z5070 u84 84),Z7847,Z1283⟩,⟨Z2108,(R Z5636 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6590,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4314,Z7271,(R u76 Z604 76)⟩,⟨Z1407,(R (R Z5203 u84 84) u86 86),Z1407,Z1407⟩,⟨Z2383,(R Z5840 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3259 127),(R Z6768 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4532,Z7487,(R u79 Z747 79)⟩,⟨Z1606,(R (R Z5292 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6136,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z6904,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3799,(R Z7049 u46 46),Z194⟩,⟨(R Z1072 u86 86),Z4813,(R Z7741 u104 104),(R Z1072 u86 86)⟩,⟨Z1924,Z5509,Z1924,Z1924⟩,⟨(R u49 Z2920 49),Z6445,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4158,(R Z7184 u46 46),Z406⟩,⟨Z1300,(R (R Z5087 u86 86) u126 126),Z1300,Z1300⟩,⟨(R Z2159 u46 46),(R Z5714 u36 36),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3094,Z6664,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),Z4352,(R Z7332 u92 92),(R u79 Z657 79)⟩,⟨Z1482,(R Z5227 u84 84),Z1482,Z1482⟩,⟨(R u49 Z2510 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4596 u106 106),(R Z7617 u104 104),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,(R Z6186 u92 92),Z2681,Z2681⟩,⟨Z3575,Z6927,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z6973 u92 92),(R u65 Z25 65)⟩,⟨Z888,Z4676,(R (R Z7653 u92 92) u104 104),Z888⟩,⟨(R Z1789 u36 36),(R Z5361 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6234,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,Z3875,(R Z7109 u92 92),Z262⟩,⟨(R u88 Z1162 88),(R Z4863 u36 36),(R (R Z7778 u46 46) u104 104),(R u88 Z1162 88)⟩,⟨Z1989,(R (R Z5550 u36 36) u126 126),Z1989,Z1989⟩,⟨Z2977,Z6496,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4228 u84 84) u106 106),(R Z7228 u92 92),(R Z480 u12 12)⟩,⟨(R Z1336 u92 92),Z5146,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2242,(R (R Z5767 u36 36) u126 126),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z6731 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R Z4432 u36 36),Z7389,Z708⟩,⟨Z1510,(R (R Z5257 u84 84) u126 126),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6036,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R Z6851 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z6994 u104 104),(R u1 Z43 1)⟩,⟨Z963,(R Z4761 u106 106),(R Z7681 u92 92),Z963⟩,⟨Z1847,(R (R Z5380 u36 36) u86 86),Z1847,Z1847⟩,⟨(R u63 Z2820 63),(R Z6278 u46 46),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4002,Z7128,(R Z297 u86 86)⟩,⟨Z1247,Z4891,(R (R Z7823 u46 46) u104 104),Z1247⟩,⟨(R u48 Z2044 48),(R Z5586 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3015 u106 106),Z6550,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4280 u86 86),Z7249,(R u15 Z530 15)⟩,⟨(R Z1388 u92 92),(R Z5175 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2326,(R (R Z5801 u106 106) u126 126),Z2326,Z2326⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6751 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4488 u106 106),(R Z7437 u104 104),(R u15 Z727 15)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R (R Z5276 u36 36) u84 84) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6100,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3465,(R Z6873 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7026,(R u65 Z126 65)⟩,⟨Z1023,(R Z4782 u84 84),(R Z7717 u104 104),Z1023⟩,⟨Z1899,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1899,Z1899⟩,⟨(R (R Z2882 u24 24) u54 54),Z6348,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4126 u86 86),(R Z7159 u46 46),(R u79 Z344 79)⟩,⟨Z1288,(R Z5074 u86 86),Z1288,Z1288⟩,⟨(R Z2134 u106 106),Z5661,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4326,(R Z7275 u104 104),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R Z1420 u12 12),(R Z5209 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z5872 u126 126),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨(R u63 Z3265 63),(R (R Z6775 u46 46) u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4544,(R (R Z7574 u46 46) u92 92),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z5300 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6150,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,Z6908,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3827,Z7058,(R u1 Z213 1)⟩,⟨Z1082,Z4818,(R Z7748 u104 104),Z1082⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨(R u49 Z2932 49),(R Z6452 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4184,Z7192,(R u1 Z415 1)⟩,⟨Z1304,(R Z5105 u36 36),Z1304,Z1304⟩,⟨(R Z2210 u47 47),Z5723,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3105,(R Z6692 u46 46),Z3105,Z3105⟩⟩,⟨⟨Z669,Z4364,(R (R Z7339 u46 46) u92 92),Z669⟩,⟨Z1492,(R Z5233 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2515 49),(R Z5994 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R (R Z6824 u68 68) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4622 u106 106),Z7631,(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1734 u36 36),(R (R Z5330 u36 36) u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2694,Z6194,Z2694,Z2694⟩,⟨Z3585,Z6933,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z6940,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4640,(R Z7638 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1751,(R Z5341 u86 86),Z1751,Z1751⟩,⟨(R Z2699 u84 84),Z6204,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7073,(R u65 Z232 65)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z4831 u106 106),(R Z7755 u46 46),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u118 Z1958 118),Z5533,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2952 113),(R (R Z6468 u92 92) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4196 u84 84),Z7199,(R u65 Z440 65)⟩,⟨Z1319,(R Z5114 u126 126),Z1319,Z1319⟩,⟨Z2218,(R Z5736 u106 106),Z2218,Z2218⟩,⟨Z3118,(R Z6714 u68 68),Z3118,Z3118⟩⟩,⟨⟨Z692,Z4380,(R Z7349 u46 46),Z692⟩,⟨Z1497,(R Z5238 u84 84),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R (R Z6004 u68 68) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6830 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z6979 u92 92),(R u65 Z31 65)⟩,⟨(R Z914 u84 84),(R Z4708 u126 126),(R (R Z7660 u92 92) u104 104),(R Z914 u84 84)⟩,⟨Z1800,(R Z5367 u86 86),Z1800,Z1800⟩,⟨(R u118 Z2782 118),(R Z6248 u92 92),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z272,Z3881,(R (R Z7114 u46 46) u92 92),Z272⟩,⟨(R u88 Z1217 88),(R Z4869 u106 106),(R Z7791 u46 46),(R u88 Z1217 88)⟩,⟨Z2019,(R Z5559 u106 106),Z2019,Z2019⟩,⟨Z2986,Z6524,Z2986,Z2986⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4250 u84 84) u126 126),(R (R Z7234 u46 46) u92 92),(R Z485 u12 12)⟩,⟨Z1341,(R Z5154 u36 36),Z1341,Z1341⟩,⟨Z2276,(R Z5776 u36 36),Z2276,Z2276⟩,⟨(R (R Z3198 u46 46) u54 54),(R Z6738 u68 68),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩⟩,⟨⟨Z714,Z4450,Z7422,Z714⟩,⟨Z1515,(R Z5262 u84 84),Z1515,Z1515⟩,⟨(R u49 Z2544 49),(R Z6056 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z6858 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,Z7006,(R u65 Z68 65)⟩,⟨Z969,(R Z4770 u84 84),(R Z7693 u46 46),Z969⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5387 u86 86),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 Z2837 127),Z6298,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4012 u36 36),Z7136,(R u15 Z309 15)⟩,⟨Z1264,(R Z5059 u84 84),(R Z7831 u104 104),Z1264⟩,⟨Z2083,(R Z5607 u126 126),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6560,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4296 u86 86),(R Z7258 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R (R Z5196 u84 84) u86 86),Z1395,Z1395⟩,⟨Z2340,(R Z5821 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R Z6757 u68 68) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4510 u126 126),Z7452,(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6112,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z6882 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3763,Z7035,(R Z139 u68 68)⟩,⟨Z1046,(R Z4790 u86 86),(R Z7727 u46 46),Z1046⟩,⟨Z1912,(R (R Z5416 u86 86) u126 126),Z1912,Z1912⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6410,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z4138,(R Z7169 u46 46),(R Z374 u24 24)⟩,⟨Z1293,(R Z5079 u86 86),Z1293,Z1293⟩,⟨Z2144,(R (R Z5671 u36 36) u126 126),Z2144,Z2144⟩,⟨Z3080,Z6620,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z622 15),Z4338,Z7286,(R u15 Z622 15)⟩,⟨Z1469,(R Z5220 u84 84),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6789 u46 46) u68 68),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4564 u36 36) u106 106),Z7587,(R u79 Z757 79)⟩,⟨Z1659,(R (R Z5311 u84 84) u126 126),Z1659,Z1659⟩,⟨Z2669,Z6168,Z2669,Z2669⟩,⟨Z3540,(R Z6913 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z6945,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4648 u126 126),(R Z7644 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u106 106),(R Z5349 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2717 49),Z6212,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z7095 u92 92),(R u65 Z239 65)⟩,⟨Z1142,(R Z4849 u36 36),Z7762,Z1142⟩,⟨Z1968,(R Z5542 u36 36),Z1968,Z1968⟩,⟨(R u113 Z2958 113),(R Z6476 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4208 u84 84),Z7217,(R u65 Z449 65)⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨Z2230,(R (R Z5754 u36 36) u106 106),Z2230,Z2230⟩,⟨(R Z3122 u92 92),(R Z6721 u68 68),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z697 u46 46),Z4400,(R Z7358 u46 46),(R Z697 u46 46)⟩,⟨Z1502,(R (R Z5246 u84 84) u126 126),Z1502,Z1502⟩,⟨(R u113 Z2531 113),(R (R Z6016 u46 46) u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R Z6835 u46 46) u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z6984,(R u1 Z36 1)⟩,⟨Z934,(R Z4751 u84 84),(R (R (R Z7669 u46 46) u92 92) u104 104),Z934⟩,⟨Z1810,(R (R Z5372 u86 86) u126 126),Z1810,Z1810⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6256,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z284,(R Z3946 u106 106),Z7119,Z284⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4881,(R Z7802 u104 104),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5565 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2990,Z6536,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z496 76),(R Z4259 u86 86),Z7239,(R u76 Z496 76)⟩,⟨Z1364,(R Z5158 u106 106),Z1364,Z1364⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5787 u36 36) u126 126),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R (R Z3203 u46 46) u54 54),(R Z6742 u68 68),(R (R Z3203 u46 46) u54 54),(R (R Z3203 u46 46) u54 54)⟩⟩,⟨⟨Z718,Z4470,(R Z7429 u92 92),Z718⟩,⟨Z1519,(R (R Z5267 u84 84) u126 126),Z1519,Z1519⟩,⟨(R u49 Z2551 49),Z6064,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R (R Z6863 u68 68) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3718,Z7015,(R Z87 u68 68)⟩,⟨Z978,(R (R Z4774 u36 36) u84 84),Z7700,Z978⟩,⟨Z1871,(R Z5391 u86 86),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6306,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,Z7144,(R u79 Z328 79)⟩,⟨Z1273,(R (R Z5063 u36 36) u84 84),Z7841,Z1273⟩,⟨Z2096,(R Z5618 u106 106),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4308 u86 86),Z7266,(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5200 u84 84) u86 86),Z1401,Z1401⟩,⟨Z2344,Z5835,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R Z6763 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4522,(R Z7473 u104 104),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6128,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,(R Z6894 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3774,Z7042,(R (R Z165 u12 12) u36 36)⟩,⟨Z1064,(R Z4797 u86 86),Z7735,Z1064⟩,⟨Z1920,(R Z5464 u36 36),Z1920,Z1920⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6436 u46 46),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u88 Z382 88),Z4146,Z7177,(R u88 Z382 88)⟩,⟨Z1297,(R Z5083 u86 86),Z1297,Z1297⟩,⟨Z2151,(R Z5708 u36 36),Z2151,Z2151⟩,⟨Z3087,(R Z6644 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),Z4346,Z7296,(R u79 Z647 79)⟩,⟨Z1479,(R Z5224 u84 84),Z1479,Z1479⟩,⟨(R u48 (R (R Z2478 u46 46) u47 47) 48),(R Z5968 u68 68),(R u48 (R (R Z2478 u46 46) u47 47) 48),(R u48 (R (R Z2478 u46 46) u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6814 u46 46) u68 68),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4580 u36 36),Z7611,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6176,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,(R Z6920 u92 92),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z6970,(R u65 Z22 65)⟩,⟨Z885,(R Z4664 u106 106),(R (R Z7648 u46 46) u92 92),Z885⟩,⟨Z1783,(R Z5354 u86 86),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6224,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z255,Z3868,Z7106,Z255⟩,⟨(R u88 Z1158 88),(R Z4859 u36 36),(R Z7769 u104 104),(R u88 Z1158 88)⟩,⟨Z1977,(R Z5546 u36 36),Z1977,Z1977⟩,⟨Z2968,(R Z6490 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z459,(R (R Z4216 u36 36) u84 84),Z7224,Z459⟩,⟨Z1333,(R Z5138 u36 36),Z1333,Z1333⟩,⟨Z2238,(R Z5763 u36 36),Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R (R Z6727 u46 46) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,Z4424,(R Z7380 u104 104),Z705⟩,⟨Z1507,(R Z5252 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z6028 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z6842 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R Z6988 u46 46),(R u1 Z40 1)⟩,⟨Z941,(R Z4758 u36 36),(R Z7677 u92 92),Z941⟩,⟨Z1815,(R (R Z5376 u36 36) u86 86),Z1815,Z1815⟩,⟨Z2806,(R Z6266 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),(R Z3986 u86 86),(R Z7124 u46 46),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4886 u106 106),(R (R Z7819 u46 46) u104 104),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u48 Z2038 48),Z5575,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6542 u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4270 u86 86),(R Z7244 u46 46),(R Z510 u106 106)⟩,⟨Z1382,(R Z5164 u126 126),Z1382,Z1382⟩,⟨(R (R Z2317 u46 46) u47 47),(R Z5797 u106 106),(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨(R u63 Z3237 63),(R Z6747 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z722,Z4482,Z7434,Z722⟩,⟨Z1532,(R (R Z5272 u36 36) u84 84),Z1532,Z1532⟩,⟨(R u113 Z2571 113),Z6090,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,(R (R Z6868 u68 68) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R Z7019 u104 104),(R u1 Z101 1)⟩,⟨Z985,(R Z4778 u84 84),Z7709,Z985⟩,⟨Z1894,(R (R Z5398 u86 86) u106 106),Z1894,Z1894⟩,⟨Z2859,Z6316,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),(R Z4048 u126 126),(R (R Z7154 u46 46) u104 104),(R u79 Z340 79)⟩,⟨Z1285,(R Z5071 u84 84),(R Z7850 u46 46),Z1285⟩,⟨(R Z2130 u106 106),(R Z5653 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),Z6592,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4318,(R Z7272 u104 104),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1409,(R (R Z5205 u84 84) u86 86),Z1409,Z1409⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z5844 u106 106),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R u127 Z3261 127),(R (R Z6772 u68 68) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4534,(R Z7567 u92 92),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),(R (R Z5295 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z6140,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R Z6905 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3800,Z7052,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z4815,Z7742,(R Z1074 u86 86)⟩,⟨Z1925,Z5510,Z1925,Z1925⟩,⟨(R u49 Z2921 49),Z6446,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4164 u106 106),Z7185,(R u1 Z408 1)⟩,⟨Z1301,(R Z5092 u36 36),Z1301,Z1301⟩,⟨(R Z2162 u46 46),(R Z5715 u36 36),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3096,Z6670,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z658 79),Z4358,(R Z7333 u92 92),(R u79 Z658 79)⟩,⟨Z1483,(R (R Z5228 u84 84) u106 106),Z1483,Z1483⟩,⟨(R u49 Z2511 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u112 112) u126 126),(R (R Z6821 u68 68) u92 92),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4610,Z7622,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5327 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R Z6188 u92 92),Z2684,Z2684⟩,⟨Z3578,(R Z6928 u46 46),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R Z6974 u92 92),(R u65 Z27 65)⟩,⟨Z889,Z4684,(R Z7654 u92 92),Z889⟩,⟨Z1796,(R (R Z5362 u86 86) u126 126),Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6236,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z263,Z3876,(R Z7110 u92 92),Z263⟩,⟨(R u88 Z1165 88),(R Z4865 u36 36),(R Z7779 u104 104),(R u88 Z1165 88)⟩,⟨(R Z2001 u47 47),Z5551,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2978,Z6500,Z2978,Z2978⟩⟩,⟨⟨(R Z481 u12 12),(R Z4234 u84 84),(R Z7229 u92 92),(R Z481 u12 12)⟩,⟨(R Z1337 u92 92),(R Z5147 u126 126),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u48 Z2243 48),(R (R Z5768 u36 36) u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3164 127),(R Z6733 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,Z4436,Z7391,Z710⟩,⟨Z1511,(R (R Z5258 u36 36) u84 84),Z1511,Z1511⟩,⟨(R u113 Z2539 113),Z6038,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R (R Z6852 u46 46) u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z6996,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4765,(R (R Z7682 u46 46) u92 92),(R Z964 u84 84)⟩,⟨Z1852,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1852,Z1852⟩,⟨(R u63 Z2823 63),(R Z6280 u46 46),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4004,Z7129,(R Z298 u86 86)⟩,⟨Z1259,Z4901,(R Z7824 u104 104),Z1259⟩,⟨(R u48 Z2045 48),(R Z5598 u36 36),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6552,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4282 u86 86),(R Z7250 u104 104),(R u15 Z531 15)⟩,⟨(R Z1389 u92 92),(R (R Z5177 u106 106) u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2327,Z5805,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R Z6752 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,Z7439,(R u15 Z728 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5277 u84 84),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2575 113),Z6102,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z6875 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7027 u46 46),(R u65 Z127 65)⟩,⟨Z1025,(R (R Z4783 u84 84) u126 126),(R Z7719 u46 46),Z1025⟩,⟨Z1900,(R Z5405 u86 86),Z1900,Z1900⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6402 u92 92),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4127 u86 86),Z7160,(R u79 Z346 79)⟩,⟨Z1289,(R Z5075 u86 86),Z1289,Z1289⟩,⟨Z2135,(R Z5662 u126 126),Z2135,Z2135⟩,⟨Z3068,(R Z6604 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4328,(R Z7277 u104 104),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1447,(R (R Z5212 u36 36) u84 84),Z1447,Z1447⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z5954 u68 68),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3266 63),(R Z6776 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4548,(R Z7575 u92 92),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R Z5301 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,(R Z6156 u46 46),Z2645,Z2645⟩,⟨Z3533,Z6909,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3829,Z7062,(R u65 Z221 65)⟩,⟨Z1084,(R Z4819 u106 106),(R Z7749 u104 104),Z1084⟩,⟨(R (R Z1948 u46 46) u54 54),Z5521,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u113 Z2940 113),(R Z6454 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4186 u126 126),(R Z7195 u104 104),(R u1 Z423 1)⟩,⟨Z1305,Z5106,Z1305,Z1305⟩,⟨(R Z2212 u47 47),(R Z5724 u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3108,(R Z6700 u46 46),Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4366 u126 126),(R Z7340 u92 92),Z671⟩,⟨Z1493,(R (R Z5234 u84 84) u126 126),Z1493,Z1493⟩,⟨(R u49 Z2518 49),(R Z5996 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R (R (R Z6825 u46 46) u68 68) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4624 u106 106),(R Z7633 u92 92),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1735 u36 36),(R (R Z5333 u86 86) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2695 u84 84),Z6196,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3587,(R Z6934 u92 92),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z6941,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4642,(R (R Z7639 u46 46) u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1759 u106 106),(R (R Z5342 u36 36) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2700,(R Z6206 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3848,Z7076,(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4836,Z7756,(R (R Z1100 u24 24) u54 54)⟩,⟨Z1959,(R Z5535 u106 106),Z1959,Z1959⟩,⟨(R u113 Z2953 113),(R Z6470 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u84 84),Z7201,(R u65 Z441 65)⟩,⟨Z1320,Z5118,Z1320,Z1320⟩,⟨Z2223,(R (R Z5737 u106 106) u126 126),Z2223,Z2223⟩,⟨(R Z3119 u92 92),(R Z6715 u68 68),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4384 u36 36),Z7350,(R Z694 u46 46)⟩,⟨Z1499,(R (R Z5240 u84 84) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z6006 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z6831 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z6981 u92 92),(R u65 Z32 65)⟩,⟨(R Z915 u86 86),Z4724,(R Z7662 u92 92),(R Z915 u86 86)⟩,⟨Z1801,(R Z5368 u86 86),Z1801,Z1801⟩,⟨(R u118 Z2791 118),Z6250,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z275,Z3882,(R Z7115 u92 92),Z275⟩,⟨(R u88 Z1218 88),(R Z4876 u106 106),(R Z7793 u46 46),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),Z5560,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2987,Z6530,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4252 u84 84) u126 126),(R Z7235 u92 92),(R u76 Z486 76)⟩,⟨Z1343,(R Z5155 u36 36),Z1343,Z1343⟩,⟨(R u76 Z2277 76),(R Z5777 u36 36),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3200 u46 46),(R Z6739 u68 68),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z715,Z4452,(R Z7423 u92 92),Z715⟩,⟨Z1516,(R Z5263 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z6058,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z6859 u46 46) u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7008,(R u65 Z69 65)⟩,⟨Z972,(R Z4771 u84 84),Z7694,Z972⟩,⟨(R Z1868 u68 68),(R Z5388 u86 86),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u127 Z2840 127),Z6300,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4020,(R Z7138 u104 104),(R u15 Z315 15)⟩,⟨Z1265,(R Z5060 u84 84),(R Z7833 u46 46),Z1265⟩,⟨Z2084,(R (R Z5610 u36 36) u106 106),Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z6566,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4301 u86 86),Z7260,(R u79 Z550 79)⟩,⟨Z1396,(R (R Z5197 u84 84) u86 86),Z1396,Z1396⟩,⟨Z2341,Z5825,Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z6759 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4512 u126 126),(R Z7468 u104 104),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5283 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z6884,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,Z7038,(R Z162 u12 12)⟩,⟨Z1048,(R Z4791 u86 86),(R Z7729 u46 46),Z1048⟩,⟨Z1913,(R (R Z5417 u86 86) u126 126),Z1913,Z1913⟩,⟨(R u88 Z2892 88),Z6412,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z377 u24 24),Z4140,Z7171,(R Z377 u24 24)⟩,⟨Z1294,(R Z5080 u86 86),Z1294,Z1294⟩,⟨Z2145,(R Z5679 u126 126),Z2145,Z2145⟩,⟨Z3084,Z6628,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z634 15),Z4340,(R Z7287 u46 46),(R u15 Z634 15)⟩,⟨Z1470,(R (R Z5221 u84 84) u126 126),Z1470,Z1470⟩,⟨(R u48 (R (R Z2475 u46 46) u47 47) 48),(R Z5962 u68 68),(R u48 (R (R Z2475 u46 46) u47 47) 48),(R u48 (R (R Z2475 u46 46) u47 47) 48)⟩,⟨(R u63 Z3271 63),(R Z6790 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,(R Z4568 u36 36),(R Z7590 u104 104),Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5312 u84 84) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6170,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3543,Z6914,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z6959 u92 92),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4652 u106 106),(R (R Z7645 u92 92) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5350 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2718 49),(R Z6218 u46 46),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z244,Z3861,Z7096,Z244⟩,⟨(R Z1153 u24 24),(R Z4852 u106 106),(R Z7763 u46 46),(R Z1153 u24 24)⟩,⟨(R u118 Z1969 118),(R Z5543 u36 36),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2961,(R (R Z6480 u46 46) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R Z4210 u84 84),Z7219,(R u65 Z450 65)⟩,⟨Z1324,(R Z5131 u106 106),Z1324,Z1324⟩,⟨Z2235,(R Z5756 u36 36),Z2235,Z2235⟩,⟨(R Z3123 u92 92),(R Z6722 u68 68),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z702,Z4414,Z7361,Z702⟩,⟨Z1503,(R (R Z5248 u36 36) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z6018 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z6836 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z6985 u104 104),(R u1 Z37 1)⟩,⟨Z935,(R Z4752 u86 86),(R (R Z7670 u92 92) u104 104),Z935⟩,⟨Z1812,(R (R Z5373 u36 36) u86 86),Z1812,Z1812⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6260,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z286,(R Z3970 u126 126),Z7120,Z286⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4882 u126 126),(R Z7804 u46 46),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2029,(R Z5569 u106 106),Z2029,Z2029⟩,⟨Z2991,Z6538,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z497 76),(R Z4260 u86 86),Z7240,(R u76 Z497 76)⟩,⟨Z1366,Z5159,Z1366,Z1366⟩,⟨Z2295,(R (R Z5788 u36 36) u126 126),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6743 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,Z4472,(R (R Z7430 u46 46) u92 92),Z719⟩,⟨Z1520,(R (R Z5268 u36 36) u84 84),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6068,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3452,(R (R Z6864 u68 68) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7016 u104 104),Z88⟩,⟨Z979,(R Z4775 u84 84),Z7702,Z979⟩,⟨Z1873,(R Z5394 u86 86),Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z6308,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,Z7146,(R u79 Z331 79)⟩,⟨Z1280,(R Z5064 u84 84),(R Z7843 u46 46),Z1280⟩,⟨Z2104,Z5623,Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6584,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4310 u86 86) u126 126),Z7267,(R u79 Z557 79)⟩,⟨Z1403,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1403,Z1403⟩,⟨Z2345,(R Z5836 u126 126),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z6764 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4524,(R Z7483 u46 46),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5290 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6130,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,Z6900,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3793,Z7045,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1070 u86 86),(R (R Z4798 u86 86) u126 126),(R Z7737 u46 46),(R Z1070 u86 86)⟩,⟨Z1922,(R Z5465 u36 36),Z1922,Z1922⟩,⟨(R u88 Z2903 88),Z6438,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4148,(R Z7181 u104 104),(R u88 Z393 88)⟩,⟨Z1298,(R Z5085 u86 86),Z1298,Z1298⟩,⟨Z2152,(R Z5709 u36 36),Z2152,Z2152⟩,⟨Z3091,(R Z6649 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z648 79),Z4348,Z7304,(R u79 Z648 79)⟩,⟨Z1480,(R (R Z5225 u36 36) u84 84),Z1480,Z1480⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z5970 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3295 127),(R Z6817 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4588 u36 36) u126 126),(R Z7612 u104 104),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6182,Z2678,Z2678⟩,⟨Z3561,Z6921,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z6971 u92 92),(R u65 Z23 65)⟩,⟨Z886,(R Z4668 u106 106),(R Z7649 u92 92),Z886⟩,⟨(R Z1786 u36 36),(R (R Z5356 u86 86) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6230,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z258,Z3873,(R Z7107 u92 92),Z258⟩,⟨(R u88 Z1159 88),(R Z4860 u36 36),Z7775,(R u88 Z1159 88)⟩,⟨Z1978,(R Z5548 u36 36),Z1978,Z1978⟩,⟨Z2971,(R Z6492 u92 92),Z2971,Z2971⟩⟩,⟨⟨Z466,(R Z4222 u84 84),Z7226,Z466⟩,⟨Z1334,Z5139,Z1334,Z1334⟩,⟨Z2240,(R Z5765 u36 36),Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R Z6728 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,Z4426,Z7387,Z706⟩,⟨Z1508,(R Z5255 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z6032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R Z6844 u46 46) u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z6989,(R u1 Z41 1)⟩,⟨Z960,Z4759,(R (R Z7678 u46 46) u92 92),Z960⟩,⟨Z1817,(R (R Z5377 u36 36) u86 86),Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6272,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z295,Z3990,Z7125,Z295⟩,⟨Z1235,(R Z4887 u106 106),(R Z7820 u104 104),Z1235⟩,⟨(R u48 Z2039 48),Z5579,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3013 u126 126),(R Z6544 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z512,(R Z4272 u86 86),Z7245,Z512⟩,⟨Z1383,Z5169,Z1383,Z1383⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5799 u106 106),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u63 Z3238 63),(R Z6748 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z723,Z4484,Z7435,Z723⟩,⟨Z1538,(R (R Z5274 u36 36) u84 84),Z1538,Z1538⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6092,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3460,(R (R Z6870 u46 46) u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R Z7021 u104 104),(R u1 Z103 1)⟩,⟨Z986,(R Z4779 u84 84),(R (R Z7714 u46 46) u104 104),Z986⟩,⟨Z1896,(R (R Z5400 u86 86) u106 106),Z1896,Z1896⟩,⟨(R Z2880 u54 54),(R Z6336 u46 46),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4122 u84 84),(R Z7155 u104 104),(R u79 Z341 79)⟩,⟨Z1286,(R (R Z5072 u84 84) u126 126),Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z5654,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),Z6597,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4320,(R Z7273 u104 104),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1412,(R (R Z5206 u84 84) u86 86),Z1412,Z1412⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5850 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3262 127),(R Z6773 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4536,(R (R Z7571 u92 92) u104 104),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R (R Z5296 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6144 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z6906,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,(R Z7056 u92 92),(R u1 Z201 1)⟩,⟨Z1075,(R Z4816 u36 36),(R Z7744 u46 46),Z1075⟩,⟨Z1928,(R Z5511 u36 36),Z1928,Z1928⟩,⟨(R u49 Z2929 49),Z6448,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4170,(R Z7190 u92 92),(R u1 Z411 1)⟩,⟨Z1302,(R Z5095 u106 106),Z1302,Z1302⟩,⟨Z2189,(R (R Z5716 u36 36) u126 126),Z2189,Z2189⟩,⟨Z3099,(R Z6676 u46 46),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),Z4360,(R (R Z7336 u92 92) u104 104),(R u79 Z659 79)⟩,⟨Z1490,(R Z5230 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2512 49),(R Z5990 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3317,(R (R (R Z6822 u68 68) u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),Z4616,Z7626,(R u79 Z786 79)⟩,⟨Z1712,(R Z5328 u86 86),Z1712,Z1712⟩,⟨Z2687,Z6190,Z2687,Z2687⟩,⟨Z3581,Z6929,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R (R Z6975 u92 92) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4692 u126 126),(R Z7655 u92 92),(R (R Z911 u84 84) u86 86)⟩,⟨Z1797,(R (R Z5363 u36 36) u86 86),Z1797,Z1797⟩,⟨(R u113 Z2743 113),Z6242,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z267,Z3878,(R (R Z7111 u92 92) u104 104),Z267⟩,⟨Z1171,(R Z4866 u36 36),(R Z7781 u104 104),Z1171⟩,⟨(R Z2002 u47 47),(R Z5552 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2979,Z6512,Z2979,Z2979⟩⟩,⟨⟨(R Z482 u12 12),(R Z4236 u84 84),(R Z7230 u92 92),(R Z482 u12 12)⟩,⟨(R Z1338 u92 92),(R Z5148 u36 36),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2245,(R (R Z5771 u36 36) u106 106),Z2245,Z2245⟩,⟨(R u127 Z3165 127),(R Z6735 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4438,(R Z7392 u46 46),Z711⟩,⟨Z1512,(R Z5259 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2540 113),Z6040,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R Z6853 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z6997 u46 46),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R Z4767 u126 126),(R (R Z7684 u46 46) u92 92),(R Z965 u84 84)⟩,⟨Z1858,(R (R Z5383 u86 86) u106 106),Z1858,Z1858⟩,⟨(R u63 Z2824 63),Z6282,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4006,(R Z7130 u104 104),(R Z299 u86 86)⟩,⟨Z1260,(R Z4902 u126 126),(R Z7826 u104 104),Z1260⟩,⟨Z2046,Z5599,Z2046,Z2046⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z6554 u46 46),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4288 u86 86) u106 106),(R Z7253 u46 46),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1390 u92 92),(R (R Z5193 u84 84) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2328,(R Z5816 u126 126),Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z6753 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4494,(R Z7440 u46 46),(R u15 Z731 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5278 u84 84) u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2576 113),Z6104,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,(R Z6877 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7028,(R u65 Z128 65)⟩,⟨Z1026,(R Z4785 u86 86),Z7722,Z1026⟩,⟨Z1901,(R Z5406 u86 86),Z1901,Z1901⟩,⟨(R Z2884 u24 24),(R Z6404 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z349,(R Z4128 u86 86),Z7162,Z349⟩,⟨Z1290,(R Z5076 u86 86),Z1290,Z1290⟩,⟨Z2138,(R Z5663 u36 36),Z2138,Z2138⟩,⟨Z3071,Z6608,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4332 u36 36),(R Z7279 u46 46),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1452,(R Z5213 u84 84),Z1452,Z1452⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R Z5956 u68 68),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6778 u68 68),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4550 u126 126),(R Z7577 u92 92),(R u79 Z753 79)⟩,⟨(R u88 Z1646 88),(R Z5304 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2647,Z6158,Z2647,Z2647⟩,⟨Z3534,(R Z6910 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3830,Z7067,(R u65 Z225 65)⟩,⟨Z1093,Z4823,(R (R Z7750 u46 46) u104 104),Z1093⟩,⟨Z1955,Z5530,Z1955,Z1955⟩,⟨(R u113 Z2943 113),(R Z6456 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4188 u126 126),Z7196,(R u1 Z426 1)⟩,⟨Z1306,(R Z5108 u106 106),Z1306,Z1306⟩,⟨(R Z2214 u47 47),(R Z5725 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3109,Z6706,Z3109,Z3109⟩⟩,⟨⟨Z676,(R Z4368 u126 126),(R Z7342 u92 92),Z676⟩,⟨Z1494,(R Z5235 u84 84),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R Z5998 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R Z6826 u68 68) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z792 79),Z4628,(R Z7634 u92 92),(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),(R Z5337 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2696 u84 84),Z6198,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3589,Z6935,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36996 ok36996)
