import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s24086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301994438541356) (lf 909820590465564714) (lf 57349)) (node (lf 2617548809) (lf 9150449837458353291292) (lf 2617548809) (lf 2617548809)) (node (lf 128656485138570) (lf 860280997248581652) (lf 128656485138570) (lf 128656485138570)) (node (lf 114852675792889672658288700) (lf 7748542312855034740744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1122436) (lf 1116994973108994106) (lf 7748524331441874059332) (lf 1122436)) (node (lf 92487031301390908245950482) (lf 9150395804158429397038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 882798991828877354) (lf 138003542139091) (lf 138003542139091)) (node (lf 3309861) (lf 882782500026875916) (lf 3309861) (lf 3309861))) (node (node (lf 29139004497941) (lf 1134992876326060048) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 100061195911222) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 1098989372571549770) (lf 7852630117) (lf 7852630117)) (node (lf 3457359) (lf 118757188763668) (lf 3457359) (lf 3457359))) (node (node (lf 121506572230805) (lf 100060658843672) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 981902372551442508) (lf 516155) (lf 516155)) (node (lf 112434676557187076642734132) (lf 74773770305544) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 94568939094032) (lf 990907372917112868) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 1204363) (lf 837765199141748782) (lf 882806686598266936) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9298275991627431346204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339913230) (lf 1098983322371915796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407))) (node (node (lf 13624500363) (lf 10939367496) (lf 1098997069488488516) (lf 13624500363)) (node (lf 64325524299827) (lf 1135002771931168814) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398229021) (lf 105015306682418) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227955) (lf 1098955282677858316) (lf 3227955) (lf 3227955))) (node (node (lf 810733704834072708) (lf 864793387331960848) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 963872580610654266) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 120953527591004) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 1098969576328445988) (lf 3490139) (lf 3490139))) (node (node (lf 221199) (lf 119852807815192) (lf 221199) (lf 221199)) (node (lf 565315) (lf 747672311309844488) (lf 565315) (lf 565315)) (node (lf 8121147447) (lf 6789167505832317108232) (lf 8121147447) (lf 8121147447)) (node (lf 119857706909712) (lf 7231889380094826070054) (lf 119857706909712) (lf 119857706909712)))) (node (node (node (lf 4630814725) (lf 107214463926324) (lf 909828287046959160) (lf 4630814725)) (node (lf 59927477723179) (lf 819749695013699628) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995624981) (lf 115455096930340) (lf 51132995624981) (lf 51132995624981)) (node (lf 3457291) (lf 882782497342259212) (lf 3457291) (lf 3457291))) (node (node (lf 94567463469188) (lf 138551552344140) (lf 108858899759174) (lf 94567463469188)) (node (lf 134702322573461) (lf 9298023803242437673012) (lf 134702322573461) (lf 134702322573461)) (node (lf 778327) (lf 14496292924) (lf 778327) (lf 778327)) (node (lf 3408193) (lf 747678909252026388) (lf 3408193) (lf 3408193))) (node (node (lf 10330428900450345598996) (lf 136347495530512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 1116998268757835840) (lf 138001260109979) (lf 138001260109979)) (node (lf 68726792429645) (lf 7453115184498247565320) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260781) (lf 882806686598234148) (lf 3260781) (lf 3260781))) (node (node (lf 855771900466610318) (lf 7084324429206577840156) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125357547602052) (lf 74773770788872) (lf 125357547602052) (lf 125357547602052)) (node (lf 13872496543863466164280) (lf 7305739390291907379208) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 102265520603160) (lf 882796790993616934) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 11208351879) (lf 981884785264377910) (lf 945864778902454332) (lf 11208351879)) (node (lf 11745452199) (lf 981879282807144492) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 882810541465698342) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473689) (lf 7231952416195958210572) (lf 3473689) (lf 3473689))) (node (node (lf 1224996691971784712) (lf 1117012567442522202) (lf 120960775422044) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 9298122882434240004148) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 7305793440084505690132) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 94563637493784) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 119852807864392) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443662515) (lf 972858892499451912) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 909834881834975268) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 9150395794262824747036) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 882782499154460684) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980599027) (lf 1098953083654209544) (lf 16980599027) (lf 16980599027)) (node (lf 819744752848519196) (lf 7231925411090868355114) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 155655) (lf 94568939323436) (lf 1098971775352274986) (lf 155655)) (node (lf 7046750217) (lf 85767544700956) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 882810540257738772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980590836) (lf 909801898767892488) (lf 16980590836) (lf 16980590836))) (node (node (lf 2885804043) (lf 105564055633984) (lf 9002902928456405270596) (lf 2885804043)) (node (lf 6863008549520194945170) (lf 864786790799114286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407855771) (lf 990896932791222314) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244331) (lf 972888579582279692) (lf 3244331) (lf 3244331))) (node (node (lf 83417800140907063963435012) (lf 864785690750451728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 864793388137316410) (lf 4362543157) (lf 4362543157)) (node (lf 7852564517) (lf 115461539561554) (lf 7852564517) (lf 7852564517)) (node (lf 3195219) (lf 9003001981259928535060) (lf 3195219) (lf 3195219))) (node (node (lf 121506572181645) (lf 102259413696536) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 119852807913550) (lf 1564859) (lf 1564859)) (node (lf 139104933028069) (lf 6567788562548890320904) (lf 139104933028069) (lf 139104933028069)) (node (lf 100066497314832) (lf 14496366628) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 1597587) (lf 95668450983982) (lf 101162049568824) (lf 1597587)) (node (lf 102815948431499) (lf 783720898263105580) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 93464864047140) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023615) (lf 666609713080860684) (lf 2023615) (lf 2023615))) (node (node (lf 42333143965709) (lf 117660831105096) (lf 107759388131396) (lf 42333143965709)) (node (lf 33538930286629) (lf 819754093865517108) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556701) (lf 101161445589048) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359031) (lf 882786895388770324) (lf 3359031) (lf 3359031))) (node (node (lf 5838675991) (lf 105558217064464) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780468) (lf 1135009369000935482) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8121032777) (lf 7248609375) (lf 8121032777) (lf 8121032777)) (node (lf 3277149) (lf 990885382684229668) (lf 3277149) (lf 3277149))) (node (node (lf 516111) (lf 5637767192) (lf 516111) (lf 516111)) (node (lf 1614019) (lf 828737104602660872) (lf 1614019) (lf 1614019)) (node (lf 16712130791) (lf 8117333079141820743688) (lf 16712130791) (lf 16712130791)) (node (lf 138549404860432) (lf 765703203097755686) (lf 138549404860432) (lf 138549404860432)))) (node (node (node (lf 10000375941) (lf 1116991671687872547) (lf 1098997068683182136) (lf 10000375941)) (node (lf 59926403915789) (lf 7084387488397454164012) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 120952655151140) (lf 64327672045637) (lf 64327672045637)) (node (lf 3408145) (lf 76972793561100) (lf 3408145) (lf 3408145))) (node (node (lf 1171471) (lf 119859854393422) (lf 118760812642378) (lf 1171471)) (node (lf 134152566751380) (lf 1116991671688036404) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777825) (lf 12818677820) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 7305712375291212873748) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 837755296490422296) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1135012667535769664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788191944845393964) (lf 630578721601978376) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3482023) (lf 990893079265738788) (lf 3482023) (lf 3482023))) (node (node (lf 2214797329) (lf 774704903452196892) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 1098953083654496264) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905775554745) (lf 8117396129536604045320) (lf 136905775554745) (lf 136905775554745)) (node (lf 10939367448) (lf 91266713354278) (lf 10939367448) (lf 10939367448)))) (node (node (node (lf 13356032135) (lf 1135014320695902262) (lf 111057654333500) (lf 13356032135)) (node (lf 1433773) (lf 94563637755948) (lf 1433773) (lf 1433773)) (node (lf 1108004270019068102) (lf 945860936248999974) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3391773) (lf 828739304498331660) (lf 3391773) (lf 3391773))) (node (node (lf 5570207763) (lf 94560952975376) (lf 134148204101736) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 837769591349788726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 108864469794886) (lf 1892515) (lf 1892515)) (node (lf 3162443) (lf 8117450179329202356244) (lf 3162443) (lf 3162443))) (node (node (lf 18143888187405) (lf 95663149137944) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 138546787287112) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846315699) (lf 9002677715489687502856) (lf 16846315699) (lf 16846315699)) (node (lf 3441021) (lf 107759119400996) (lf 3441021) (lf 3441021))) (node (node (lf 3691372583) (lf 819740899189112860) (lf 3691372583) (lf 3691372583)) (node (lf 1477237857281687560) (lf 945832893937762316) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846315707) (lf 972885280778911752) (lf 16846315707) (lf 16846315707)) (node (lf 878307490923020316) (lf 828755793951522858) (lf 878307490923020316) (lf 878307490923020316))))) (node (node (node (node (lf 1138821) (lf 94568939372588) (lf 8117450195821876772914) (lf 1138821)) (node (lf 7046897673) (lf 85767142080540) (lf 7046897673) (lf 7046897673)) (node (lf 59929625468997) (lf 909808494965243924) (lf 59929625468997) (lf 59929625468997)) (node (lf 1056891) (lf 945830695786921992) (lf 1056891) (lf 1056891))) (node (node (lf 9597722763) (lf 107215269298240) (lf 909834884116725828) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 95663149350958) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820241050) (lf 1098983323848310826) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3506477) (lf 9002920912068589207564) (lf 3506477) (lf 3506477))) (node (node (lf 83418980840616371454885892) (lf 1116987273641295888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 9150449853951027707962) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 1098993770618060882) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 828753594659684388) (lf 3375445) (lf 3375445))) (node (node (lf 990879889489084556) (lf 105557948629016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806208975238779568160) (lf 105014501302310) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135043461982863588) (lf 7305658325498614562824) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107215269134352) (lf 120953527566372) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 1409359877) (lf 95668451049518) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 6862999537914772619308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 12818284580) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8658034753) (lf 666609717644263436) (lf 8658034753) (lf 8658034753))) (node (node (lf 81000834017446539126980612) (lf 138551552344136) (lf 972892981521170502) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 837768491838160948) (lf 64325255864357) (lf 64325255864357)) (node (lf 12839492372788973043740) (lf 945860937456959544) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3359035) (lf 118757188206612) (lf 3359035) (lf 3359035))) (node (node (lf 12282159239) (lf 5637734416) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 105558754000960) (lf 1531963) (lf 1531963)) (node (lf 7315742763) (lf 5460866824533992112136) (lf 7315742763) (lf 7315742763)) (node (lf 3162467) (lf 891810587452260388) (lf 3162467) (lf 3162467))) (node (node (lf 1319063) (lf 5637783576) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 882780300131205128) (lf 1613893) (lf 1613893)) (node (lf 16577880247) (lf 7305712368694143107080) (lf 16577880247) (lf 16577880247)) (node (lf 94568939094040) (lf 7231925408891845099558) (lf 94568939094040) (lf 94568939094040)))) (node (node (node (lf 2617319431) (lf 864791194952532022) (lf 101162318364728) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 9297996777246626889772) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12544308438262509879316) (lf 12818677796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3522833) (lf 747674507984289804) (lf 3522833) (lf 3522833))) (node (node (lf 5301985295) (lf 138551552344142) (lf 990902975944425546) (lf 5301985295)) (node (lf 31339772796951) (lf 963869282075770932) (lf 31339772796951) (lf 31339772796951)) (node (lf 942181) (lf 945863680263340100) (lf 942181) (lf 942181)) (node (lf 3227973) (lf 828743699323617300) (lf 3227973) (lf 3227973))) (node (node (lf 10537361555) (lf 85767141687320) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 5235114056) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990771) (lf 6124985639985762959368) (lf 1990771) (lf 1990771)) (node (lf 3309941) (lf 107756703416356) (lf 3309941) (lf 3309941))) (node (node (lf 1319069) (lf 783712102170083356) (lf 1319069) (lf 1319069)) (node (lf 98531217785703672605851654) (lf 76972189581324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905708437688) (lf 882780298319200264) (lf 136905708437688) (lf 136905708437688)) (node (lf 117658683621400) (lf 7748542329347709157414) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 40133852274697) (lf 107214866546746) (lf 14496366652) (lf 40133852274697)) (node (lf 1466419) (lf 981879282807193644) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 105014501376038) (lf 16711885015) (lf 16711885015)) (node (lf 3359007) (lf 76973062193164) (lf 3359007) (lf 3359007))) (node (node (lf 12013707411) (lf 5100470288) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 864791188845625398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 945866978798223434) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 891794097059708948) (lf 3293515) (lf 3293515))) (node (node (lf 51131384569877) (lf 98960878764056) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 117653516173388) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727597867061) (lf 828737101985251336) (lf 68727597867061) (lf 68727597867061)) (node (lf 3383707) (lf 118760543928356) (lf 3383707) (lf 3383707))) (node (node (lf 127005875364007) (lf 837755297698627612) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829040082955) (lf 76972794044428) (lf 58829040082955) (lf 58829040082955)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701)) (node (lf 89620667334684) (lf 93465736609834) (lf 89620667334684) (lf 89620667334684))))) (node (node (node (node (lf 1138823) (lf 1135001675037114412) (lf 909824988243640370) (lf 1138823)) (node (lf 1400875) (lf 1116978477548535836) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 105013293416468) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007735) (lf 118756383490056) (lf 1007735) (lf 1007735))) (node (node (lf 11476787339) (lf 1116998271643877440) (lf 945863680867319876) (lf 11476787339)) (node (lf 31339638579221) (lf 95663149400110) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398294605) (lf 909832140035276850) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457327) (lf 990868891083964428) (lf 3457327) (lf 3457327))) (node (node (lf 810733704834072708) (lf 98961147199504) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 981886979388538938) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 14497079404) (lf 7047274535) (lf 7047274535)) (node (lf 3424599) (lf 118758396182564) (lf 3424599) (lf 3424599))) (node (node (lf 270359) (lf 1135012667535654936) (lf 270359) (lf 270359)) (node (lf 11806492703664705568800) (lf 666607518017028104) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135041812513980596) (lf 747672311913824264) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 13086851088) (lf 134148204101668) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 2483134469) (lf 819754099167117364) (lf 9002893914660080746552) (lf 2483134469)) (node (lf 33538124898341) (lf 810742496161595436) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 108858027065380) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3285391) (lf 765688905285795852) (lf 3285391) (lf 3285391))) (node (node (lf 95118293049483) (lf 117660831105100) (lf 118760544206918) (lf 95118293049483)) (node (lf 64325524299797) (lf 864790089333997620) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766813) (lf 105015709368376) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244349) (lf 1098959680723779604) (lf 3244349) (lf 3244349))) (node (node (lf 13745439023113) (lf 138546787188752) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064422427) (lf 105558351380544) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187)) (node (lf 3342691) (lf 97863514603556) (lf 3342691) (lf 3342691))) (node (node (lf 1269903) (lf 138546787287064) (lf 1269903) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 945830694914506760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2039929) (lf 801715507710803976) (lf 2039929) (lf 2039929)) (node (lf 98966985670680) (lf 9002812839971183280166) (lf 98966985670680) (lf 98966985670680)))) (node (node (node (lf 9597689991) (lf 107214598144054) (lf 118760409694268) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 9298023798844391161900) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248573974) (lf 860280998456541222) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326229) (lf 765688906493804556) (lf 3326229) (lf 3326229))) (node (node (lf 10035172900632860393480) (lf 136352529055828) (lf 1098997070428012626) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 1135006070466002996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 107759119622212) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 9002839851673342902292) (lf 3162439) (lf 3162439))) (node (node (lf 12550627475) (lf 864785690750451736) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 136347495530568) (lf 33539064504349) (lf 33539064504349)) (node (lf 7718199347) (lf 666607515668217864) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 6979813412) (lf 3424633) (lf 3424633))) (node (node (lf 352291) (lf 7084360458003596869660) (lf 352291) (lf 352291)) (node (lf 126458200121538) (lf 860285394758287372) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056315) (lf 118756383096840) (lf 2056315) (lf 2056315)) (node (lf 136352529055768) (lf 990883184466690086) (lf 136352529055768) (lf 136352529055768)))) (node (node (node (lf 9195012228) (lf 102265520816186) (lf 7248609340) (lf 9195012228)) (node (lf 63225878470707) (lf 6862999539014284247086) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961290) (lf 1098983323579875366) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522847) (lf 7748515293456293724172) (lf 3522847) (lf 3522847))) (node (node (lf 12013756563) (lf 864776894657298448) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 9298023804341949300790) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876069) (lf 111063493050442) (lf 1876069) (lf 1876069)) (node (lf 3539277) (lf 972892978165727252) (lf 3539277) (lf 3539277))) (node (node (lf 85837127663781805736280076) (lf 1135006070465789976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714816837451367415836) (lf 117653516222540) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 112434676557187077582389300) (lf 909801896485879816) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 13086818339) (lf 118760812396580) (lf 13086818339) (lf 13086818339))) (node (node (lf 1035923583015338118) (lf 864776895194464284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 105013292859412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727329235005) (lf 8117459179931387346952) (lf 68727329235005) (lf 68727329235005)) (node (lf 783720904101576748) (lf 882798992432857130) (lf 783720904101576748) (lf 783720904101576748)))))) (node (node (node (node (node (lf 90117) (lf 837764099630121004) (lf 990885383758381098) (lf 90117)) (node (lf 7046750245) (lf 9298023790048298139676) (lf 7046750245) (lf 7046750245)) (node (lf 1053962173196812426) (lf 860285395295158292) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 114852675792889672121417788) (lf 972888579313844232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1138699) (lf 1135009371618508858) (lf 972886384317087812) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 819750795330633774) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439131) (lf 909832139498405930) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326245) (lf 9002893890470824935436) (lf 3326245) (lf 3326245))) (node (node (lf 46731190542357) (lf 783720896249823248) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 1116992771199762486) (lf 3825655833) (lf 3825655833)) (node (lf 7315693637) (lf 118761349439570) (lf 7315693637) (lf 7315693637)) (node (lf 3490127) (lf 1098997066267262996) (lf 3490127) (lf 3490127))) (node (node (lf 121506572230797) (lf 100061195714584) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1135024762163740748) (lf 516151) (lf 516151)) (node (lf 139104933028083) (lf 74774038741000) (lf 139104933028083) (lf 139104933028083)) (node (lf 95668450738192) (lf 115455700910116) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 1335435) (lf 864786796906020910) (lf 909828284765143096) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 6641611587432091074604) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 105014500835364) (lf 1728595) (lf 1728595)) (node (lf 115457138689183988937637950) (lf 74774039298056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1155085) (lf 13086851144) (lf 990899677141106756) (lf 1155085)) (node (lf 29140480991253) (lf 6863008549512073887796) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605853) (lf 105015306715186) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277107) (lf 801722100888141844) (lf 3277107) (lf 3277107))) (node (node (lf 98966516703364) (lf 102259413696528) (lf 98966516703364) (lf 98966516703364)) (node (lf 136902151184565) (lf 981886979388571706) (lf 136902151184565) (lf 136902151184565)) (node (lf 15503777959) (lf 1098999263142838335) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 828755793682972708) (lf 3539291) (lf 3539291))) (node (node (lf 778267) (lf 136347495497752) (lf 778267) (lf 778267)) (node (lf 581699) (lf 860280996443275272) (lf 581699) (lf 581699)) (node (lf 7986667575) (lf 765686707470549000) (lf 7986667575) (lf 7986667575)) (node (lf 119859854393360) (lf 7453250308979743342630) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 9463472261) (lf 107214463991860) (lf 8117513249515194957880) (lf 9463472261)) (node (lf 59926403964941) (lf 819749695282135084) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 14497079332) (lf 64327135158341) (lf 64327135158341)) (node (lf 3244301) (lf 909804095509135372) (lf 3244301) (lf 3244301))) (node (node (lf 94568470126730) (lf 13086916686) (lf 1098987168515031110) (lf 94568470126730)) (node (lf 134702591025301) (lf 98961147363380) (lf 134702591025301) (lf 134702591025301)) (node (lf 778319) (lf 120952655151164) (lf 778319) (lf 778319)) (node (lf 3440961) (lf 9002758786880050085908) (lf 3440961) (lf 3440961))) (node (node (lf 10330428896601853558792) (lf 138546787221520) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260044443) (lf 1135012667535753280) (lf 138001260044443) (lf 138001260044443)) (node (lf 68726792233005) (lf 7748263089678137262088) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309933) (lf 891813885987192868) (lf 3309933) (lf 3309933))) (node (node (lf 2214830105) (lf 774704902646890524) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 105012488142856) (lf 125357547602052) (lf 125357547602052)) (node (lf 13872528070710259417144) (lf 7453313342881852227592) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 105564055535640) (lf 118758396362790) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 13355835527) (lf 981891933365026870) (lf 990900775847247932) (lf 13355835527)) (node (lf 11745452175) (lf 1116987273641525292) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 882796792805621798) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490073) (lf 7453313345080875483148) (lf 3490073) (lf 3490073))) (node (node (lf 1224996691971768328) (lf 1135026963804553306) (lf 14496399464) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 9150566944242804670516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 7453367392674450538516) (lf 3342663) (lf 3342663))) (node (node (lf 15944730714125) (lf 1116987273641295896) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977645) (lf 136347495546952) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577880275) (lf 8117233999950018412552) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 945863679390810148) (lf 3375485) (lf 3375485))) (node (node (lf 3557138469) (lf 9297969746852769595420) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 891789698409218060) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980599019) (lf 7305793433487435923464) (lf 16980599019) (lf 16980599019)) (node (lf 837759151358033948) (lf 7453286339975785627690) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 155659) (lf 107213927022636) (lf 828760191998033970) (lf 155659)) (node (lf 3825508361) (lf 981870486714122268) (lf 3825508361) (lf 3825508361)) (node (lf 59929625469003) (lf 882786897200971796) (lf 59929625469003) (lf 59929625469003)) (node (lf 139105000128732) (lf 972892977360420872) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5033287691) (lf 107215269232704) (lf 972888583340376132) (lf 5033287691)) (node (lf 8929061901273753084066) (lf 864786791067549742) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407790235) (lf 105014769811498) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260715) (lf 8117477196528920117260) (lf 3260715) (lf 3260715))) (node (node (lf 83418980732527781374738436) (lf 94562832187408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542169) (lf 864793388271534138) (lf 35737953542169) (lf 35737953542169)) (node (lf 6778560549) (lf 115455701016658) (lf 6778560549) (lf 6778560549)) (node (lf 3277139) (lf 81371109064724) (lf 3277139) (lf 3277139))) (node (node (lf 720662262378037388) (lf 102259682131992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564855) (lf 138546787287118) (lf 1564855) (lf 1564855)) (node (lf 139104933028021) (lf 6789149491433807593480) (lf 139104933028021) (lf 139104933028021)) (node (lf 107214597963792) (lf 14496399396) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 7158066364012550996100) (lf 107214061273134) (lf 101162318004280) (lf 7158066364012550996100)) (node (lf 129204361715851) (lf 783720898799976492) (lf 129204361715851) (lf 129204361715851)) (node (lf 102157552558725185994768402) (lf 105015306240036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16779231422) (lf 6124985642184786214924) (lf 16779231422) (lf 16779231422))) (node (node (lf 42334217707533) (lf 119859854393416) (lf 1098986069003403332) (lf 42334217707533)) (node (lf 33538930286613) (lf 9150404814656219037748) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718491165) (lf 882810542673657912) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424567) (lf 891794094777729044) (lf 3424567) (lf 3424567))) (node (node (lf 5838921751) (lf 1135012667535654928) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 9298276008120105762874) (lf 136351858475188) (lf 136351858475188)) (node (lf 13282196222757368004680) (lf 134153237332072) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342685) (lf 93465468026916) (lf 3342685) (lf 3342685))) (node (node (lf 778255) (lf 117653516156952) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 105012487749640) (lf 1630403) (lf 1630403)) (node (lf 16712130775) (lf 765686710423339016) (lf 16712130775) (lf 16712130775)) (node (lf 138551552344080) (lf 765703203366191142) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 13221601413) (lf 1116991671687995444) (lf 990893080071340088) (lf 13221601413)) (node (lf 59927477723149) (lf 837764093791649836) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 12818645028) (lf 51132995510293) (lf 51132995510293)) (node (lf 3440913) (lf 76973061996556) (lf 3440913) (lf 3440913))) (node (node (lf 3154255887) (lf 136350381572174) (lf 118760812675146) (lf 3154255887)) (node (lf 134152768102548) (lf 1135006070465953844) (lf 134152768102548) (lf 134152768102548)) (node (lf 14765719712) (lf 7248535612) (lf 14765719712) (lf 14765719712)) (node (lf 3547567) (lf 972875385979420692) (lf 3547567) (lf 3547567))) (node (node (lf 3959660571) (lf 864776894657298456) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 1116998268757901376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 110016824868412175078228012) (lf 630578721870413832) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178869) (lf 101162049536036) (lf 3178869) (lf 3178869))) (node (node (lf 4362346521) (lf 7895981168451274506268) (lf 4362346521) (lf 4362346521)) (node (lf 56630687899719) (lf 860268902083624972) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905775325369) (lf 828737105206640648) (lf 136905775325369) (lf 136905775325369)) (node (lf 13086851096) (lf 7748515307749944885286) (lf 13086851096) (lf 13086851096)))) (node (node (node (lf 7305658333200028598407) (lf 864793393975787578) (lf 111057922768956) (lf 7305658333200028598407)) (node (lf 1581231) (lf 963864884029259820) (lf 1581231) (lf 1581231)) (node (lf 1108004270019068054) (lf 118760074952742) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3473693) (lf 882782497342455820) (lf 3473693) (lf 3473693))) (node (node (lf 5570453523) (lf 98959536357392) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 837769591886659638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 108858631249990) (lf 1990891) (lf 1990891)) (node (lf 3195211) (lf 882786897804951572) (lf 3195211) (lf 3195211))) (node (node (lf 33537319477269) (lf 819754091852234776) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311917) (lf 1117012562409111624) (lf 68723839311917) (lf 68723839311917)) (node (lf 16309182643) (lf 747672307484622856) (lf 16309182643) (lf 16309182643)) (node (lf 3506557) (lf 107759387836452) (lf 3506557) (lf 3506557))) (node (node (lf 6912663591) (lf 9150404801462079504412) (lf 6912663591) (lf 6912663591)) (node (lf 1477237857281671176) (lf 118756651819020) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846250171) (lf 8117450172732132589576) (lf 16846250171) (lf 16846250171)) (node (lf 107212853280796) (lf 828755797172748330) (lf 107212853280796) (lf 107212853280796))))) (node (node (node (node (lf 1204357) (lf 963864889196724268) (lf 882803390479368242) (lf 1204357)) (node (lf 1333096278577676296) (lf 85767544733724) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 51132458639373) (lf 945837291984273428) (lf 51132458639373) (lf 51132458639373)) (node (lf 1056887) (lf 9002956938666584981512) (lf 1056887) (lf 1056887))) (node (node (lf 10403029131) (lf 963875884313002048) (lf 9002920942854914785348) (lf 10403029131)) (node (lf 1482805) (lf 1116988373153153070) (lf 1482805) (lf 1482805)) (node (lf 1126020867820175514) (lf 860288695843356722) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3359023) (lf 118756651892748) (lf 3359023) (lf 3359023))) (node (node (lf 83418980840616371656237060) (lf 95662343831568) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279119897) (lf 9298023806540972556346) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449944167) (lf 120960775348316) (lf 7449944167) (lf 7449944167)) (node (lf 3539285) (lf 91263491948580) (lf 3539285) (lf 3539285))) (node (node (lf 990878240020267148) (lf 105558217064472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 105014769737770) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298276040563618513076) (lf 7453232278088559411208) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 10939334672) (lf 1098999263142838308) (lf 10939334672) (lf 10939334672)))) (node (node (node (lf 2483101701) (lf 981880387217866798) (lf 8117450199120411656248) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 7084360466799689891884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089990970954113218) (lf 107764957872164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3162371) (lf 666609717912698892) (lf 3162371) (lf 3162371))) (node (node (lf 81000834017453136398098442) (lf 13086867532) (lf 8117513257211776352326) (lf 81000834017453136398098442)) (node (lf 64325255864341) (lf 837768492375031860) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492372788972978204) (lf 118759604609080) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3391803) (lf 990873288056274964) (lf 3391803) (lf 3391803))) (node (node (lf 14429642887) (lf 117653516124176) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 981890277923422272) (lf 33539064487979) (lf 33539064487979)) (node (lf 7181262891) (lf 630578717038575624) (lf 7181262891) (lf 7181262891)) (node (lf 3228003) (lf 909824986230177828) (lf 3228003) (lf 3228003))) (node (node (lf 1319055) (lf 117653516173336) (lf 1319055) (lf 1319055)) (node (lf 46734412161093) (lf 891817738707189768) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781975) (lf 972875385174114312) (lf 16577781975) (lf 16577781975)) (node (lf 107213926793240) (lf 7453286337776762372134) (lf 107213926793240) (lf 107213926793240)))) (node (node (node (lf 4764803079) (lf 878307492667850806) (lf 1098979471933636664) (lf 4764803079)) (node (lf 11611234445) (lf 864785691287486508) (lf 11611234445) (lf 11611234445)) (node (lf 1761367) (lf 7248535588) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 747674510937079820) (lf 3178773) (lf 3178773))) (node (node (lf 11745222795) (lf 117660831105108) (lf 9003002010946742485066) (lf 11745222795)) (node (lf 65424767508519) (lf 1116991671688069172) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 118760409915460) (lf 876647) (lf 876647)) (node (lf 3260741) (lf 7231952420594004721684) (lf 3260741) (lf 3260741))) (node (node (lf 10537361547) (lf 85767544340504) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 5637767240) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852679251) (lf 6272559592575707807752) (lf 7852679251) (lf 7852679251)) (node (lf 3342709) (lf 111055640952868) (lf 3342709) (lf 3342709))) (node (node (lf 1581217) (lf 783712102304301084) (lf 1581217) (lf 1581217)) (node (lf 98531217821732469624815622) (lf 860278797688422412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1121531563521802424) (lf 891787497708158984) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 117660831105048) (lf 909818391442309158) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 4899086345) (lf 102265520750650) (lf 134154915053628) (lf 4899086345)) (node (lf 32439284441139) (lf 1116987273641574444) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644776150) (lf 91266445205542) (lf 16644776150) (lf 16644776150)) (node (lf 3440927) (lf 1098955282677465100) (lf 3440927) (lf 3440927))) (node (node (lf 14161191059) (lf 5637341200) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 864791189114060854) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 118760813355082) (lf 1990819) (lf 1990819)) (node (lf 3342667) (lf 9002902902068126203924) (lf 3342667) (lf 3342667))) (node (node (lf 51131384569869) (lf 98961147199512) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 119852807864396) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528305913909) (lf 74770817515528) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473791) (lf 990900775847247908) (lf 3473791) (lf 3473791))) (node (node (lf 127005875298439) (lf 837755298235498524) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033081278475) (lf 105012756578316) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926889492541) (lf 7453376393276635529224) (lf 70926889492541) (lf 70926889492541)) (node (lf 107212853379100) (lf 1098971775351881770) (lf 107212853379100) (lf 107212853379100))))) (node (node (node (node (lf 1204359) (lf 810743601377476654) (lf 972892980178993202) (lf 1204359)) (node (lf 32438747504683) (lf 1134992876326453276) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285601153036) (lf 81370840555540) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007727) (lf 1098997065461956616) (lf 1007727) (lf 1007727))) (node (node (lf 13624270987) (lf 1116999922857476160) (lf 9002956971651933814852) (lf 13624270987)) (node (lf 64325255864371) (lf 963865983540953134) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 118760075051058) (lf 68725718605909) (lf 68725718605909)) (node (lf 3506479) (lf 9003001976861882023948) (lf 3506479) (lf 3506479))) (node (node (lf 85771907383428) (lf 1116991671687872528) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639513) (lf 1116994970222919738) (lf 8120639513) (lf 8120639513)) (node (lf 7986798631) (lf 14496399455) (lf 7986798631) (lf 7986798631)) (node (lf 3359067) (lf 990883183660941348) (lf 3359067) (lf 3359067))) (node (node (lf 270351) (lf 5100863512) (lf 270351) (lf 270351)) (node (lf 12953526433) (lf 105012487553032) (lf 12953526433) (lf 12953526433)) (node (lf 1135043461982748852) (lf 747672312182259720) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 10939383824) (lf 6567806593440074252326) (lf 10939383824) (lf 10939383824)))) (node (node (node (lf 4630618117) (lf 878301994975412276) (lf 891813888269008952) (lf 4630618117)) (node (lf 24741897609229) (lf 810742496564248620) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 111063492804644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3293443) (lf 801717702841630732) (lf 3293443) (lf 3293443))) (node (node (lf 95118293049477) (lf 119859854393420) (lf 1098997069622706246) (lf 95118293049477)) (node (lf 64324987297813) (lf 864790089602433076) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353181) (lf 1098983324787834936) (lf 16980353181) (lf 16980353181)) (node (lf 3277117) (lf 7231871355800711905300) (lf 3277117) (lf 3277117))) (node (node (lf 31337759285257) (lf 5235114000) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 105558754033728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137454725709994) (lf 630578718649188360) (lf 137454725709994) (lf 137454725709994)) (node (lf 3211625) (lf 97863783039012) (lf 3211625) (lf 3211625))) (node (node (lf 1564827) (lf 6420241642551826022428) (lf 1564827) (lf 1564827)) (node (lf 97926681115943859833552900) (lf 118756383383560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528440393833) (lf 9002812823478508863496) (lf 66528440393833) (lf 66528440393833)) (node (lf 107214463729688) (lf 828753594928267302) (lf 107214463729688) (lf 107214463729688)))) (node (node (node (lf 10134560903) (lf 100066497511478) (lf 990899676335603772) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 94563100852268) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748167) (lf 860285396503117862) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375385) (lf 765688909715030028) (lf 3375385) (lf 3375385))) (node (node (lf 10035172900632860393480) (lf 138551552344148) (lf 990907373722501202) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 1116991671688134708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 107764958199876) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 118757188403220) (lf 3211591) (lf 3211591))) (node (node (lf 12550627467) (lf 94562832187416) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 138546787221576) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 7248248868) (lf 3449251) (lf 3449251))) (node (node (lf 417827) (lf 810733699665920028) (lf 417827) (lf 417827)) (node (lf 117661100425350) (lf 860288693293219852) (lf 117661100425350) (lf 117661100425350)) (node (lf 8389615707) (lf 990866690986704904) (lf 8389615707) (lf 8389615707)) (node (lf 774708756574732316) (lf 9003001991155533185062) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 9195012228) (lf 107214866645050) (lf 134148204068924) (lf 9195012228)) (node (lf 63225610002451) (lf 810743595270570030) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357961242) (lf 860285396771553322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178789) (lf 972885281047347212) (lf 3178789) (lf 3178789))) (node (node (lf 14161240211) (lf 85766739034128) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 100060658991158) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 111057654505546) (lf 7315726437) (lf 7315726437)) (node (lf 3359055) (lf 8117513229723985657876) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663780156267462668) (lf 837769590141796376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 95509714830349899516968988) (lf 119852807913548) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 112434676557187077582258228) (lf 945830694041714696) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 13086425104) (lf 990902974870536228) (lf 13086425104) (lf 13086425104))) (node (node (lf 1035927981061849222) (lf 864776895462899740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 81370236092436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792364093) (lf 891787499989942280) (lf 68726792364093) (lf 68726792364093)) (node (lf 878297596391964716) (lf 882798992701292586) (lf 878297596391964716) (lf 878297596391964716)))))) (node (node (node (node (node (lf 155653) (lf 864785697394393132) (lf 93465736970282) (lf 155653)) (node (lf 3825524745) (lf 85767007830044) (lf 3825524745) (lf 3825524745)) (node (lf 51132458688581) (lf 801722103908155412) (lf 51132458688581) (lf 51132458688581)) (node (lf 139105067245789) (lf 8117477194329896861704) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2885787659) (lf 1135014320964337722) (lf 8117459212916736180292) (lf 2885787659)) (node (lf 102816619602099) (lf 837765193437495342) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139083) (lf 945860936517435434) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424553) (lf 7748524300655548481548) (lf 3424553) (lf 3424553))) (node (node (lf 46732801155093) (lf 810742494416699408) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 1135007169977679926) (lf 8120639543) (lf 8120639543)) (node (lf 7315693605) (lf 990907379560972370) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 990873288862040084) (lf 3539279) (lf 3539279))) (node (node (lf 88521223348365) (lf 1116992771199516696) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 1135043453861691468) (lf 516143) (lf 516143)) (node (lf 136905641320629) (lf 1098953083654012936) (lf 136905641320629) (lf 136905641320629)) (node (lf 107214061027344) (lf 115455969345572) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 1597579) (lf 95668450951214) (lf 945857082320977976) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 6715398563727063498796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033618231379) (lf 91265840758820) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056439) (lf 1098953083654569992) (lf 2056439) (lf 2056439))) (node (node (lf 42333143932939) (lf 13086867528) (lf 990899677409542212) (lf 42333143932939)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718556749) (lf 1098983324385181746) (lf 68725718556749) (lf 68725718556749)) (node (lf 3309875) (lf 828743699055018004) (lf 3309875) (lf 3309875))) (node (node (lf 1237015) (lf 1135009369000722448) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1116994970222952506) (lf 105565532897460) (lf 105565532897460)) (node (lf 135255433986214) (lf 1098999268176199772) (lf 135255433986214) (lf 135255433986214)) (node (lf 3178845) (lf 93462515236900) (lf 3178845) (lf 3178845))) (node (node (lf 188431) (lf 138546787188760) (lf 188431) (lf 188431)) (node (lf 614467) (lf 860285394489851912) (lf 614467) (lf 614467)) (node (lf 113038991888536552793096246) (lf 7231889363602151653384) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 136350381572112) (lf 7748398214159633039398) (lf 136350381572112) (lf 136350381572112)))) (node (node (node (lf 10000343173) (lf 963869287243235380) (lf 945857083797553208) (lf 10000343173)) (node (lf 33538124849165) (lf 819749695416352812) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 14496292900) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 945832893064970252) (lf 3326221) (lf 3326221))) (node (node (lf 774704907278172292) (lf 117660831105102) (lf 972892981789605962) (lf 774704907278172292)) (node (lf 101167217918100) (lf 98961281581108) (lf 101167217918100) (lf 101167217918100)) (node (lf 1810649) (lf 12818645052) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 6789203541226405904404) (lf 3473729) (lf 3473729))) (node (node (lf 10330428900450345598984) (lf 138546787287056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 105558754050112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13429788191944845590572) (lf 972854494452875272) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342701) (lf 909828284765110308) (lf 3342701) (lf 3342701))) (node (node (lf 2214830097) (lf 774704902915325980) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 74774039224328) (lf 125357547602052) (lf 125357547602052)) (node (lf 13872528070710125199416) (lf 7748461248061741924360) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 107215269134360) (lf 990883183661121574) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 11208417415) (lf 1116992774085738550) (lf 108858631045180) (lf 11208417415)) (node (lf 11745419407) (lf 1135001672419442732) (lf 11745419407) (lf 11745419407)) (node (lf 118211661586583) (lf 891817740720455718) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522841) (lf 8117396131735627300876) (lf 3522841) (lf 3522841))) (node (node (lf 1204243) (lf 1135026965952036954) (lf 120953527664732) (lf 1204243)) (node (lf 135802102669479) (lf 9298276004821570879540) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 118760544133190) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 7748515297854340235284) (lf 3424585) (lf 3424585))) (node (node (lf 33537051025429) (lf 95662343831576) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977629) (lf 138546787237960) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577880243) (lf 666607518621007880) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 118760409694244) (lf 3391869) (lf 3391869))) (node (node (lf 88255274414894044026257412) (lf 6863008536317934354460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 909832137485139980) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980599003) (lf 7453367386077380771848) (lf 16980599003) (lf 16980599003)) (node (lf 864780749122306076) (lf 7748434245155675324458) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939356204) (lf 1098976173398392882) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 1116978477548503068) (lf 7046897701) (lf 7046897701)) (node (lf 51132458688525) (lf 891794096455729172) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980590812) (lf 8117513223126915891208) (lf 16980590812) (lf 16980590812))) (node (node (lf 5033517067) (lf 105564055650368) (lf 8117477227315245695044) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 864786791604420654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126020867820241098) (lf 105014769844266) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309867) (lf 909804097522712588) (lf 3309867) (lf 3309867))) (node (node (lf 83418980840616371656237074) (lf 94563100622864) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023605) (lf 864793388674187322) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547845) (lf 115461539594322) (lf 16443547845) (lf 16443547845)) (node (lf 3293523) (lf 1098959680724336660) (lf 3293523) (lf 3293523))) (node (node (lf 8117288054694580748428) (lf 102260219002904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 981902372551442510) (lf 1564847) (lf 1564847)) (node (lf 136905641205941) (lf 747672308961034248) (lf 136905641205941) (lf 136905641205941)) (node (lf 102265520603152) (lf 134154915053604) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 1089541) (lf 95668451000366) (lf 1098979471933276216) (lf 1089541)) (node (lf 6862972516324592599178) (lf 9150368781461153497132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 105015708942372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8658067577) (lf 666609714691473420) (lf 8658067577) (lf 8658067577))) (node (node (lf 42334217805837) (lf 136352529055816) (lf 1098986069003436100) (lf 42334217805837)) (node (lf 64325524332597) (lf 7084387492795500675124) (lf 64325524332597) (lf 64325524332597)) (node (lf 12839492372788973043788) (lf 891813887665029176) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3473719) (lf 909808493555646484) (lf 3473719) (lf 3473719))) (node (node (lf 12282159251) (lf 5100863504) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 105558217130048) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925227) (lf 134148204068959) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 93465736462372) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 136347495530520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 74773166522376) (lf 1663171) (lf 1663171)) (node (lf 16712130743) (lf 765686710691774472) (lf 16712130743) (lf 16712130743)) (node (lf 89620666875928) (lf 9002776811174164250662) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 13221666949) (lf 1135006073083625524) (lf 990893080339775544) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 837764094328520748) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327672045589) (lf 6980100132) (lf 64327672045589) (lf 64327672045589)) (node (lf 3457297) (lf 1098955282677268492) (lf 3457297) (lf 3457297))) (node (node (lf 5301739535) (lf 136352529055822) (lf 1098997069891141706) (lf 5301739535)) (node (lf 1499191) (lf 98961281613876) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 891820484734795844) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 801722104512135188) (lf 3178821) (lf 3178821))) (node (node (lf 6107144219) (lf 85766739034136) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 1135012667535818816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429788191944442740780) (lf 9002641686692668473352) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3228021) (lf 101162317971492) (lf 3228021) (lf 3228021))) (node (node (lf 4362346513) (lf 9150359765465805717532) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 666609717040283660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905641107641) (lf 828737105475076104) (lf 136905641107641) (lf 136905641107641)) (node (lf 13086867480) (lf 882796793678037030) (lf 13086867480) (lf 13086867480)))) (node (node (node (lf 1122313) (lf 878307492936286266) (lf 118761349333052) (lf 1122313)) (node (lf 1581229) (lf 1116987273641558060) (lf 1581229) (lf 1581229)) (node (lf 1108004270018969750) (lf 990896932522786854) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490077) (lf 990868890009960460) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 105557411430416) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 108864469827654) (lf 1925315) (lf 1925315)) (node (lf 3244363) (lf 882786898073387028) (lf 3244363) (lf 3244363))) (node (node (lf 33537050976269) (lf 837768490630152216) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1135043453861691464) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007157) (lf 765686706262540296) (lf 2007157) (lf 2007157)) (node (lf 3539325) (lf 1098986069003108388) (lf 3539325) (lf 3539325))) (node (node (lf 30239724199943) (lf 7084387479601361141788) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 990868890211549196) (lf 1663051) (lf 1663051)) (node (lf 16846119099) (lf 882780300735184904) (lf 16846119099) (lf 16846119099)) (node (lf 107212853313564) (lf 909820588183748650) (lf 107212853313564) (lf 107212853313564))))) (node (node (node (node (lf 1335429) (lf 981879287706239020) (lf 891810589734125618) (lf 1335429)) (node (lf 1333122668064718856) (lf 963856087936237596) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59928551661581) (lf 118757188689940) (lf 59928551661581) (lf 59928551661581)) (node (lf 1056879) (lf 990910674404868104) (lf 1056879) (lf 1056879))) (node (node (lf 11476770955) (lf 981890282822516800) (lf 972892981386952772) (lf 11476770955)) (node (lf 33538930286643) (lf 95663149383726) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020317460381850) (lf 882810542271004722) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408175) (lf 118756651925516) (lf 3408175) (lf 3408175))) (node (node (lf 99516339626131) (lf 95663149137936) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543129) (lf 102259682246714) (lf 4362543129) (lf 4362543129)) (node (lf 7986815079) (lf 14497079400) (lf 7986815079) (lf 7986815079)) (node (lf 3359063) (lf 882796790993436708) (lf 3359063) (lf 3359063))) (node (node (lf 990879889489035404) (lf 105558753935384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268288241696) (lf 12818645087) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135043461982863540) (lf 972868788104249352) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 13086818320) (lf 7248609316) (lf 13086818320) (lf 13086818320)))) (node (node (node (lf 4630585349) (lf 1116988376039227438) (lf 882806689014251576) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 810742495758942252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 107758515421220) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3187075) (lf 9002677717688710758412) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017453136196747268) (lf 5637767203) (lf 945864780647383110) (lf 81000834017453136196747268)) (node (lf 33538661720085) (lf 9150422829054728552500) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353243) (lf 105015709335608) (lf 16980353243) (lf 16980353243)) (node (lf 3440955) (lf 81370840072212) (lf 3440955) (lf 3440955))) (node (node (lf 14429905047) (lf 119852807815184) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487963) (lf 1116998268757803072) (lf 33539064487963) (lf 33539064487963)) (node (lf 16846250187) (lf 6124949611188743929864) (lf 16846250187) (lf 16846250187)) (node (lf 3260771) (lf 118759201587236) (lf 3260771) (lf 3260771))) (node (node (lf 1564833) (lf 138546787237912) (lf 1564833) (lf 1564833)) (node (lf 97926090784102505085681668) (lf 909832137216704520) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781943) (lf 8117369107938839773192) (lf 16577781943) (lf 16577781943)) (node (lf 95668450738200) (lf 8117369124431514189862) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 2617368583) (lf 100066497462326) (lf 891820483057057852) (lf 2617368583)) (node (lf 11611226252) (lf 864785691555921964) (lf 11611226252) (lf 11611226252)) (node (lf 47834326425623) (lf 134153237332004) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 747674511205515276) (lf 3277077) (lf 3277077))) (node (node (lf 11745222791) (lf 119857706909780) (lf 111057923014730) (lf 11745222791)) (node (lf 30239992635415) (lf 1135006070465986612) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 3293509) (lf 8117396136133673811988) (lf 3293509) (lf 3293509))) (node (node (lf 12550643867) (lf 1134992876326060056) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 117653516157000) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852679219) (lf 6567707497755597504520) (lf 7852679219) (lf 7852679219)) (node (lf 3252619) (lf 14496006180) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 783712102706954268) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 747674510333100044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905708208312) (lf 909801896486076424) (lf 136905708208312) (lf 136905708208312)) (node (lf 119859854393368) (lf 9002956955159259398182) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 4899151881) (lf 107214866579514) (lf 120953259130940) (lf 4899151881)) (node (lf 63225610018867) (lf 1135001672419541036) (lf 63225610018867) (lf 63225610018867)) (node (lf 1794139) (lf 105014501408806) (lf 1794139) (lf 1794139)) (node (lf 3473695) (lf 7305793435686459179020) (lf 3473695) (lf 3473695))) (node (node (lf 12013723795) (lf 774704900767711248) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 864791189650931766) (lf 35737953558581) (lf 35737953558581)) (node (lf 1597603) (lf 118760812568650) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 8117477200926966628372) (lf 3391821) (lf 3391821))) (node (node (lf 85837127537679366701088780) (lf 98961684070424) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 136347495546956) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727329169461) (lf 882780298319003656) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506559) (lf 108858631045156) (lf 3506559) (lf 3506559))) (node (node (lf 819750800901554310) (lf 9150422815860589019164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918146) (lf 76973062479884) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727329366109) (lf 7748524298456525225992) (lf 68727329366109) (lf 68727329366109)) (node (lf 981874339434151964) (lf 7305793452179133595690) (lf 981874339434151964) (lf 981874339434151964))))) (node (node (node (node (lf 1335431) (lf 819750800632234030) (lf 9003001997752602951730) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 963856087936253980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 61028197556295) (lf 105013293449236) (lf 61028197556295) (lf 61028197556295)) (node (lf 1007711) (lf 990866691792273416) (lf 1007711) (lf 1007711))) (node (node (lf 11476885643) (lf 1135012670153392192) (lf 118760409989188) (lf 11476885643)) (node (lf 33538661834789) (lf 981880382318870574) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398294557) (lf 990896933328093234) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522863) (lf 76973062553612) (lf 3522863) (lf 3522863))) (node (node (lf 98966516703378) (lf 1135006070465789968) (lf 98966516703378) (lf 98966516703378)) (node (lf 106115288719541) (lf 1135009369000837178) (lf 106115288719541) (lf 106115288719541)) (node (lf 6912794663) (lf 134154915053631) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 91266444738596) (lf 3391835) (lf 3391835))) (node (node (lf 778273) (lf 5235081240) (lf 778273) (lf 778273)) (node (lf 106115624272032) (lf 74773166325768) (lf 106115624272032) (lf 106115624272032)) (node (lf 2023543) (lf 9002758780282980319240) (lf 2023543) (lf 2023543)) (node (lf 13086867472) (lf 6789167522324991524902) (lf 13086867472) (lf 13086867472)))) (node (node (node (lf 2483200005) (lf 837768497676632116) (lf 891813888537444408) (lf 2483200005)) (node (lf 59926403964965) (lf 9150395803058917769260) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 111057050353700) (lf 51132995625029) (lf 51132995625029)) (node (lf 3318163) (lf 828739301008506892) (lf 3318163) (lf 3318163))) (node (node (lf 774704907278172292) (lf 136352529055820) (lf 990900776652734534) (lf 774704907278172292)) (node (lf 101716973740181) (lf 864790090139303988) (lf 101716973740181) (lf 101716973740181)) (node (lf 138553297944732) (lf 107758515421244) (lf 138553297944732) (lf 138553297944732)) (node (lf 3350935) (lf 7748380189865518874644) (lf 3350935) (lf 3350935))) (node (node (lf 84626873552489231146975240) (lf 5637767184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 963875879145537600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68726792478797) (lf 7231754255613330292744) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178861) (lf 1098976173398310948) (lf 3178861) (lf 3178861))) (node (node (lf 1237135) (lf 6641602571436743295004) (lf 1237135) (lf 1237135)) (node (lf 15302435010) (lf 990866691188293640) (lf 15302435010) (lf 15302435010)) (node (lf 66528306077753) (lf 828737102253850632) (lf 66528306077753) (lf 66528306077753)) (node (lf 100066497314840) (lf 8117396146029278461990) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 11208302727) (lf 107214598160438) (lf 107759119401020) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 94563235069996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415315) (lf 860288695038050342) (lf 135804250415315) (lf 135804250415315)) (node (lf 3408153) (lf 9002776796880513089548) (lf 3408153) (lf 3408153))) (node (node (lf 1224988445433233416) (lf 981902377450422358) (lf 9003002015344788996178) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 1135006070466052148) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 107759388057668) (lf 1990885) (lf 1990885)) (node (lf 3227975) (lf 81370840268820) (lf 3227975) (lf 3227975))) (node (node (lf 14698373275) (lf 94563100622872) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 5637783624) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846332147) (lf 7305577260705321746440) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 134148203708452) (lf 3506553) (lf 3506553))) (node (node (lf 1368227) (lf 810733699934355484) (lf 1368227) (lf 1368227)) (node (lf 126457193447558) (lf 105012756185100) (lf 126457193447558) (lf 126457193447558)) (node (lf 8389615675) (lf 74773770502152) (lf 8389615675) (lf 8389615675)) (node (lf 783715955829489692) (lf 91266713714726) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 9195012228) (lf 963872585778118714) (lf 134148204101692) (lf 9195012228)) (node (lf 63225878437907) (lf 810743595539005486) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941))) (node (node (lf 14161436819) (lf 85767007469584) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 963870381587365942) (lf 4362543159) (lf 4362543159)) (node (lf 7047258181) (lf 111063493083210) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 945837292588253204) (lf 3408207) (lf 3408207))) (node (node (lf 85837127663781805736230924) (lf 864791188308672536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 136347495596108) (lf 1564735) (lf 1564735)) (node (lf 112434528969722038816768052) (lf 118756382900232) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 89620666875920) (lf 111057654333476) (lf 89620666875920) (lf 89620666875920))) (node (node (lf 8486322024707295297670) (lf 864776895597117468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128657491845314) (lf 860278798225293332) (lf 128657491845314) (lf 128657491845314)) (node (lf 114852675792889672658419804) (lf 891787500258377736) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 810742501865848876) (lf 891806191687614506) (lf 810742501865848876) (lf 810742501865848876)))))) (node (node (node (node (node (lf 90119) (lf 878307491996762156) (lf 1098971775352242218) (lf 90119)) (node (lf 7046897703) (lf 85767142047772) (lf 7046897703) (lf 7046897703)) (node (lf 59928551710789) (lf 81370236289044) (lf 59928551710789) (lf 59928551710789)) (node (lf 139105000128732) (lf 909801898499457032) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5033271307) (lf 107215269199936) (lf 891820485607211076) (lf 5033271307)) (node (lf 100617462112403) (lf 837765193840148526) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733373595) (lf 118760074985514) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 891789699013197836) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 819749693805658128) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 864793387868880954) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 990907373118521426) (lf 7852564549) (lf 7852564549)) (node (lf 3162451) (lf 990873289130475540) (lf 3162451) (lf 3162451))) (node (node (lf 121506840682637) (lf 864793387331960856) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 117653516222542) (lf 1581247) (lf 1581247)) (node (lf 139104664576181) (lf 6272640657369000624136) (lf 139104664576181) (lf 139104664576181)) (node (lf 98966985670672) (lf 1098993765584617508) (lf 98966985670672) (lf 98966985670672)))) (node (node (node (lf 1335443) (lf 107214061240366) (lf 990893079265771576) (lf 1335443)) (node (lf 102816082665643) (lf 783720897994670124) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618214931) (lf 105014769303588) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056383) (lf 1098953083654602760) (lf 2056383) (lf 2056383))) (node (node (lf 24740957921293) (lf 13086916680) (lf 9003002007648207601732) (lf 24740957921293)) (node (lf 64324987412501) (lf 819754093328646196) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995575837) (lf 105015708975160) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326259) (lf 81367887282196) (lf 3326259) (lf 3326259))) (node (node (lf 3691192343) (lf 105557948629008) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780468) (lf 1135009369000869946) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8121032807) (lf 12818677864) (lf 8121032807) (lf 8121032807)) (node (lf 3244381) (lf 945849385739436068) (lf 3244381) (lf 3244381))) (node (node (lf 778263) (lf 5235114008) (lf 778263) (lf 778263)) (node (lf 680003) (lf 801715506838388744) (lf 680003) (lf 680003)) (node (lf 16712130803) (lf 7305676339897124077576) (lf 16712130803) (lf 16712130803)) (node (lf 136352529055760) (lf 8117333095634495160358) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 13221568645) (lf 981883685752750132) (lf 118759604682808) (lf 13221568645)) (node (lf 59927477723173) (lf 9150404810258172526636) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 120959097602084) (lf 64327135158293) (lf 64327135158293)) (node (lf 3375377) (lf 118756651335692) (lf 3375377) (lf 3375377))) (node (node (lf 94568470126724) (lf 119857706909774) (lf 8117513259410799607882) (lf 94568470126724)) (node (lf 134152768102578) (lf 98961684234292) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810593) (lf 6980100156) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 801722101559345172) (lf 3506497) (lf 3506497))) (node (node (lf 10330428900450345582600) (lf 774704900767711256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078634) (lf 963875879145553984) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13429720636300764741676) (lf 8117197971152999383048) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3285391) (lf 118759604289572) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 774704903049543708) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 1098983321566609416) (lf 1630279) (lf 1630279)) (node (lf 136905775554777) (lf 972878683709046792) (lf 136905775554777) (lf 136905775554777)) (node (lf 13086818328) (lf 91266444918822) (lf 13086818328) (lf 13086818328)))) (node (node (node (lf 13355901063) (lf 1116999922186387510) (lf 990902974870536252) (lf 13355901063)) (node (lf 855780147877691534) (lf 94563235102764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164759) (lf 909832139229970470) (lf 135804116164759) (lf 135804116164759)) (node (lf 3375389) (lf 828739304229896204) (lf 3375389) (lf 3375389))) (node (node (lf 3422724115) (lf 85763786211344) (lf 1098999263142936668) (lf 3422724115)) (node (lf 135802102669463) (lf 7084387493895012302902) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 990900776048754758) (lf 1892547) (lf 1892547)) (node (lf 3539273) (lf 972885281584218132) (lf 3539273) (lf 3539273))) (node (node (lf 33537051025421) (lf 95662612267032) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 119852807913544) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846315731) (lf 666607518889443336) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 990899676335603748) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 909804096918732812) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980598971) (lf 7748515291257270468616) (lf 16980598971) (lf 16980598971)) (node (lf 864776894858919964) (lf 8117369126630537445418) (lf 864776894858919964) (lf 864776894858919964))))) (node (node (node (node (lf 1106053) (lf 107213927055404) (lf 7305793456577180106802) (lf 1106053)) (node (lf 7046733833) (lf 1134992876326420508) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710733) (lf 909832138022010900) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980541660) (lf 945830695518486536) (lf 16980541660) (lf 16980541660))) (node (node (lf 80396297311661228071944203) (lf 107215269249088) (lf 909834883848290372) (lf 80396297311661228071944203)) (node (lf 8929061900174174208146) (lf 95662746697774) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 990912328639266970) (lf 93465736896554) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 909804097791148044) (lf 3391789) (lf 3391789))) (node (node (lf 83418980840614172431630340) (lf 94563234840592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 7896071256936496496698) (lf 3825639449) (lf 3825639449)) (node (lf 16376438980) (lf 115455969452114) (lf 16376438980) (lf 16376438980)) (node (lf 3342675) (lf 765703198936973348) (lf 3342675) (lf 3342675))) (node (node (lf 990879889489084564) (lf 1135009369000722456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 1135024762163740750) (lf 1581121) (lf 1581121)) (node (lf 139104664461493) (lf 7231871349203642138632) (lf 139104664461493) (lf 139104664461493)) (node (lf 105564055535632) (lf 120953259130916) (lf 105564055535632) (lf 105564055535632)))) (node (node (node (lf 872488965) (lf 107214061289518) (lf 7305793459875714990136) (lf 872488965)) (node (lf 8633913991695816810658) (lf 6715425585324827770924) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 101161445556260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8658067521) (lf 8117234002149041668108) (lf 8658067521) (lf 8658067521))) (node (node (lf 81000833945388945089052676) (lf 138549404860488) (lf 7748542346939895201862) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 837768491569725492) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839352759550854397980) (lf 909832140437930040) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3506487) (lf 945837291111481364) (lf 3506487) (lf 3506487))) (node (node (lf 14429642899) (lf 5235081232) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261812) (lf 105558351347776) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315742795) (lf 134153237332076) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 97860561813540) (lf 3514795) (lf 3514795))) (node (node (lf 1319067) (lf 138546787221528) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 882810539452432392) (lf 1728707) (lf 1728707)) (node (lf 16577880279) (lf 7231925392399170682888) (lf 16577880279) (lf 16577880279)) (node (lf 107212852920344) (lf 6789203551122010554406) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 1105927) (lf 837769597188259894) (lf 9003002001051137835064) (lf 1105927)) (node (lf 11068532865973856059428) (lf 9150422824656682041388) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135043605) (lf 7248273444) (lf 64327135043605) (lf 64327135043605)) (node (lf 3490065) (lf 6272640659568023879692) (lf 3490065) (lf 3490065))) (node (node (lf 3154239499) (lf 138549404860494) (lf 990902975675990090) (lf 3154239499)) (node (lf 31339772796967) (lf 98961684267060) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 909834883244310596) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 9002812830075578630164) (lf 3195205) (lf 3195205))) (node (node (lf 6107389979) (lf 85767007469592) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 9298276011418640646208) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449731119) (lf 666607514057605128) (lf 7449731119) (lf 7449731119)) (node (lf 3277173) (lf 1098979471933243428) (lf 3277173) (lf 3277173))) (node (node (lf 12953329821) (lf 7084333436405832597532) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 105012755988492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905708437720) (lf 9002839845076273135624) (lf 136905708437720) (lf 136905708437720)) (node (lf 13086916632) (lf 9002893904764476096550) (lf 13086916632) (lf 13086916632)))) (node (node (node (lf 1677860873) (lf 102265520717882) (lf 115455700910140) (lf 1677860873)) (node (lf 12886327468) (lf 1135001672419475500) (lf 12886327468) (lf 12886327468)) (node (lf 1108003719927611542) (lf 990883183862710310) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522845) (lf 76972793757708) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 4832034832) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 108858899685446) (lf 1925283) (lf 1925283)) (node (lf 3260747) (lf 9002893894868871446548) (lf 3260747) (lf 3260747))) (node (node (lf 51129237020685) (lf 864790088797028376) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 5637783628) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727597867093) (lf 801715503818375176) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359103) (lf 945864778902454308) (lf 3359103) (lf 3359103))) (node (node (lf 56628540203047) (lf 837755297430192156) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 105012756545548) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298289549712696230074) (lf 882780301003620360) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 107212853329948) (lf 93465468174378) (lf 107212853329948) (lf 107212853329948))))) (node (node (node (node (lf 1597573) (lf 1116987276527599660) (lf 9002902918560800620594) (lf 1597573)) (node (lf 1333122668064702472) (lf 981870486714155036) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59929625468941) (lf 990873288258060308) (lf 59929625468941) (lf 59929625468941)) (node (lf 1056863) (lf 118756383457288) (lf 1056863) (lf 1056863))) (node (node (lf 13624254603) (lf 981891934036115520) (lf 8117513256112264724548) (lf 13624254603)) (node (lf 31339638579237) (lf 1116988373153185838) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 882803389875388466) (lf 1810525) (lf 1810525)) (node (lf 3440943) (lf 990868890815528972) (lf 3440943) (lf 3440943))) (node (node (lf 99516339626117) (lf 98960878764048) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705081) (lf 102260219117626) (lf 8120705081) (lf 8120705081)) (node (lf 7047274567) (lf 14496366687) (lf 7047274567) (lf 7047274567)) (node (lf 3408215) (lf 909818389160312868) (lf 3408215) (lf 3408215))) (node (node (lf 270363) (lf 1116998268757737496) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 630578720997998600) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117027414004498612) (lf 8117315064743311228936) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 10939367440) (lf 134148204068900) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 1409392645) (lf 1135002774548742190) (lf 882806689282687032) (lf 1409392645)) (node (lf 1417261) (lf 810742496027377708) (lf 1417261) (lf 1417261)) (node (lf 1089988771729391762) (lf 108864469516324) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3219847) (lf 747674506507878412) (lf 3219847) (lf 3219847))) (node (node (lf 81000834017453136398098436) (lf 13086916684) (lf 9002956972751445442630) (lf 81000834017453136398098436)) (node (lf 64325524299813) (lf 9297996781644673400884) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853149) (lf 101162049855544) (lf 14832853149) (lf 14832853149)) (node (lf 3178813) (lf 81371108507668) (lf 3178813) (lf 3178813))) (node (node (lf 963870385950048390) (lf 136347495497744) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67624059232307) (lf 1135012667535720512) (lf 67624059232307) (lf 67624059232307)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155)) (node (lf 3309923) (lf 990889780730806308) (lf 3309923) (lf 3309923))) (node (node (lf 1269911) (lf 136347495596056) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 909801897895477256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577650871) (lf 801715507442368520) (lf 16577650871) (lf 16577650871)) (node (lf 107214061027352) (lf 801732000385220646) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 4765048839) (lf 107214598111286) (lf 909834881834975292) (lf 4765048839)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 134148203995172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293461) (lf 6789167508031340363788) (lf 3293461) (lf 3293461))) (node (node (lf 95667109314694) (lf 119859854393428) (lf 1098989367538319434) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 1116991671688085556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 107764958167108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 828743702276407316) (lf 3342661) (lf 3342661))) (node (node (lf 14698127515) (lf 810742494416699416) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 119852807848008) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986896979) (lf 6789068426640514777096) (lf 7986896979) (lf 7986896979)) (node (lf 3277175) (lf 120952453562404) (lf 3277175) (lf 3277175))) (node (node (lf 319523) (lf 6862999529118679597084) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 860280996711710732) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905573990584) (lf 945830694041911304) (lf 136905573990584) (lf 136905573990584)) (node (lf 136350381572120) (lf 118758396723238) (lf 136350381572120) (lf 136350381572120)))) (node (node (node (lf 9195012228) (lf 102265520767034) (lf 120953527566396) (lf 9195012228)) (node (lf 63225878454323) (lf 9298276000423524368428) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398278219) (lf 91266713640998) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490079) (lf 7453367388276404027404) (lf 3490079) (lf 3490079))) (node (node (lf 14161207443) (lf 837755296490422288) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 9150449851752004452406) (lf 3825655861) (lf 3825655861)) (node (lf 8929278100447367282850) (lf 990902975072010314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 909808495837659156) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663781805736280084) (lf 1116991671687872536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95507501207548606221221916) (lf 138546787237964) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 112434676557187077582389332) (lf 891787497707962376) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539327) (lf 1098987168514752548) (lf 3539327) (lf 3539327))) (node (node (lf 1035927981531652258) (lf 9297996768450533867548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 1098983321835044876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727329366077) (lf 972886380290555912) (lf 68727329366077) (lf 68727329366077)) (node (lf 1116999920441557020) (lf 8117450191423830261802) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 1597575) (lf 878301994572759086) (lf 1098976173398753330) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 1134992876326518812) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12322920488879339945998) (lf 81371108990996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974959) (lf 990866692060708872) (lf 974959) (lf 974959))) (node (node (lf 13624369291) (lf 1135014321366990912) (lf 118760410021956) (lf 13624369291)) (node (lf 33538661834773) (lf 1116988373153251374) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605901) (lf 990889780932476978) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162419) (lf 1098955282677825548) (lf 3162419) (lf 3162419))) (node (node (lf 98966046916740) (lf 100060658843664) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 102260219150394) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577781959) (lf 120953259155548) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 91266713174052) (lf 3473755) (lf 3473755))) (node (node (lf 221207) (lf 5637734424) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 860278797419986952) (lf 1597507) (lf 1597507)) (node (lf 8121147479) (lf 6567806576947399835656) (lf 8121147479) (lf 8121147479)) (node (lf 13086916624) (lf 765703200144965670) (lf 13086916624) (lf 13086916624)))) (node (node (node (lf 4630683653) (lf 107214463893556) (lf 8117477220718175928376) (lf 4630683653)) (node (lf 33538124898317) (lf 9297969755648862617644) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045651) (lf 115461539381284) (lf 64327672045651) (lf 64327672045651)) (node (lf 3326211) (lf 76969840771084) (lf 3326211) (lf 3326211))) (node (node (lf 85771370446980) (lf 138549404860492) (lf 9003002008747719229510) (lf 85771370446980)) (node (lf 134702591025331) (lf 9150449850652492824628) (lf 134702591025331) (lf 134702591025331)) (node (lf 778331) (lf 111057050353724) (lf 778331) (lf 778331)) (node (lf 3375425) (lf 8117315071340380995604) (lf 3375425) (lf 3375425))) (node (node (lf 10330320810210796666888) (lf 117653516156944) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 981890277923455040) (lf 138001260109995) (lf 138001260109995)) (node (lf 68726792478765) (lf 7305541231908302716936) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244397) (lf 101159096746020) (lf 3244397) (lf 3244397))) (node (node (lf 1564823) (lf 6715389547731715719196) (lf 1564823) (lf 1564823)) (node (lf 13222035588) (lf 105012488110088) (lf 13222035588) (lf 13222035588)) (node (lf 13872528070710259515448) (lf 7231952413996934955016) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 107214597963800) (lf 828753597881057318) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 13355786375) (lf 107214598209590) (lf 107759387836476) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 94563637723180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748119) (lf 105014501015590) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424537) (lf 828739301277106188) (lf 3424537) (lf 3424537))) (node (node (lf 1224996691971784716) (lf 981902379597906006) (lf 1098993765584797778) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 9150548929844295155764) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 1098986074036666436) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 1098959680723976212) (lf 3260743) (lf 3260743))) (node (node (lf 8043618171440365453450) (lf 94563234840600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 117653516173384) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443662547) (lf 7748299118475156291592) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 891820483057057828) (lf 3539321) (lf 3539321))) (node (node (lf 1400995) (lf 810733700471226396) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 882810539720867852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255135803) (lf 74774038937608) (lf 8255135803) (lf 8255135803)) (node (lf 810737553593761820) (lf 1098969576328986662) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 1122438) (lf 981886984287633466) (lf 7453376426261984362564) (lf 1122438)) (node (lf 92484965266054652776169490) (lf 810743596075876398) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260709) (lf 882782499758440460) (lf 3260709) (lf 3260709))) (node (node (lf 1220629) (lf 1116978477548142608) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 100061195894838) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 111057922941002) (lf 7047258149) (lf 7047258149)) (node (lf 3440975) (lf 9002956945263654748180) (lf 3440975) (lf 3440975))) (node (node (lf 86322065875085) (lf 100060390408216) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 138546787287116) (lf 532543) (lf 532543)) (node (lf 112434676543674628493180980) (lf 990866690986508296) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 107212852920336) (lf 111057922768932) (lf 107212852920336) (lf 107212852920336))) (node (node (lf 3825524773) (lf 864776895999770652) (lf 3825524773) (lf 3825524773)) (node (lf 119860392116362) (lf 747678908379611156) (lf 119860392116362) (lf 119860392116362)) (node (lf 114852675792889672658419772) (lf 9002902895471056437256) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 819749701120606252) (lf 909820590197129258) (lf 819749701120606252) (lf 819749701120606252)))))))
set_option maxRecDepth 524288 in
private def p24086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3289fc1d50a0244fa19dc38106750cf61c0833c88f712fc23d44578982115a22cc4c108b11086261842087ef0e941fb43f5874a0fd2217c3a7085d098e0ef8262a32b0e248ca43c387520f0a8c0c389230146361d7918ca2db14cc8b65155875a45528abc3ad22ad45261d69148a22f0e8488b51318a0a44c28d3c05f2269451e1c09146a2a70eb48a94195875206528d2c04b0de143f625c90fca32301341df4267871a099a116c1df045908c60ef8230845f077c11743bd87520ef21ffc3ad07fd0ff61d683fc85d70e2c17542ef87160bba178c38b05e110ce1d78432869b0e241a6434787120d1a1a2c389068907ee0ee81fa83ef07740fb41fd83ba07f2119c1df04650a260f08288851b0784146443b875e10ea21ac3af086907d60ee81f487bf0eac1ef42e987160ba2176c38b05d90a460f0829085170784145428f83c20a3a11ac1df04690f761d583dc87b30eac1ec43db87560f6a200c3ad0801100e1d6840288730ebc21c50f5875a43d274cc1df1d3113d627a9190a23b0e2c88e51a3809a0f1232fc75b0cbd468601f83b88d0b1d6c34246ab8eb61aaa113c22706893b0e0aa818a9d7b3af4761426384c60264118519f8a42174284ac1e10bce17841484ef981aa034c01543b987420ee2773c4e7003e07e2578caf1088e110c7734af19df2113c84a497f95e20c544bf4fcb8bca12e43054af193220c0c5784437875e10da75ed19f1d7a113c7e5519f888e110c75d519d838e0d4c0a58176a337111c84b5199889e111c84c466f8d9619ba8cbc14f0bbe109423d51958bce0d1a8bfd17f1ec63aa42208f668787011c1e147598eb61d62182c31b060a0c5c4be518f9bba35240b68d649fab3f548c7817102e634c28c7cd6302da351a7eacd591a7605bc6ed4e91880e10547484fcf9e12429c22290dc886f15ac21b4985a31e2612761cec31faa11147e7443781fa10da8c9c9a300de24da8c8c4e7003e07ea1a4c3890691463e18a830315ed26164c282fd132d46360798438a317005c00f8076a313011408d9187803601da8c2c5210c550a060ed8280a3070ebc0798436a303179c1a4517fa2fe3abc21e8eb2a2ff112c2228f80964b2d0450c8353164945f61d7843692ff25fc17e8990a2f71f2c18a888aa2f3011403e51778196097a1a5c389069545d61c485e7069542e60aa81909d3314e40508232876b0e841da4e8f925a28140538a5a9d033a0484e83e521053a061f383e3217125de4bb8e811cfa101c74c4e8192ee3a3c2028e80a2e70f9c27e83b89d1f102c4bbce8f1d16104473b42f985f225dc8b98aa506322aaa8b9c2ff060e2afa4bbc2f912ee25ac180896ea2e318942ea463d874a14cc31e916ca14b103420490a4a2df00ec8b5516d83b20234111516b8a060eea36ac72d0da9195e39686568cb31af432c4e219c1a38842218deaa2d310442098d4aa2cf459c22684411c25459e70684471c4117be27184e50bdd166e291859a873b0e1c0e9839ca2cb18bc1ca50ed817243b4030802aa28314040199140a2c714042fb854a8443141429881d9010a44c411091618d0e19ea8afc0c70c554576133809b0801456e04682208d3f1d8434f42d987060b628acc035076d455e04b83fea2ab055c0a983fe8d271dc434946698ece19a2063c5e30bc213da061c0c30022031a0fcc1dd03f1454e04b84008b3707742cd5151870e0e7223cc47908f6103c8a7c1a101bd45362f284b90c19452e0a6847ca293025c20151478bbe053c19d5145871217ac31543c1871217b43154195809a0f020c9c193035e06528a1c31506062bca8a0c1d5227f0adc12381e4a27b179c315513b8e7e19f289cc5f5082e152a89bc6350d9944d626f84d907b944ce2fa844d0afd44c60ea803904920792897c043018144b62fb8548a25702f4894c17f030a0702893c3b70a964496368873f8eaa1cfa891c2b7224317dc2bf511f808601e288ec5b7026a0bb2374c6e90ec21b3288dc019002201e288cc1890235445e283803f089e0eea88ac44701d20442889c50905760792888c5b7026a11aa887c67f0cab1d1c32a51098252167c0a281238b860476331872f0eb902060918013023901fe040800f00fd15361d691088a9315342678548a21b03bc08c510b8a5e102c2a551098a7202842005107812a098411840ef81de03b40e04f2984823ca2876c17f030a02e40e080ed03ba02fc015817f030a43b287cc1e1058243e2370c72d0dc11b663b086e88c6b18d436c510581e2047a37bc7490ded1a1e3b086868e770a4c090470b80420482375c6db0dd518e631c870a8c6f18dc39d510381e6046a880c02102351a8e31c86a28db718dc36d43bf87520efa31ec3f90c7a1a3287fc54b0dd21d8439e46f187520f021e2c3a90a1a0f1231ec63d0de11a26350864d8eaa1a22099c0f3024104c63a4864c825f04bc099802a825b04c4096802aa1fb17940ab8490a1f7032c070441b8a8602ac20d459b80d207ea0d4c1a90342177419e86030d621dc43b1439786fe0e5a2cac0a701b10bee2cd84dd0b290be687d82f906260bec4be42f9a1f62bdc17c8996a1f70c3417a830b130943e60788561051943de0d881b7032143d60a98157080539b67368e71082641da736c415082239b2879c3e107ce37da878c425117143be03090ed80ca0702875c0490241) (q (ReplayFast.packedGroup 6 0x168416d50cb826a11ba84fc59f0b7d3a560a8818a8e2725dc3b3908d082a434207bc0fb01ee0702388d0cb1d2a102484f445188a21c44389871b0cca11ec0cf813ea4130e240aa81c0a40f05541a5520580e211e28eac12b23a9480e0aa9180a40315842cb51ff8976074485c512b838a193c336912a9093212406f51fd808602f28fdc1c5020201c43a28146a3f301c40a251cf8392473a8fbc19f067947d608081c302ed47ce2ed8602a3e3198c35745b18c4a16c42db91830921451e1399146a3df03c414451ed826a11b28f3c3af075a123a8ecc155031d47562d182d8a2eb2b8c0a24ae5a3aa1bfa571c65f0c811b3e8dc86008c6f18dc3674adf8c4e183256dd16b07312b5e1c491e695a70114899802a9593011c1df4abf8cbe1b0c1cc4ab59bbe3f241008f5a8cbb070c08181470cba05d2555c157096e0642540c4db09d6165a51ec1c900de03824f0c39702f219b4363491b819a037a425d1cb07711be60a88153005511e6093814485a7246c4f08ad315922b5c06682d3039a2afc13686f9147a191c03980ab01b90b4e06682d308f228f405580df0c8e1bec37c8abf0aae2b9430691d90bce185455a835123ad1be637d869304d62a042a791e504be47ac2108ae307922aac56f4479819a07441368269157e2a0403983cd0c8e1bec8f5847915c602ec2a0c15703210b4e06682d3147a02ac2a080df0ca21be2169c4bb15ca09b41348abf05a62a02373c6510dcd212609886728dfb1c7437e4745a39a0382380c15522e9188e312860c8b4b19143a245578c5e0dac8eb4541892e12dc25d8ae315ca0fbc20d451b8bce183223cc1d10a9e47ac20f8ae307da055c247818f083303cc08f42d38c5e153c06684c306fe212c4248497096e2b8c56d85db23d60fbc1d986fd0e0a1c0437a871d0ca21a743648623083211e43ab839905a6146c2ab853d0a8210942d245af8b5e18aa8f5c3ef23d3153c20f51e78bd20d242b2c5650c5547962a7825ca3c700ec05a51b78bd60d2a4f0c91b13c2071456980a915922b5c06680df02621b148f18a8104d609a455f8a3d0dca0da48db8ae4a3c7071405480cd01be04c436286470df61a4c2a7875704ba108420f83c907de2b7c5718aab157e1b9457291b38bca12d43064aab84da28f40f4821b15562ad42db83c08dcb0db48d943e98dca0fa28f0c0cb01bd477e0a585dd067916962d284d6a3bb0e5c30191db8e8e1b028ecc41f07da0fbc57185e52361475e0e680ab2379475638c8458a39f473c07151d380e203828e8c04b077d473e0a291cd8cbe192a8e5c6830dad47263498646a38f177c1f7847ca2d745ac0a251c5825a0bba8e1c0d1084112562f68494a383032c8de51bf809202fa8dec39722de037a8ddc71b0ccd46e6337876c8cd719ac06f51b795a6246c5648ad700e6073406680e10c8e04c437d86c507220e5c17e86151556107c210838b07de0f245718adf0bca16dc31551b5825205128d9c62f072d46c60ab8492a35f01cc07051ad8a460f7a8d5c14d094646a62ed847ca32f05742f68492a2ef040c0bb5173827e1994391516f8c9e1b1a32ec6690cb945ae33186c6a2cb109423d515d8df6191a8adc54f04bd456637d84208cd704c4335514f8c721b4a8a5c01322f944e603780a701c544ce02c805b038119d631d8674a257453c0bc51278bb61cb2891c0cd01c1444e07e856b051d441e007801b024111e625f8478a1db012487650a5809244aa4c2c3a1224d1dde1d6915c8eeb140489947738a12448a3b8c501227116560e28594844f0e24113476f897e465a3b3c40f21491d9620a916e8ec300d48b9475b8bc618aa31ec08d0c791d5e1c29176860b0c144c2475586fe45923a7c3a122d5088612482208e930e848ac472f8a66456a396c4bf22951c8601e91128d97077c883427f83b609fa1ccc37f073109761c2825c843f076410f422383b2088a112c1d904490fee1d283fa879b073487d43a387460f321e9c3a307a50b6e1c182da84bf0e1412f4259870a09621fcc3a507f10b5e1c182d684b70e1412d421d83b208720f2c1d503c90a0e0ed8282872b0dfc1ca439386fe0e4a1c8c37f07210ede1d083b687770e841dd442d874e10b21e7c3a3079d0f461d183d087ab0e8c1ea4429874e10a2218c3a7086110ae1d3842a88fb12fc23e441f8986107a338c6cb0ce11b2636586c88d3b1b2c34e46658d961992328c6cb0ca106b639781ac8cdb1cbc33647038e5e1c0a35ec72f0e41193e397864e8cc71cbc331400d8d7a0032341c6bd0d05191635e86448d4f1af4353463b8e5a18ea386c72d0e19023e3a4808e8e031d2438046998e921a6238cc75b0e311b963ad86e48e8f1d9c3b2471d8ece1c7237ac7670de91ace3b386b28d1f1d9c34747338ee21cca31fc7710c7d1c6e3b8871a8e2b1dc438a46fb8ee21bea358c7710d611aa63b886a88b4b1d1c2d247398e8e1d3a394c7470e511aee3a386ba8e4f1d5439346ed8eaa1bb235cc7550d71190e3aa86428cf31d8433c46338ec218ca383c7610e0d188e3b986228e6f1ddc31147358eea188a399c76f0c4516963ab85a489af1cd426b47318e66135a33cc73109ad19de39c84d68ceb1cdc26b41ad8cee06b2339c675035919c633c81ac8c8319cc0d6463f8ce206b2047c641011d003631f800c8c7718ec00646338c66) (ReplayFast.packedGroup 6 0x335c2858c4a82772e7c13a813a8c831aac3204ba587120e2c078829093c704a484f8731823a050234ec38b070e0c141968c2c8b2713ac2c9429b93c6310a13ec295186109ee007801b023d09de1c58387244509d613a827705262ecc13d8c4b054a328213dc293176615b41c5838704f630ac14d9223185909ee1498bb307160e341528ba484ef09dc66b8c33243e083c5d742778d3a319413d827d186e083c34e827719d909f613d827d18a2083c398427d84f60f8428b838907160e345df921f1736014c01a81f503ee0064271827c977f083c13b427b8d3a33a46258d27243e2efc1f1827b17de105489891cb0e913196632851119413196632851187120e2c1c68c6903e909d61c4838b071a09d42888c6518ce31a600d829109ca07da633c38b071a07d2632c38b071a30ac5d2c1f500ba083c5d24bb387120e2c1c6828b0512139400d81fc97470e241c58cdf246e3252288c3890716335c6258d2b1a4e32841d0804124821584145829105823424149801301ca008460c8cc5088a091c0f286810cae1b54088876502c202fc5f742758d3a0e241c5838d03b62e8c66b8ce91896349c1d0921f177e0f8c13d8bef082a1d2436686d70d0644c413a81f503ee00642718511046a19e42988c8a84f71a7467483e300a601041c5838d176633e40fb8389071a138c288827b1916318604a823497670e2c1c681f709c6454a5d1cc6118ca2e8c90f8bae974709dc398d21f178509de13b838b071a07d40fb921f0032138c2008bb484ef0e845d981db07da101c2978ba304ee09d4398873f0a8d2ece34e838b071a144428b81fd00ba2eca5d1c62707120e2c1c682371746138c29d81fd003208b213bc40700821a740f286810daa0edc1f0921f176509d61c4838b04ee09d45744ba387120e3411b823d045e487c5d14c6598c2487c5cd4c6187120e2c1c6820f03ea07dc6198c51009e00642718511006a0f9c13ec235184e09ec2008c3a84f714c41d081db07120e2c203808d076e1b3433c863304fa09ec5744c5f87120e3462ec539014208d25cfc13b07160e345cf84d903ed316e29886789847195c0884bfd89c610025cfcb9f02752f4e26180d103592e7e1c5838d0de2003c0fa469d87160e34291806903f9096e28281e52276442a09dc13b17fa096c8c88c608af301e428ac019017d144e11b826e84b7491c636825b082231d212dcc230082142c9238c6d24420a4c289843d18d631a462f869d03ca1a0436a83b704b631c2289cc230082142c910829307761b5c34185128747145c1d1425b82762ff41f083e718ca2e7c91684e517a504ee12d813b18f2113c2238c6b18c231a428a867b0c6a31c42bc84dd077e2b240098b9f245e45f262cc47f229115e612d813b18f2113c2bc413b82764914611803d24420a4c28a86810cae49240844bd387c2319422d805f07bd04ee09d8c6a9723021c05a413b82760e2c1c385cd065904ee12d80ff2442317409d8b9f078631842228c6924820b1212dcc5f248a14549108293184600f434086570222493463a8c670cfa1cfc927825b06da15123f3c013004202fa2f9c35306da2ca22bcc3bd18c11456611803d2496308c91082930a27493c0f2425b84b6317a1bbc05f00f1096e91d8c5b070e15e407f81b503760ddc0c5838917a605b44f68333066e0e2c4f38279184631c427f92210526493c01e81e50cfe1aec1bd87e7071a273c33d81d517220df463a8c670be619e4289851504b50dde91d8c5b249e48ac1bb833318b10dde2bc9221184631c427f8293249e00f40f2867f0d760e241c38377161a040c4c34c5984a6316291dd23b18f2308c6389221057e494291dcc2318e213fc9108293249e15e401e81e50cfe1ce407f856d24760b249208c69088e1dcc63a4b0f8d5e198c0a045798c5248845fe925305860e2c1c3832d0b9e31c49218c79057a316c62f82f3184613fc1c4820f245215e462c833315ce261c09381430cb61aa49088471161d15e691d8c2324420a4c1298bd318ea44c42fb867f0e7215e2921c38b070e490a929cc2318e249461068c5ca49f1a7462f524d9846492e2858c6109f20ef2924cc5f02e231b4923c4c518d548ee2aa923b18b5491607480e718d2490462d52438b720cb2920c389071648fe07e856b052148f607f82caa4770e241c585510aa60a4407e8c6898cf14c46338c588c871cfc2a240b18c8602c239bc003000a088c34482828d3b308c1238c7484b7096c34e8736a4570e241c38a49245648e61c4838d246148de2b0828aa46b0d4c55b4085810a02d2633c389071a14b429782350142319a919c5f10b31190e321867c93c70e2c1c383298b9a0ca24ecc18921d5275e4ec89d706aa278a918c095045948be229845b18ca0f4e1f2851700a60f4a916c45b23050f0e28683c2a443308c1c5838718e20834910522b86663162911d223064d48a61c6838704dd489e2af918ca44b0e2c1c38324a4470e2c3148387064a1742910c32518b9487e1c5838d00ba07d290ec3670ea9486e90d8ab906aa2aba90dc35b06ce2c1a8dec1cd237915962b48564a43302a40e28178a42f14348d251e981a247a290ac15d0bda12428b7d16f073116d62da82f0a427074426552118b4604ac16d51df86ea086c8ef520f8252167c22b46b58d561ad2906c6830ced482e183812721a3))) (q (ReplayFast.packedGroup 6 0x1a842a58a310ea70d5451946d79a5e32e46868d19191a157c2e686d718c11a8629784070d411cf639e8c5f18c234046798caf09b613ac2e685968e7b32446428c7d1912321c641855f18b2173436bc4db0b2d1a862a585f104a6324463e8c870c9b173417d45518a1601046008c5f247231846078237183a14b426d84eb080e079433e873f22c6152c9198c2084fb0a7409d838907160e3413e429b8d921d7a13ec33314f207a4551427580a230cc5e7827504fa30c46168c2b0aa20a8414d8c548aa30e246188051185630cc5e7827504fa31ac613833307162a8c09d838d03d229e213ecc31185a30ac149827d17f20b0c62a85070aaa19342a88c2718be48e46308c3b046e314429684070bee458c2bf869d8e721d022a8cc2d05863154326850700920a4c618862707120ccc2a880e50d3a046c0c4860b16511a761c483870bf2311c0c489f306da2c322a8c3330aaa0a0c34f874b0aa119360248443089230fc62380f3223115462bf85f718a109f661581b5037603fc13e8b95031d144e14186a70ced09f613e844b173d11f60e58398859f07a409d42c78c620e6213ecc3107120e1c13e9239184e0ccc16389f306d22c32163c38914990a561b68a5084fb039c149827d09aa13442a88559187e314461882370ea610442038c47187611fc3f3843884fb30c414980e7046e0a546138333007e0e8409d81d707120e2c1c682830d4a1a8435386570c9a09f4088916d187e05c461d8c4708fe45245758a8718a214b40f785030ced0a5662f8c611876314429684070a061d4a13ec6270dae1c3c217847504fa2e54306427d98a21d3c20884bd188d0226208874e80ab075c0448055001909d65e7827504fa30ac09d82cf05e60e241c58c31052a0b146358c2706662bbc4f28189188e17ec628427d84fa30ac09d82cf05e60e241c5838718620a5416282c708fa162c61f8aed15ee10f41a98c47031227aa14ac29502760b3c1c4838b070e2a8c552833306a2309c1298a2e88fb30ac1628aa9058d09f6615827d0b7230ac09d82cf05e60e241c583870d3a11f418c82f915ce144c57c856f18aa2aa461f8c31087a0d84623818913cd144e6288c2b0be230c416383331552309c61f8ae90ab203ac39e869f050111f62dc869d009230ac09d82cf05e6144c6288aa9187e1564075843d0502311c35081890e7e11f461889e50666309c63084db09d616424f2c38907160e1c5738aef06da279223ec389071617c46188ae908fa309a574c50318be48e46308c3b046e14b4203854a9553314431381bb01e6157c21c8aa9188e124c62f8c270c1a0e241c58c310bf60ccc5774aa98abe03cc21c8c51031211fc61d840718620e241c5838712f727a4579835315d11a76615813b059e0bcc1c4838b17f211142278c3f18aa157c61882c51546165c19984db18c2309a289cc550886112461f8c4703120b1c099447d866625ea13acc2b02760b3c1c4838b070e09f413a8aa915ea2bac18c8b0308fa162c6188355160911f6615827d071604ec1678aa905e60b1a13ac13b059e0e2c4c14051a482014423e8c33179e30fc28982930d3a31541608bf904ea11145fc8c3118d6309c628853104821d4c2088b9f988e2e562628c428ea700fc1c4838707761b5c36886590e7e04442a5836d0e9b0d84586469d80a2490423e8bcf0a260a4c619874d174a2fe41c4838b0522039400d8c3f0886154c3a9869d0af91d4e221855307421d2c3a887390e0e10b42298b950ea631425cac13b03ae14b427184d707be147461b474d98a213ac6308c27248230fc2218553052614c461885f7048215fc321874c8ea7154c3a94513a4820e241c5828923de0a2c07285610a251d4e222870d0daa10bc88b8475080e452461d451398aa30fc6198bf918621d4c2898c508ea7189c3044513889e00fc1c48387057217dc6388ab715821d441a98c2288fb014461984fd18950146138813b00a2142c2848b9e80a3022c3a98c6d0082490409d81d7071a0e1c60c8b951a1211f415d81ff00a2144a23ec13b1a5611f4645c1ff1969144e289872098f314c42a34c75803203022bcc0430af1170e1dd91250a8d09d6072827488fb0e241c58561057e0a2a045cc6d19ad01462a9844701d20e9c09d81d706fa19ec340867f0e0e195c39c842d085e4454087857d0afe167c09485db094605340e1862d0b8644243ae80510d7a06b4319808b08f92e8e0ff813a973f2e8c66f82bf173d31c6223855322411d4e636813b07120e2c8f782bd0ea62e7e0ff8caa8ea70e2c1c491ef05260e341c38041173e1d4c3418bdb8a2607925cfc38b071247bc15e813b173e07fc5ed4b9f87160e248f782bd174a03c487c924104e231d46388b9f0b720e2c1c38c79060a329a63cc5510ee6349a5cfc13b03fe2e7a630c389071a3182638c13b03fe31c263ac04918ea012422184492232341263acd11087a44646924c7187160e248f782bd05262e942a88271173e15f41c5838923de0af49208271173e110c6584c6d840604ea1bbc04306ed31ae12992388ee314c43b84c69a276151a633c5310a5e322c62f8cf88e6f0ccc39b4c6597ae317c5f24bbf80ba45e25d9c38b070e0cb234ec5b90d392ebe2af917c973f0e2c65d90f9192509d607483890716490414885611a2104ee5cf813b04ea13fc27e8c3284eb) (q (ReplayFast.packedGroup 6 0x12f2087c2bb03aa1c3c31c87070d061d2c390857f0afa149c29f84d6814b0aec0ea8553014a1c3c38386590d061d2c88a87210afa14a40568b52814b02942a980e9085e11d42018e0908ee38642628e1e814b0aec2a980e90dae44c433d86810cfe1c1c32b8739085e44542bf877508ea05842f884bd1c29015627c84d90cee1a34107855301d2136c27c84d9074e015409c81db054e043c32b870d222a05bc39e83e500a62d4c052863a8273136c09c840f08023cca0b1c51707ca014c1e8413989b22d4c1f283dd1e61043e3a885530afa16e402a857f0eea03a41d381390c72043c79b84c51e69043e0ed810e827310b4217873d08a611d41e386b8821f149c29484d70a7a2d4a02ac55301d20e9c6298c4f1e760a9c351828105061a943a8857f0afa18b42ee85b90b761cd43878659222a043c0b6816902c605bc09c86030ed21dac35581ad035201542de82da8d4b195c88a8f8b02de13147c846a38aa61a9434f870d0e9615f42dc87348d1b1364107821104121a347a686a31e3d1a3610482110aa603a426d84f909b2273c4f088b51e260b740fc8f4304ae09841ef85511e46114c7a281d904861cbc216870d0d19278626c81fb1e25273e15c8c7102da1d4432b9114916b0f945a9840f08023d1416e8f168e7b10b422983df1ee213147b947358aa603a4216842f08a611d41ef86b9880611cc7c58f791ee2103c353c3e516a519de33b820f0422082471e8e370d470b740fd46a18bce182233bc677054e0aec71d46778aa603a41d38209041e38dc71d8e4b03f607e40ed82cd04c20a0471c869f0d4e14c43a586770a4e15f21fcc3f91c9a083c6a643f987f23e641078e2687f300b41fc8d850d4203a46c291310d02195c088816d1bc11a8615a8de087f30fe41078f8c87f31364007820f07f2105c2628f9287f32d4c1f283dd1eed0f2e20783f8801b13e4350800d21d23e5c74f83cb0ceb0ad483d43cb81d200b489886810cae04440b6907a801b03a427c802d0aa600348718f891d26385c0ea824905761a8c390842f0d0219fc23a86570e7244542bf877502c217c425e90e0801b03a426d84f909b200b4008800f07963e547118e9d03aa0aec006870f0cb21a0c08791150e4202b433a400d8aa603a40168011001e10b4217845308ea0f7c20190c121aa014c043800c8797154c07484db09f213641e58e491a921a8c217847508063a3423b84c51d2d1a8e15d81d50e1e1c1c32c86830e96043c390857f0a8619d603a8b52801b0aec0ea855301d20e9c319800d0e961c3c35c43cb8dae0f2c15c8f5887971b5c6c0855301d20f2c21687070e961dd439a43cb8dae154c07483a708a60f7c7ba80530e7a2d4c45a83cb0d4610bc23a84031efa021c29786748d471c1c3a586a30af91cf620b8735898a3e3a36bc55301d2075412482bb0e4219ec33f87070e721ae6216857d08a61a8e2dc84728d433c2c7868eb51c621a8c3508f008d470adc76e46a18aa644c433f87390afe17d4345c4c51e0919ce2db90ca8aa3136c26c83dd0a97006420043f1808207921bec0870a5e103c87f83f885ab07941bc82cf8d7219f2114c22902b60d1210ec0eb053a0a0c10e81e484ff00f419980e704461a2c34386a30cf60a0c26881e484fb0b0490042798abe11fc8c6421f8042030210ec69f0cf507be2038bf282cb071c4f0408384ea020c0b241ed88fe455a0b2c13b04063312047cbd30e69020e13a8051036a06ec0478bdf17b22f2c0c580410a160a740b281e50cf619f4341873f01062fcc34f80e705061354343821d18ca101c2a3408381ce0e841c5838d070e0ccc5eb8c6503da2fcc0b58355139e020c4f341ed866631941b0816b17e5020e13c808282d7101c297854a810704ec0eb8389071a07bc0f686770c6614b4041823482cb091c5f9408f84ea01440478c09007a325414e8cdb0a0a091c0b2867b0d0e1a7c0b5821d81ce04ec199853105aa09fa0b5cc6b18fd023e020850b04fa0a4c16282c902ca1a0433e86d50e7e023c601821d02d6087c2258c9d098a326a10fc3bb1946087c29884071932025c16783290b2217c42a2432989b61002167c4eb0801087e2e68c9a82d70104285829302ca1a0436a8c7b02d6317c1dd8c99080e328a10ec237047248e463d408f8082142c14981650cf61a7c343808f0652087411b82392472300210ec21d18d6300210ec333059e087c10e84d50017002c14142cf8666307429882cf0446002c13f43298082142c14981650cf61a7c343813b01ce05ac11c833304fe0a0c26a82d583d2087a0b5cc6b089632242628c8682cb0e341c38bda811f0a4c2858041071a0e1c19486a117b6039c14983a10276075c1be838b071a0e1c33d86810cae1b5408883bb02d605942a8835315ea2a3416a827903de07b433c86330a5a0fc40678c61011e2e4c339455182760e241c5838d0aa11a8609d838907160e343504329852604ec1c4838b071a0ca460086a18666154657581e9150d0ca6285804118be48e46078237183a079420386810daa0eea13ec38904fa0ca4601829d15660ccc2a84329871206d40dd8387056a2acc55e835306aa277c56e84bb031d09f61c5838704fa300c2278ca519362e8c1948c9284fb04ec14e827d0aa21114227844b03fe142c0208389070e1cf436b82470a5e101c0f2867d0e7e) (ReplayFast.packedGroup 6 0x344631681c30206214e2b7873090171f1418388529013202c40484f69a1b00741ee4755829a18fa0cfc10303960db425487550d861b1c32f866d033d1cc609385a10e610c2e18582d282b7056c1184cb5895232d2684c4711605341614283489a0307740f082ea833f067c0a04cf3a09213148274ced802e00940624ce9820a15cc3984cdf8092046a66dc3af075611a266bc7b10f6613da604c2b91f19184e7ba83e31ed11716604895712c2041c4a345c18b8a184c2e04cbb82ae10e265cc0d703812b965c2857315a91bf65c986fd172904ae068812b15c932d630091b902ed32c62ba82d282f702b40bd45ff8ae217fa572c3c90b462b92657ccaf06320c344ab4caf92b20c4c5194cab898a173a25cc4b923611cc639885be994f036c8e68bca994b47340a14ca38152270a650c02118c3006c06b4c37826a0bc20a3c62d028d2bb630c8aed07ca05f222bc12b08ad302661b8c09137930de080810314752bae19085d08c332bac6308ca11f2d05f60be8c368bff17fc30c85be99430a9c15d8f3895cb2b942104c9d8766129c73e44598252116264dc1b705e10b6609382d888b30f242cf845898c32bac75a4aed95da318264cc3b3094e040c7744493896a124a64ac3ef14c130ae7408c2a99271d548ed91f299230f9c1f28f5e82f704040bd4c8d80820eea645c0ef026d2b8e5718140991303e40e04c879c46381c2078d48990b14741ea4c83880e1d3a0acc15d02b210e263fce270dc2359a63ec145023a16fa63dc13505dd31c623885d48ebb15bc2e246639c4642a41f190c08c87190c33e43cb8e3a1b020cbc0f7087105f61e58d69054636ea0bdc17b032e05f20a3c5c50eba198c0a1c1470332050a0cfc19f02ed31ae15d844f0d19000600083b698c33ddc75582a71e61317e88982f098b73dac72584091efd316602d846e989f05741a64c47816e3dfc7b584051f2130fe03481f8824716840918bca986f0f2c6c24c2b9c2e43cc6f44c279bfe38941f08df0984717342874675801e19d260ecf41183a35c2610d1250e9d1bfe2fa8a7487d30fa437f4c1d87c63d0a018c0311ae930661e48458981f0f941f39086981304144e44c03869e292a05bc0b71ece102c7b040b7880e10447bd40b3816e000c0594a5198060d9c1a78a50980729241ad8a58980330047b0840f1c81300620a84071c852fe65378a4b06aa29525efd0ad21ae10247504bdb80be0f725ebc01904612f4e0ee90ec8a270e9c289421d8ab2087213fc29f04fd2f3e0e29138930b140c4c245778a0215da23bc40708ed2f2e0e49204974b07348e04777871a1dda573c0f915cd1a36285868c8d4b00ec35249e589fa27925d1c389227910b60ea842c973f0b0c91246578076195a0b5c50302d52e5606891ea9727053c8e34b29839a4782555c50b16511b960e386e48ecb074455543a187421d923b0c3a10ec11c860ea87208d97094c3654b2980820eda3a8c4fd0ea12c3623f8402960b011408f4b038b6e47b257cc561057e165a16cc5a105b12bde15782b31b092bd603383da95df018c0e04aed95da0a941518ef295db3b2415d901695d72bac80f82bb1d992bae15282a31e192ba609d820319152b9e0dd8ab38aca0a3a554c1cb02811f4e0ee83ab0a46031a3e8c7d10fa613da473c1c7039a072c4734aa39546104420390669547416c205905694f335f46d9829d1bb129360e984ca8d1b010434649eb812a08ca4f3c1cf22a127961f091a08e5f0afc14646e183aa1c848b0872e8d031b84340405d80ba447a4f0c1890101273e15e88b581e2012408f4775812a08c20b4c43d080a05a20ecc1d909f6316a289c0eb0ab2144a2bbc5f50aed18de31b83b68ee3028c12a476b8db204e23b4c045230e047a3a8c3e70e911cf602e807c8e6b03c4147470d84c207f236bc4ff0072079235cc56101e20b0414743f18a160fc21e8c0570a3a0f42352c40907751a8e12b826e8d1b0eec8e583f08d17090c3b846778ac20a3a33ac0190179195e20983ba8cab03448f2463ba3b618022e1c3db07b216f600784d90de116ee07984348a7f017c1ed453d8976484a293c5ed02ba0d2a26bc36d06c2261a246c62f0bb6477223bc52f08eb140c2e1445380d246b2217c0f722f910b6124872087f308ec6d643cb87960a941538d4e8797355415d8d6e85030adc12281e483b700341de41a98bca12320b4c47716f5029627181f880ab14e4201400d8096011c026800f084614340068055088e02948b384c51c35029600780550882111c0528f93098a3e32052c00f00aa111c10780a4821f14bc2078546814b13648748f971d3e389433a800f04023f7c0fc825704c20884803405580aa3c34780843f0d15015626c80551ace353c6b48d31014a080c6a881f904ae09841108d5280ab083c75c843f1d621314759400d805a0044007800d00aa043c0b48e331c5238d42a981a90cfe1ce43b98e2c835344fc716416982d2083c75b416989b61364107816907ba3aaa0b4c3e516a6103c2008eac8273021c29783ca821f359c6a78d691a62154c05291310cfe1ce43b98d58814b0adc6ac405589b613e426c802d0022003c1fc8055014a360c69989cf1ae502962a980e9074e075415d80a51a96043c216842f08a611d41ef84031a7e350428b852f08ee135c6a387390caa15fc88a85f102c2)))) (q (q (ReplayFast.packedGroup 6 0x345427b5103808a440a24ac15d0929453e283914ea35f130c25f8b88a35b0054013811aa2030044880519984c230fa1fbc4c3097e0fda8c6c4491a2546062268c14a2ef00ec89086e9076d0fee26184bf011a14cc1fd510fa272443c89e516f8b56173a8b0c01b023544b68a08cbc8ddb092c89646dd82c2030a1fbc6dd0c6a1bb436683f700060eda890c4c3097e448289ec4bf2279453e22183b9229e456e25f84c10aa610a289dc09700551d3e25f84c10886154c89d874ea27b17d4256513ba29e10a289cc4c3097e14bc1fa43a3898613041d15121810e0fda88cd14f01d144560b784ae81d312fc26080e90855444e1fb910f8db21c92885c0f30055442602983cea1e717dc28085448227034408950ed871616b43154055814201527fcc06921e5087e009821e9feb005401180c09b4b43bc0fe4ca39fea3fe41f28da4992302ac6514613a1da324430950ff92e201bc48b50f38a460f72876cd811aea0f846bb48eb80ea01cc47550e98aca0a2a783cb932376486277bc06f12993bb67838eed080a3bda658c56f1961158e2b385630c553d8e21f8f629f03110c7c0457196fe2b3c2b88b7c8abb266c037892c8ab715742ad862a85370734318829b073143862f3834c8bfb176c24d85fca1bf07348d750d7839a0d441cb50cb81a2456a861c54f03d21d5a2d3c5a90b4e13da860c399034a1b0c32f9090a17b0c8c4f3509f839a427a856c1cd00de427e8b780e0888f04a42cf863107321b0c32f87190eb22aa490784470b7d42460e491f8816715242d280b29a2b008c2014c438276310c1018d14a0cf06340518082a09316ac236501f87b2405e28f862aa00b486c8025007887a112486f5005966e0d3c58e41138a9e47a4089825e9fe345bc06f4109a21e0422686c4e91a193f7e7ef8a3514a60d9c5324fdf9fbe2ae41b58aca9fbf0d8c1b88b369fbb3cac1208f589fb306e40c7475394621d4c51f4fc78a6a0ff262fc1351606444461f8c5e9f7f162c3074fa98caa47a4089c7030d350436089800502192c2e4fe8b0b06c22d22785c50b1e153b360c48ecc9c4f072471344938bca124a2c3c5e10b0d0b6618382d89f33153c8e144b98bca12e263dc5b718f530fe2918c3e98b3017c62c4f97862a29527c6c315062e26da7b8cf8d1ee22d027c6c3170636264a7bfc2491e453dc618a89ac9c7738ec71cce391ee138d652a8e35138915ae7ca856b1d3938e61258241048e38e27b8cf711c7e08f472c4f7184923dc279cc2031e711c9e39386d09efb2a1c546835313a93dee59d8369142538de71b823f1e1d3ce686f84451e193bf6221844f1e72080c77e4ebb9d76080c8cc90aa9de73ce47798eb89e73110c2278eae9d773aa475d82031dd5365e6cb8f39041e08047ec4f77850a465279bcf371a6d3dd67a68e6904763faa7b9ce171b2a080c6be4f718486092c7924f379d023cdc1218f3a9a6f34dc12182491ad93cc67988fdd1f2a08047114f319e62360c1018d9a9e63083c7984f619fae08047c44f5f80ea051269fcd3f07c235227a5c3e707c6430a727c2450472393a755c0151d553d16224843d1c25365e6cb8d7f04063872729ce490402394a69acd350406352279dce49041238da79ccf8f04123c6a79bcf371d013ace7c08eb3088e3e4a79bc201041e08ec729484b87e2142c020884a9e0b3c141964f359efa082478b4f319e3e08247ca4f1d87e2472c5554f1185963c1616e82c8840b08140ff8d811ad6081c6b841ff9e0a08340ff8d989e0b3c146e542059e220844102820b1e393c467898f1104123d2a789c20f04023efa785c50309fa3e5227fc4ff0a0a142c8544f058406362a780cf011ab6357c2218d689e033c0422784451c253c066f884471bcd3bce2228f869d9b01248814ec99ed23c541048d749d6f36ac1018d869d6b154c2bf4d8d9d6a37746b982031b193ad675a8f5904123c4a75ac201041e3f1a756cf631d52111c7b64eab804e078408d82c89ce30d4c7384e9f965a0c544cd4e878b16173a740ce810412083c7874e819e5608047d44d379a6e08f4699456b847640121fccd4b07f2360a07ec56b01f939f601e8d5a9ce3052c0b24b19829a052c58c4e4d8206070c721c3070e61390673782491eb138ee7388ff104763d6a71ac35306d2292a719c35d161110d607b84348fb30c043ec480b9df6110c774430186020c644054b2b87c63a1a510c58b0ba1174e2c585d282b746540ad918093eb256c0818a5e90cf0a4416447d990ce1f624bbc97706aa0db44fa497794420d4c595492b91f224aa3b3c9770e261d9c20b8413212138c688986729c5b01c40a14921895245da47cc8f711f20d844904a0386b20d6c5014e29898a358a47bc35506da23da14dc29b213d389e0e581c311f1386e768900b05463cfa07ec0fd0871321602b8c84994f01c46534e15802a008c05f4515801e145244dc11503150c0640583010f7d219e44d82ff10cd37fe1ac8b0684530a141144de1a0a2399c20a90349b770d544f84d8586aa27ba6b7d07120b20f9c6ec4afd8252049c57e45878b0e18224fbc34f06ca0d9c4fb4d67a17a0f8c8514d55910e1fac1b2883e8127024c04881c09aa7003c00880d69aa3018c1ee4d4d813a0702062c04922020312688c3071a2134c668088509a4b0c640cf47558eaa196a68cc12505e1) (q (ReplayFast.packedGroup 6 0x2a433581788def125c4478731112e0fbc5c9871f0dee106c4034179815205e2653c0ab100d31f613480c0900f09a440348df87662242398c4b70e61234e2d5847119b51f160e487c4919306dc0d8818e8f5f1ebc7948f908f5f08e412390028f471ebc00f83a9002e1dfc03c87a290c70664014801f0752005c05a877f0fd601e43d7811b0f4701c43d187d51bd611146b147d5888210f46ad47a387520ebc6af8e0d0896379a05ac01f002e01e400b8025016a030413680a3242600a400f83ab075e1e8c3cc88b31146222c06681cd0faa22e423886730f9221643ec8ca68fab1cc445d8029003e009400b83ab075e10941e48df500e21f223d1c731002e009405a80c104da484c1d483ab075a38141d98e850f46232476788d30c1e188c2b687d511be0f2483f840b210d1f5644b81cd07560ebc238867308de1f5447088630fb2049403886310b4231f2767c3a91bd601c43ea4e8587660ea41d684991bd642341f7879d00e21f32702c0290752005c1d583ad075e2294455849907de431c8468443088a10948698ef5115211c4339811f0fb20b0c81f473182ae479a05ad21303a2007c1d483ad21ee064c3b290b922f202d4619873091a7129424c88e490bf428c6f587cb87ca4212398c029003e009400b88bb1182228c43a849b0e620d541af87cb101f09b4407473187520eac82d906307c6376a05ac3a907560eb41d785f10ece188c45d88b3114611bc45c8425079241848598e85216a42bc6fa802f049615242d280b483331fcc0cc83a9075a1d9c45b41998e621e7c0cc889111a6217c3e748d3829207340aa887b0702234c0ab88d7097e028c42441998e62234c051815711ae12fc0aa887b07020524702884903920662702c85f0331234e06688c28e63234c05187cf10be1cc4448839d05e61e7c03791ce8e6322dc8f388d703a2063c39888db0f9e127c3cf801f075a230c8bc83ef114e01c470247319d9e210c3e781d1031e03fc79e860f03960eac1d787309e7b3b3c42186311f7e2362785c2c10c15217e1d583af024e04a442f48d383a20642398c56d0b16236418c873113c6217e42f867311a53b3e1498029002e047c0e8818e98b7054408a818e9803300462d4ea386da19c24fbc67113ee48d214fc29f056e1aca14fc29f1d720a84751429f853e0ae479e43e987d23e6267ec415081233f265cc09319713b1e161832e9cb71634287459389b6164a718c55f087113fe27f8f0b1ed613ec7b4498793320d6c4c34c9186e62c4a61bc5ab0b6e0caa5ebc231045a14dc1a4446b8b5611aa4f6c03f076d275e05c9100932b06644ca400b8666002c11149b983b60efa4dbc9b700e601d447449b7921601bc4ad498d8b6e30da35ac35b04e6451c35a91d49307324448549758ac610e24b0c09b07fd12162428fc68aa31544378800f00222ff41ee49538abe1c0623f84388d970a9415b82bb1d8d1ace35982a3056a4032359cedf053a3b3a320c1270c820b620bcc14b06c205e2355ce3122391a4626d84eb0b3111e617f84788ce3275c4fb8a0313d902d60438173081a02d22f5c4490cad1656139900a8a1315941484165815a0592140c26503f1066e284828081c7011488540a584c2029436540dd81ba066c071433d8706049c33842d78c5e05342518164833323cc13589690196074c4cf819912a601cc03f826d12c2029c2ca86470d26030c4d489b11a96430c32a8543130626e410c821b131a179c5d1834705c2454212cc4d909ca1662126c1f703ea138c5eb419984d606620d0d07d04863fca0ccc9a9033209b44b04199873a06644dc823712d2073c179824d12ea0c7485e8983136e07a42d081a1131a0b5c3568699219626c20d0c35f0bba086c35981a1034a0cf435a82da849b078c0cc89b906e2150c7ad419991e606644ba81cf22a209b4135896112d226a406580ab0d5617ac0f186910d36093412c835703d226344c1920305c22e8a355c0cb0c9e0374039899e8bd7086410d87011319065e2b18196833309ac13681cf22a20c744c190bd136e0e1c47989690bd626344b0821b03d2168417980cb04b21a5c34d86ab0c9e0b6c092819923ee23cc4b08e5b0146037a72dce39135202ac72d51f7845a353604c8d4c8bd7179c90182bf0c110b5e0aa82d705b609c40928349068a48242f582628d670d7c10d85dd04b21a5c34a86ab0d6647dc16d5223863a31ea910c321243f16b42ea4cb1890210ca572c30f06360b4a2b8c57119622b923e5c88b111200aa3e4c7cb0f9200aa907d20f061626b2907c30d063225ca902c143157f072c55f52018c5e18c45c24c8b99160702725ce4b0472396a8fcc1df04a947ce1258e3ca17742ec5378355149542ee1b58351164d420e85d9082a3df0e3431551ed8b5a0bb2619c4c50ecd28be0f48a2e8117022c6194037806e05b405a51eb86c22c22095c54f0255479604b912e810b169404250bba176110c85851e1839e063a8eec15703a212dc0c748b5a406055485c88b5031d476e06588488e3b16ac23447178e3a1c5a3aac32322a105063aa8140a277010c89d51cb81361002603ccc3197a112c60351c78642279a8e1c2f30739470618e839ca37705742f68348a3731db436483968d9f0db4367492189c213cc2c846cf89521b3c490450d8a1a0ef28d8d1811a25048e18381229a2b) (ReplayFast.packedGroup 6 0x2d44604495816a05dc1d683af10ea125445d4425816a22ca1e8c0b5116d06661d583af0332112422190b283330eac1d790b7087a42fa05ac0b50fb20ea41d683d10332422c262908c87a30eb41d78600833306641d988a50f2a03340bb8df5097e0f443d3801f002e0eac1d78425088a22a4339885700f21f1c02b81c9024e0c1c2628ae3029a218a0d4c3ad0eda434a05ac19902ee1e9c27884df004a005c1d683af0fb202d424a81a90e621644442856f017e1c4a05ac7d903321e9c27884df016a1644319856f0e26009400b83f3098a22f2389c3a907e613143d5463391ca0fbc46840b5816a1e7425d8632816b1f640128017033202d405f83ad07521c4a3ecc199092e129c43147aba14e102474d4601a18e131486245dd8c4a182a0ccc17710f6066446d85e7075a00941d4801707e6183425d80bf186505960a684a106d205920ccc19902ee21ec2f883af075a125446b849f004a005c0b084bd0bba02fc300419987e613140cc478597be3a44849840f1d051db626290cc8c230bcc1ce86f682ef05dc53c8862811f130c0474601875a31f474545dd81521e7a0bbc1770c02177430888c08c0305dc3b686008c2305dc3b681610c0218443ec87ab1ce11db63b684ab094e236a3b6c8c1095222da300c1770f4e1e1446088b70c5a0d842b786010ec61db435886c90dca19ac37b882b23be203a3c2c7850f391f6644786f68f5702a43d5479d87520eb4445478582c218ce0128017017d0e56551906b20be101483b4177835223340bb8395116e12744518799116e0584014801f004a005c03c87c90236015c08180711c510e560bb88b70fda12ec05a4177804a0cc401487d902c2057c46684a1029e12fc1c0801f02ee0e1c13581d301ae09b40e08125072a2e4c37e87230f0a1fec337835d24310e563ce8633105d05de012801702c202fc25083a9075e1bdc1a987f302ee0e543ce88a5118a02a41d984251cf10e5625083ef17261c8c337919d01fe0fcc26283948fe712840a788c31e0e1e7a3ecc8cd0fb2125c24c81988fdf03348eb47d98fb21fcc25d81988fb31e444668029002e046c53c839507de1fba1cac3a9075a0ebc84690c7088a3bd20bbc6f706a6071c3d38631029e0eac1d786730fb20e54363866d0d7a05dc5c981030f9923662cf85a1194e22e2466c3f311ae00941d48017075a131445d8767117b02d405f48ad9c9e38da3fbc073213d115e21284568f4f22f446688d907520eb445683b30f4e1cc447083ef1cee27da3d3c8d9115a0ecc3d380250752005c3fb80bf015232742628e7a94f313141f949f787520eb424c83ef0766423244fcdeb1bf20f8470e447d8c6211f20bdc36f02f51dfe0e181c90efd225e14282c481b7191c06d43d186fe0e141e8489198660a8a447c26d07520eb4676888b98660fca047c54f011d221e1b682d68507156414148718c5e427a3bcc0cd11651c461f791268d13176c31786008c67071406580a910910bae2d682ea850703ac19982830d1245b227ac155068910c626084bf086107560ea85050a5e48340f24455856e0ad478144279d4627da151c7110546422c2078e7a8547101c15143f3a316015a1e8c66b104d0a8e20a8e8880af0ea41d58c2b00ae13d4100cf731ec2083c1048f1880af080402b8e17041a35f202bc3ab1bee0ebc33988a91c16115402b8dc7063a0c7c37b87c7115a072c3188ada84030eac1d786731152015c1008297063a0c7c37b87c7115a072c22388a6852f08047a3820f208d080610582111f11015e1d480571bd23d941d4820f2139015e10080571eaa0a5c3358ee71e3208247c44297907e0e3c1b38d550a7a22c2100c057107e0804151829d041e41c2100c057052e083c1058201208e0b747eb42a3854600a400b811e852f13c40148017051a0a5c08f82a3875e406c7658445114d0a5e41f829d05463b6c41f829d054a41cc42b883f04e621c42788029051a13c401484df002e1664901812080af20fc278802900ae0a3453c40579afa0a5c6e3850b110e20fc53c83ab075e19cc45483ad1c06382c6fb877909e200a41cf82dd051e365419880571bea109c21283b90d9a18d431983f307a10a5e1d78e0b107e13c401483ab052e36cc146828f0ce60cc44548df5084a229a443c035008235f23f4c5030486151c89287488f8b2bc48508f03088a436238fc6250c111bde3e2871f113e1bdc44747918976218a38fc7910fd21cc444b888b0e3e224444783ef1d091c7e44587910fd21c7c44747919116058401283a9002e0eb43c880bf110e02a46198891076639ea742c88b07520eb444383b31cef131484541a9896a06a2729c6cb0d65201e403818a9c0b078c1b88d729beb0eb41d78871092a22aa66dcf3b041e394a653c67310b131f61f788c291bf06bc8a8466b84d619aa436cf311b2e17ec6c6480782aa0a423f5c323073906a61d683af03511e8e3f987a30fd519ae4478791075a0ebc445866b10da125444b83ef0f8a237c653880691bf009400b8c7c900f0eb42628e888cd719ac3e2c863110e222c3c880250752005c0b080a9017e3274448471f87520eb43988897110e0fbc24f88df211919ae3c8888f11161bdc44f87c50cd51bde3c8888b004a0ea400b83ad097612d43f480bf112e224444380a907de0ecc73b466b892e223c06686f70fd2))) (q (q (ReplayFast.packedGroup 6 0x2034039830c8b470c5485641198e2e1dba03cc079023209ba03cc0790afb077c70a8254827b01bc0a1407989c2005403c84970de220942778023080220a43c1801d03ba0d347988073081610446f24079827a20843c180171052046441184f309c213bc274801500f212ec25b88310de220dc4198d1506aa20941d9905707de20b203cc82503c200740ef80150f6a01e40388da91bb60ccc6da413d83c2077c27a411983ba046400e857c82330464410813d10360d5c300413d8bb60bcc191831d0f6a207409e87dd0b46040c418413d84da184441b85db063a2074191883505e60464410813d01fe12ec7fa81928c230464410835f0c0309b43fc45fd9b560ccc6db45db83c2176c40d82c513ce46b22edc11910420d644f387dc827b1fe43da8127003a077c00a878300ee01bc09e865b0d520b641998d6d048e36b22d1c7b5024e20d408c8821003a077c00a878300ee01bc09e865b0d520b6490583331ada080c6d5413d839201bc09e4599803a07742bec01500ee363208cc1e103be13d43ee8119068a06bc1a391510f6a07740db862505e220742be8837064620d46888830823307840ef84f50fba13cc270881b232a0d1441b81af03720dcc08c85a30b3207843598f5c8b470e1c00a910c82331f7440d837303c2009c00a87b5023204043658ea6833305740cc457d83c2077c8ca45778c62427a2b9c31d13cd0d2631288df069114761e486fb0e2a108430f8c188a27040c08289dc89e3116c22944e786920d1426fc5370ee912562e3862a88af025c8df43afa2f2446c02d805921490eb6225844520850eae2d48524875306cc7ec439f8c5e18ec1c9434d80f6011c0218766854b0d9c50d41eb8f1a01cc43741d78f5201cc45741a986c22b020ccc1e103be17b41a64177838e07143c7407d80fa0d9c1b28a1e80fb2b741b689de80af015c6e883e520b9015e1f183e11bb900a60378144804b1d14848401f87ca40ba00bc02902ee007c03e84e703f600941d4801707561e543c5807b00ae14742e68c2703d613140eb81990f3d00a60bb801f00fa139c0fd8025002e01ec02b802910ae14742e682a503521bdc191883b0bb636320d4c81f019606a4012838f213e18bc26288691f7e0c92152c3a90756007c27381fb035219ac134885d039a20043098f312246091c08dc13109bd00a600b801f00f605dc03e84e703f60e7c1028017003e01ec02b84e703f6009427880290b9a046c33586f7104e0c8c0f4828d107e36746b582a51b11046e00b801f00f606a4012802907520ebc0e688d30f8e22a44538afd028a168c780865b02361c54398845711550e7e00b801f00f6015c0bb807d09ce07ec01283a9075612542e68c2703d6075c6fd8d91040635da0f5c3a91bda363c1018d7483af05dc00f807d09ce07ec1f08d9903ae07ac71183af1c1e110c2a983ad1c0e141c01285b900520e7c203852f0cf21b343a591170d4a15f42bb8d651a920a4c4ec8e1c892b05dc00b801f00f614720bbc513092a1f1a03ec02502ee005c18f832107560ebc339801f00fa015c2e68573002e007c03e805700520ea42fe883f098a047c42188411932218a2fec6f7039606a41d483ab0bfa1b0c32f8513028a050c09488a90c260aec61345fd8dee072c0d48391243a0d942fe80750bb517f66aa87911161176e1d483ab0c260adc613457382ee009400b801f00fa015c2e6831f06421bdc0d483a907561f1c3dd861303c61ecc134877b0f6e073403983cd184e04c415b84df8d8a0e420bbc17723160eac1d7867309be147403a84948a3b06a41d483ab09da36fa26fc7c7115204a40e584df0a2701d4037879489bf06a41d483ab1b7e37040a286610262137c45291230f2913b66e084df87c2372a212c3e307ce40ea0bbc02502ee1bda20ec5a308ad06a627684e70352137c27883ab075e184417e87bf0ce61f4420e8017003e01f41c783a90f9e144c3e683c90849144e0d4841d092b01cc3bd44259bc60ecc8bd441d83521f1a1fcc0ab01bd05de335817687e706c48a843d19f3245741e6430d9a6e0fe2180c3cd23921d5a13ec3e71ff906a618a861082ef45440d88ee70b5a0bba0a0c4bf028102d62b9830d0535009605a8029003e009400b87c907560ebc1808673035202d43d38177097622dc24a88590f321dfc3f684bf0706049c18387790283040c0a04177816a228c00f801700f20f440d480b502ee00a426f83a910ea22dc3cc827d00e2046c1f987d50206358a1f9c029002e046c3d143d1835202d40bb84df10ea09f41e887ec84fb179c25d920303a20554305827d031d0c0605a88b3060202d445b90f109290c0605a830111450f4653c80b5116e125424e81610052007c0128017075e1f2408d81031df50c0605a8301079222e2180c3ab075e11cc85841a98c02125418083d10f4e15bc3168425098613c426f8591016a0eac1d7849b0bb617f40d483f30a261d8c20e88d90e650c0618083d109361252289cd1d098a348a1f9c3a907560ebc84184c5217d0c061e887a70ade0fcc319801f09ce0c0433586f703fa0e7427884df0b2206a429784c507a213c426f859102ee00a41d4801707560ebc85390bf21ba3f3c7ed8503023e0af40eb851d0526144c80e43018c660f443d3856f09e2137c2c8838f06020cb4679463387560ebc33984728c03) (ReplayFast.packedGroup 6 0x740ee801500ee01bc0f48d8b09ea0cb4136880282cf0724320833305ad036609481c900de45d205ec59903c2077c0469195017a1f8c06c85db0fbe0d3c13687e481b307840ef808d232a02f406c81670fc9036605e877d03c2077c04691950fc601e40ee91c10c221f8413f87ac817b15f406c81e103be02348ca8079004600543c0878d017a06b206cc0d90b3106b610d81d681b303640d6835306ba15f440241ad83c2077c046919501b221ac0b3c57d0699036604681e103be465406c826d0bb503661ce82f3038a01e406581e103be02348ca8385003a077400a91c10c7601dc10e884f11021f042d081e900de049c16d8ba10d5e193c0d6816701b1087600e801500ee18ec8e081c500f207840ee814b06ba087443287d704ff07a403782d70666362210ed1c1043a09b43ff421d803a005403b821d066609fc16bc07903ba077c0f4806f1b0d09fe27984e109de13a413f421d803a005403b84f309c213bc274821d04ff09b466b421d80f2032c1c281e10c8201bc5d341d783be0d7472c80a7015a1e5a0cac6c707210236046807905d208dc35140cf869e033a0bbc4c1097e2372067c2f50b2902360468195019e0ba403c825704de05dc0eb889507de22320ebc08d00f2095c174826f02ee0654067859903ae238c1f788ce83af01e431783550f1a032c1bf417785d201e445f888902ee1e5c3178ba5014647e20cac0cf05d201e412b84e103ba077c00a826f0c221bc412a81951e62385445f81d7080e12dc0ccc40b1bd5065601181dd03be0054308825503d602fa067c08d05d207740678195113a1f944358611033207ae25b886c8333222403c8895093e1bf444641958b32008c27784010c2206540f5835503ad06560ee8d791b26080c7034177917e0d5443940cf85d201e412b826f02c215f2046c08d03be206412a81e103be0d140aa8e14811b07840ef834502aa19ac174807905ae0e4c0f480cf0fca0bf410e81e103be0d140aa82e90fca0d9c3ef8199032a12f40f081dd03be3ed47d38f1b1f7a05dc298808d0bee09fc7ed82c31d7d087600b836700f206640f484f309c213bc2748d1503320cc427981e1004e07740ef8fd31e2e3e8c7d985050a62180c21c8fd0832b126c3fa40cf80f20ba40f081df068a055416b866b072607a41b980cf02ef066419881e109c207740ef8f1f1f6e3eac19e8fd30a6602348b6827f0d0e3b0433d819507e23f32067c19905d20db444a84a3100a0dcc33581e103be0d140aa83930bee095410e8177019d08760cc833109e6078401381dd03be3c3c7cd8fad0a0a485c7d08041043a10e47d240cf85d220140ef8255033207740678f21242e3c5419e8f17080e222219ec01709e6138427784e91a29033e00b853105d220140ef82550146066419884f303c2138427781dd09d214140678fb9242e3ec41f8867b0d0e45b468a8fb2819f06641748895097e07840ef834502920d1c2ec833100f2180c23d87230cde05d413f80cf067a1f0a301c5590e6e08721c9c85106da1f8216bc2e900f20b5c0f4839285af07840ef834502aa19ac0cc88510ffe218416b87e08727077433582e907260a4c17b83251f750b5e3b882d687270ba4198819903c2077c1a385d9068a05540ee8f9f029201e427086790fca1f7c3fa862f05fa0e4c36386bf0d821af434987472196126c1cf8603235215b431e8407059206547e0449b89361fc233cc1990cf212a425188d48cf307747e2819903c2077c1a28155097919ae0f081dd03be0d1c1a28625193515060e7854089eb07740ef8d6b0472361a1adc1dd03be08e474042e986b609b440c861103ae3fd4174435b8b3201e401181dd03be0054136835b017a13d41ba8371115a1f7c0f491c10fc113d6136835b0fb60dcc3fe863b0cf10d6e1368079070a078400e81dd03be005427a8ff506b61d948e0863b00ee1acc1af8781102a1ffc3d88817019612fc0a781e900de072433586408d671e3440187c100de0ba233cc9211d5519ae1998d868bfb07840ef85fc8c7742f40f08323235a0b122edc5db0c76200c1b787e28c770d5c1ac87da8bb71ff441e835d0fbd0d6e1ad87fd107a0d7c426435b8bb60d6c1b888028bb720641ab88828aef0bcc18a831705fa1ef417587d68927033484f437f8b461f021a6c34d0fb60d4c401434d86a20da43f142e983be0c32168c0cd0aed08ee4c6847280f301e401184ef03ba077c20085db04d609a413380c9037206f416882e90f020dfc24980ad0efa0d343d284ef0046100400e84e103be005468686f10f2601ec309852904763ffa1a6c01d03ba10341f787a1096e0d346cb44939fea007400a849285d313bc011840105a23fd400e801505d22014055849380f618ea174cff505d20dfc279801d09c213bc274801500f618ec055881710120fe6039857686ff3fd427780230802007427080151a1a1bc403d84f309c213bc0ee84e903be30cc798863b20923cdc20a840f102620241e4907e85d307840ee82f305fa0c5417487bc85a307840ee81df0f36204444681cd01560fe41bf85570c8e04c446786b10d8a124c87088c710ee12fc0a785df21ae0d44424833b0c620e4416888cb05e60bac42d463b83ba18ce66d8d351a65184600e801500ed180606685568bb701e42ed82691fe9176e4508797003a077c00a807b04d2)) (q (ReplayFast.packedGroup 6 0x45f23bfd0ef03e91de63bc8d3f07ce2caa3bec5ad063e28823bdd18503f51de673a8e7f07ca34f23bac44b0bb517a62ed844f1f9d16ce2f482cc8b5f16bc2d982cc8edf0f9c1f29081211210fc842476d9cd2398c2058e648ec7158c217475d8eba112c22690388ebb40cc227904e8e6f112476a4733a02e0f72398c7311dd635941f18ef08e631cc41f383e11ab91cc66ad83e51dc11c8e29a862a8e2f17243154715804204da389c10502851c467a08f4908963a9237ec5cb0c551be60458bab07ce3312331c663181e37bc1f08dfc84fb328c37c827d1b4d1be61f083e31b551ab605680ab11f5015e02b86ad20a9139e04a84e704590a8e2a682a28def16b42e846cb8b16182235ec6250ba11ace0c3818303811abe782832e8d5b41941f38dd28d5740b415d8ed08d4711841ed469f9eb20f9c6b942b385663d7234cc093018119e604b80c08cdf03c4015466b818e181a31ec2bb20e518ee2b2828c891312241394611868608d2305c5e502bd02c604380b08c07149c07e42a79ca60a9c7534349850a0d22231c463090218aa285c50b191905de0bb82668bff141c8d045fd8042047a2f5d10d0bc305fc0e045db8bb6178477f84491dc9178621e843f1ddd176e4058f088b4f16b4575459f839e3b0a248c40107fe14d4248459982fe44322cac42707b9154e238916e822707a408940b1a26200e405841d98aa607622c6c92711ee24e22c2c4e50b2d15fe2fb89848afb0c3c184899089af135c507457789fa00fc1dd4539801e4582299d20f1682264c1898aba80f7010c63a807a89ef003c63a44f58872157c2f0860a89e70efc1de800f2269036e0e480da89df08341058c86840f2ba410344e9827633141018c3089af36144fc43f389ae25241aa894a86930c741a483f305d9128e2c685850599126e61f8b0288f703c4160811e8017155428085f70a6215fc3a586870d3e002a223c527052105e60e284ab02f106d60dd81b520cd109e0338aee87f302a4895415d82ba17b4682423186720632050c0a10a7208c21c9c4030a6a1832153cf5d054e3cba1bfc62f0a860dac649435d9d3209a462e435b8bca18221a6c6ab1ff231ea06dc0cd025201c428e80da8233179478591dc81c7046420e4017802e038a19ec01722750ce600b86f8866b005c2d342f5802e4712175c01715a50ba600b8bd285af005c8af40c7802e031a096c017025904be00b812e8057005c01542cd802e13da013c4b7149900560138015023d09fe7408eb71ad9081e09d8c4b040e30b2139c1bb0c55087624f871083ff0e3c21341df881245da0eec0cd21bd036606c81fe83af159c658419b8072066a0d6c5070bd505de00b825700f23be20b3c62d0bfd053e316875c81b3082c78940bd869e280a046c307179501de0a8889a804716640a780d9011a02f4011817700ee21440b388930a7a11c4196416780f207a40b392110d5a1a64861888c80ef07840ee898d0046036444984c102ce01e40a780cb035a0e1400e80150f8601dc0e4806f025245d40f081df06720cd46cf417781b2008c0b38079035a02f4046817703d234c425d862282ef07840ee81df1f3a0ccc7d741678f860bcc0f081dd06060c6c42882eb1131008e0f081dd0aee06b41a7814f00f2036412b81df0046059c0f4826f04aa028c59481cd0c8e04c434986c50eae18541cc416780f2032c05e808d107212ec7df885507f22192011c1ad029e036405e808d09e6078401384e1004613bc0ee81df002a263425d84010de212e421d816706720cd47f38fe51fc205a47f1416783c207744c6817700f2095c13781cd03be09540518079019602f4046838503c2077425d86231a3221220a7c017035a023405e807909e6138427784e9229a34543cb87a1029e059c3cd833307de3ea20b3c1e10f360fbc80c82031e65053e3cb81e109c2077400a814f06663edc7d984070de23ec20a7c79709c207740ef80151f463eac20386f11f4103660d680bd00f200740ee81df002a09b406c878104360d5c3c3857300ee1e240f48f0f06b613d206cc0bd011a45344f3826d035a01e40ee81df03ae03640f4814f1fea22b20a7c817102a12fc0a7807901960e1400e801500ee059c3d840d980f2032c179838503c2077410e88150ffe12fc0a7898d102603643d8421d86ae01e410d801d03ba077c00a8077043a15cc3de806f1b0e35b410185fc843b01e406582f3070a07840ee832b108e1ee44c684bf029e07240378845025245d20ebc0bd04da06b400e80150c76471c03b81d70ffe0d5c41c41d780f207840ee81e903ae1ff43d8827300de36220ebc07904360d5c16b87b8835b02f40f081df011a465403c801d03ba00543c681ad1102075c136863b238e200c3e08077107a213c0f1806f03d235aa0ebc1e103be02348ca878d00f2095c435826f00f2023405e81e103be46540eb914d10e6191c43f86fb172a21da0d6c1e103be02348ca81ad0f81075e0ef807904aa028c59441ad83c2077c0469195003a00540d6863110d609b47fa80770d6506b610e81e103be02348ca878d035a075c427421d817a07840ef808d232a0bcc18c89e710d5075e0f081df011a46540ee898d10fa167c09481c9017a075c41e857310d6111c43c41d7839207840ef808d232a33a443c41ad8b720c1c16681e103be02348ca878d00f2) (ReplayFast.packedGroup 6 0x14bc7f6487584ce09ba439c0c70c1102d651b8a6d121a29ac52a80b514d121be6108548859b2b5c166486b81e22aca434c6ad1d1d217e2d58c708ef3198c3bc8417082a217a2a5c3d907b613b6271854a803f007c21284ec8d5b1ab44c148658cc609f411e86128f4b16a43d247ab8f6a1eaa431c723229121865d58bc70bee2f0a42ec531109120ce20a8dea8ebb06248df412f906604ba39bc75d1da61cdc76c47a1a4721e844f547ff8ffe34e200fd035003e36fa23ac53108e9216689283b6909f213c42c8413082a413242cce6908223992428c60906b63f1a2d9ce6d1cd6417c20b905a8a4b14942d9478d8f1a2fe2401c85910a21044401485b8c4a149242cd037209a101482047b7804616cc31292068f3b00d40208d708f371e6c3ce87b690af40d46df820f1e8121561348c3e90a71f9c87542f5817602e417a4851a066102c818484fa06e40cc20b8e60909b284c59d8353163d21262828c6903c9211e6e782bb1aad21167c6899506362d2a3c7c11505d11516281854507710fce1f9878f13320d4c4c7480592ee2012421c5f714e921061228d4a8a3f3fe428f483d900e34e2405cf271c8a090c7c2422b8456099a403ce67041e38f23ebc4890381147e63d83d915ea147c17747a58b560f7a3cac7d70f2a083441e42cda36e0b321a4c261049a09bc1a4822f100e08b2126c26104991e7612082471e451e6e3d28f4c8b031604405879d1e99174e2e9858b0e3d1606405879b23e515ee2c084d10af520fe1358c3e907b082c70b43038fa618aa17bc2f7060625bc17e896a86070c541818aa49077255c037890490730f1c2868c2a906f35c46de82471b991aae3558f3e861f03d4147430986120c3a405ce5f1e7e092481545bd8b7a0812402c80b16220d845a7407d80fa201455e483390662cdc1b989f8906b1734621481b9c8241e23a6cb2716860d4c50d45f38be6206c3a68b4c90670d9c1b28a0e905f20bc4194831a4364014565482f9d7a20bc41845f38be6206a419cef31d5920c675d8ebc8f5b38e43d6482f9dfa3ce2153c107020a253a152c2a5157627741b68ad4853f0a7c15342a5854a2d0c1b989fa854b0d94152480b92ee2802150c1b705411dd615a83f081eb03d464445e981de047a2edc5e90bb611343ba47bb8b5a173a0f8c1f107550a2e405828a8e031c8c1fe44eb961a13ac38044898912065a187ca33062a255a145c973062a2aea07cc0f901ea1eec1454309861e0c244ac42f7861e0c2417b897c905b267c56381011411202e1878309132515f62be880b157120ae302881e905343b43bd48278a6e1c5a412d0ed0649208e5fe8bda90433e5c4ae40b38bf605cc059433f8a6e0cfc119481f8c4a173a40ec36d160d206e4f98a1f06aa27fa40cc5ef0f91126e07e849a902f004c8c348158c5e124a409c9bd147e0d845184811856e3c72150c1b10315002e150800a86ff127c1bf47e98c5a2042389c4150fd10c4e1898712823312ec08c472f8ac21cba3e0c5690f8110e623f84db0806008426e84388f93079c3e4414183860502367c62f0d9d023e1c2808e90230c1c42947e98a621fa2320c3830c81203e2db8c5e901b0ad415b8ed89003450c400414b829647d2405c31512e120261768d0102591dd622087752135201e271801903f120165a6837313fd0bd668082f48a8b44942a24803880e40fa400c99305fa26023ffcdbf082a37323fec40f207d1fee723840f1ef106a60d48aac867f0cfc16440bd817a32423fcc353163902c620780b08feb1fd46a084071a951fd620a84091c111fce04e82348bd33f3c2f4919b0bb504be4ed8ab906da2b2a035c12f08b601aa185ccaf12c60c2c52b45af8b5e18aa3f8ca55180628da3a9ca510ea51fb653b8355149d1f963098731056a015a3f1c09f07fd1f8687781f88fbf0d84524429586a60a523eecc3f0401045e08a811700551f6e09481450a3a196a3dfc7bf0fb31f647ac820b1bb91f6610682111ae51f5e7a39047041e371a3e8c7d114ae0c544b147d1862e0c6c4ac47cf8c5a29ba321c64303c91f360f381f70f9304ec8c243a595ea0e922dac98d187e19ca1d2cc3f0b6a0f620eac3a503a9126e24d898c8f4f1e9c4c8831713451f1e7ab8ddb041e41d23e1c35106d227c23e0c34101f20a423dfcdbd1e7e083c81447158e2a07023dec807059118de6e4904b041e3d22295c4fd0c6e14aa188cae50f7a0c2418889968f7b0b4c18d831712dd1eee1c481c08f733f741238fdd047a3fba3d5cd830f5636b23dbcfe91e7e08f481547b58f6a35b41208d728f6b08f41238da28f670a4c17d47b19e6a35e23d6ce3b1c9608fc1228f2c89cb136427285908f5708e46ef47a985ce04da3d3c31b062a2cd23d2cfeb047240aa3d1c537045d1e8629b862a8f3f34e46b882491b991e761228e688f37091c1248e5e8f270c343cd87928ad738e42b5479b8422082c2b58e4904863caa351c4270d4607023ccc98d1ff22c0a3cbcd7d049235123cacf89042235f22dec1f70b7a07d23c9cf750f26090c7bf47939c7a08f472b47919b1a3cc4123824b19b634ca3c7c3f312a91e3611b90bb16120d7c5a1478b8ab6159416447898b5604da3c3c127161e482a2d9c3890c5611b68a285b2837f18a40df846c8f0740dc6e683e3207917b62f68c4e8e2b006438a47818ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x8b4271838d05ad0d1635e860685f3279c182853d232212e425d860f0c1a2b7c91385e70bc621ac239911d0bfa0be4119816910061e6c3f843058a7a12ec182860f0b1611ca182c53d0972132425d8c5b068a153c2b989e7060915ce28f8672860b153c29e847109764644182880304de01fc10282610b361e6c00f8a5a8a9f12ec161860e868b12ec91383448997173457c448ba2ae1f8c0c643a78c6220721b0c7bb064901de2b9807681f30d8407c41d9874e07620b4d023204a409c0b4902088d305348b241bfa1da1e22064c469037e18ac2408196804b251c47a84cb2386270c24589bb0196072406489cb025201c401244cb891626ec06489cb0252270447a8315138601c4848866102620f32245c8f504d6270406489cb02520c544e190910cc204c40ee89c687a304a47af40c98192273423885ab11ea07244e18071138e03341e8848b149a132c4e081b120920f1c89186470df6108430a85a287a323d431591ef070e06fc4dd89c1078e0f42245c0c3138a16ac2428cab0a1a01fc24540c99386032447a8319138209ac4dd854f138d032647a807103920c644e080c9137e0234330826b026243ec4dd40c9863227040e981c900e20e2c45981e718f626349118565137a0d8406480e10c96197c18989c891670c644e088b3019609ac4dd48b3863227040e4807101c2191c135869311650c660e480710c620c64860909e8a3b0334891851d0c8d22ce3ab89ba916307d410048af945e288a0f7ccfd03de2f92453c07f0f2903de07b8952912712dc90942e18c560b8487447f588c21fd23b7c05901ad0b6604691f105b1076e0ed8e0c85cb0b940fb45eb91561dbc2f54175838a02a40ba47bd880e1ef21d2cc3f074904ae5538acd15a204ac53e44e789ce055491847f580ce04da150c2a123ee0a8490446e19b5636047038d650dc238923efcd831c1231fc6d6463b8bb613143e2442f88be10ba308c7df14b1128e4f3826e80f3095c03c83ab01a6128a1efd01707bd02f605e853791260d94453448b8fea18ea139c09f091609ca04ec09d04e614dc308434384e60d0c3d048ad849635ca31bc09f08010d5e1ab86368917122c201458589b21612450c28d08dd224e6ff89f8911f08e41238ffa890f121c3f14889911239fc74e84111d2d222644490a908264392444c417082a428a43fc24b1c911e463d6824d0f2110ee52d8a61093e299221ac435194210ea43dc38b0e020ffc1fe82e501a50e160e4838490e73cc413f82411b19216e6cb8633082e3cc2417c60910b621ca406c03d10911ec620387b08fe736e42088db4833337bc0cc8de48f8710442038ef48c7737bc6f2840f1a790a26144863a8ebb030c024887e8e2b20bc51d40918122035a2f6c5ed05c20f02385c8e712951b3e8bf8e1b053a3b1204cc2350fe6026438a466f93ae1d722f5c89311110d5e43d8e1d041a35fa0d7c1bb035d0cf628a833c81630924058400b8482002a115c35714a1034e069822a83c30784337406b801e01aa2ccc0490bd506be0d785988727025c1c946ab83961b3a09ec31b02790d8e008870a86af0d8c1ab8371162518a63e18e3485d318a444788a111250ae6024821f023d0ace0f3813b05d10ab615c82af055a0acc75342ad855a0aac75c42b98d5620347a782b91d490ac625d8192855f0abc15482b11dbd22ae3e08e208c7b373c6df84431b89115631e845518123ac2305c60b0401219e49588f9124a0d4c48047d780260134433463d9db618f47aa445d88be11743eb428987120a2240ec493140d0cf601187e706791fe61f08db08f7b37cc70383e11bc90e964c683a48f1f049c55344a786a62a1224cc499140a2d4c24e8b56893312645b384a11411126624c84a7141512a6040829f09522b1a338c035007e353a015c0b9017600aa26bc1e702761e3a05ecaaf15720d4c4ed407d80fa02f40ac85da836706e40d9818a825b17f408f812d01e20bc21b0c2df05c20d0413981c083ff135c3fc881d06620d8426b41a9930e0d3c1b3898e817b06a433881ff017906a60ff81a90ce101de03b87bc91532aec4fd83591611229e1a789ee914b03d428448a390f20adc309489588e20cba2fec0110bf9180e16486030f891fa64cd8b5916b624b43f48afa847708ec196434183820d04187488d82da3a5a40cc81903f118a644686291129228610787c0913b06bc265489b88e20f6a44cc5632305224e8038892850740447fb909705064232254cacb0952276a44acf631ed9224e84c843f21551fe63fc8b36911f3884446820f111122367c98f811ecd222e0fd8d969113439c851844321b516361f9807500de16323e0cf451bce10fc6f84567933e01bc498434792da25e41aa896e868b3f2c27a41598a4e03f41a383450ace0562247c157091d144628887c0891330fc0fb877f0a4206dc0dc848908dd1f060fb877f0f821f22314c449087a3e1a1c2c38523b516be05480dc851b189431485ae81f303e414646038c0648fa442cf571d4e05bc71f47e983921fa2441cd3304223922440c53522a521fe0c28698830f061c0c18cb890b321642a3460b83ee1f242f381e7027607dc0fa877f0f92006400d860a90fb45a46f784171a7921ee10582111f1d21e66138f4b21120f94855460194be2cc45a9893116d218045ae47c38f8638cc4fd48778a62) (q (ReplayFast.packedGroup 6 0x8d62af842e84630624307422d8462028c91482372322022c13a820704ee0a4c1f8867d0e7e31b46958cc5045a43cc69342339a5617dc6934231973e081a116cc671a4d08ae40b911f19be016c02c912883fb2dfc5bd8b1f15fe1ad45bc41bf845606fc5608a3f06a22ada0dfc5f10ea60d7c1b58aac836b09648cf41af840606ba07cc56501f106be0d78249048e39420d7cfc9048a39520a0c625001e004c0df40e38c4a1f2417240d183b6038c1a980d11325038e4c580d183b607f4068832d01c60d4c0d7874d02822c5403a858b06b62c8c30485d9109a06d42a98b2081a3076c0688353028207f418f8b2505e62c541198075240a040c42641fd83fa2c9411981db045a15b44268e4d046225ea119c63101a108c60fe8f7103b606bc3a68141109a040c592858f0ada070c011838b01a20d4c31889e3164216dc88e813518f618ac3ad82870bca1f4c71888a0845b07f459281db02823dc406883530c622c5403a923d240907f60ed80e306a62c5442681db01c60d4c0d7874d0282162c1ad8b230c12174c2ec8471164201d40da41db91fa05040d7874d03b628642c58fbf03e71c7c65541db8c5227ec318826913a2032c2d1894e828322a40a089f1069e27720a0c35306ca2ac2068cb09035e1d34068897b109a46cc59f85df0282183c59f892913f613145968071036a2cf488881bb81fa1e620a0c9fb109a06bc3a691b3167e127458485df020603444bd892903860d6455d856d165a01c40da8451167a108c33985731ff20afc4c640d1835e1d3431480e3164a27ec5848381109a0c1c093892923662cfc0a080cb04d22a2a047c4c3024e168404780d1066e1902071c9fb16120d6455d81af0e9a3efc24b858b109a0d6c59f877d0aa6038a0dac12903861274234810322e5038e59e80e312f506be0d78dbb13f506be1b691ea830f45c4414416989ee061c061415386623172095c44f0bfd046623f805481df441c02c800f035e061489940ed85ea43dc177409980fe0812016c5f1097614f4264809905e200b423882330a1a17342c585c70b06279c0768237229a064c05d80b904d2094c2458433031e2b9c40482f702d2200c11a812b03761b3a076c099097614f42648233005a11c41188baf21fa122c17885830b160a3c2e689e70b8e14340da875b0326232405184f713d60bb41ed911f01da0bdc40140c7818e0c342b5820f1015031e4db828d0fbe350c20b81da805b12ec016860e816b054c1ca402d818e14f428680b505e2026426484bb0be20584239807f0232128c195832d05260e1c1c791e123ba064c464839323ee12240a480a30d3213fc01681f310e603ba0f9cc47072a054c12d837a823314f423982f103e60d3488e8573023203f20f9c53d08e612ec2648099018e08c405a81f3057e477427a85b483e7026425d81f3032504ae0958ac283e7031c27b911f0a7a11cc25d84c9013208c405a80230b0a0a0c1ee9153097238c4339832b03fa0812076c29b0f5621942ae40c7897614f42648099016a45340c781b915be031c2ad822c818f14f4239853d0992008c17880990976232456f860d0c46063c0dc819301760ce406380b508de16d462c8ff901da0cac10240c78ab60c3c452858f057e031c0f982ee845b117421a40b584d20e3401180990a7a132425d8233046202d42c791dd032623240c7860d0c4613d40dc83430bc608b4133429b94b6299c4868a6b01b6257205ac2b100f608cc29e850d0ada09ac04c84c9097647740c78623072606e41a182671ff20a6c29982cf0f36225405a42cf859e1f9452d429b84720e546238153056a0b3a05ac29b10ca02d2158c099056108c601180130036087c118428f8326087c14742f18976146a167c30b14720b4c4828a3310760b4214dcb2d125a2d5414d8b58851b296c5768a368507138c26d8a810cd5096e16781e484733bb43e18ee908163b8a11acb3b163e0d3c56741bb8e220eb401e82b5050640c412d903682a7311c44787af0472091c202900082a3130425f8b8081df24345338a4312ba28a42618127070903b62c7847307ae031a04cc0990a7a132425d914d15be183431188630bc643d40c840cf8e4e0eea04cc53d019e054405c817f009206ec04c80ed099212ec56f860f0c1a188c2c2855b0bce1cd44048153040a0acc6d2826501dd054e0dd876882a306ec04c80cf01da14f426484bb23fe06440a981510c1e2a045828255046a0984102422d88e60a34181846e8377033c25d853d099206ec0c8815323fe18342f1825504d208d20ddc0cf0a7a132425d8c5b01da008c0bf80b909ae2b7c1758204813312ec7df84bb019e18342f182330b1214f41168adf00460b5c26488b50bfa11c407681bb0d720264024817f101209a43bf4099a1ee09548f68261013106ee13d889b075503b629e84bb0a9e03b42e6860e81db14f426484bb037606440248adf0c1e188c2c2811f220a03b4077832b05e209943f041bb897606dc0dd815302fe0554307862310d62a0412a832b046a098417840cf819e06dc182853d099212ec15c8190819f14f40678305046617342c284b9244e09ec23984bb0c460f7423742338976183a116c5c70bb9033e4f383050a7a464426484bb05f200542fe88b5068a1ae42e38589045a0ae461990f70f5a47b451b8a551496033c521422d8466) (ReplayFast.packedGroup 6 0xc3c62045e1841e31122efc4490bbb131469045d389862dba2d2cc8107f6333a2d0ccd9176216661078c348b2b33641f28bb08b0b01fc5de4583898a2fb22bfc4c519e915ee25f840d222915ce2628cd48ad7102489086e90d4915a622d854a8acb44dc1d14563898a2faa2adc4c519a51556341872a88cb11945ce82111899119e1078ba888cb08341058bc0886711242278c1687af0f841d14197832e315a029c4c30982014c1f183ce85db101c89c41979a5a083c03f8bc882eb18940ba82ec81930f5c263843308b209a40cb81bd08ca119c0644459843e030c449845c832f024c22c845d18c2065a22cc4b7090614542344433886645f425b87e6827f01c415391cd027d106e2618b3887df269418a8b3687b33d0420a8f4c875b38047098e111abe350c01b8dd683cb219437f866282f705ec1ec83ad02aa17ba084c03d0212079218bc1cd1fe10bee5a88b2d16b624b452d80cd0c5e0dac8de421583163b6c83691d1088a41620bdc42707b504f601682fa804f25a4013813d2386009a09ec3151519009e548813d042a2a340138aa1005a27540e9875514fe2a6448a80cd23f625a2013c215151a2a6448a80cd12d22a4415386490cd21bd409e8969122a07240668a9100e21f6c54d8471149a125c54a826d1456106c1f78a9d004e27540bd87eb14fd085648a8969039208541c886c70c9e0c5a10ac2150d8e193c48a896903920c5e548807122462a6210ac38f122a25a40e4813d073218bc550802d0aaa27542f383650d9629fa09eca9f152225a448a80711532033418b82a70c96197c38c86850eb2023422c8a83153614a418d813d042e08542e082bb03ce488c53f4317953e2a3431889151532033454883170fed15565468a871efa0d540168aa083fb07f456744a3870e179425d414b86b2052a167c4c909450a860168080851f459c14782cf1ac505f630c820f02f9014602882a0846b014411a454f80a217a2115c05104550a0e028828282d301440b4453d80a235320c3c051030d06ce02881b285c3014417043df80a20f7a07cc05101f103de02880f68a67014444c452780a2218a28cc0510d651426028859489ff01443c040f580a203d2275c051104d13a602887228977014438044b980a220a20cbc051032d129e028878a89470144351449d80a21cca24ac0510ef5122e02887168913014437e447980a21dfa231c05108c511be02890ee884f0144213446d80a21252234c05119711176028897488a30144645443980a247da21ac0510a1110be0288ab28127014404943d780a2158a1d7c0510ab50eb6028901e872701442b242eb80a20baa1c6c05122650e2e028875a85af014416b438980a244321c3c0510c55070602881c086f30a7c38a437380a21d8a199c05102fe045c0c2842685ab014433b8ca101f10a9e0e491d2853b072c23c42958a4e46cc3b28025052a184213dc05104f6035c2f442758c4a11b211fc06f132508ce3cb8e18820302041b7810102d508b60b0822d13520a9c4b9422d8202040c567422388221a32103c0cd0196274c2538b0a80070ccc14e85050bf614c41bc86b70d761a1c33f8223000607920e1c2b5007a0b520b5c1c302d63a9a0f7c76b0cf507564ae807514b5070e03f8d5882d7083c76e408b86e6402411f8ea080a3081c045805082772afc554405182760efc028413ba44a01441c4838b077a13743eb408b8a1a0142041c1c31c4e1c2a028d22900fe04ec0f3820500a220d45d94051846e022c09d816b00a209d40418041045a2f745f78bd917e62fdc12a82b70a32155410c81d518c905ae11b808b07120e34051877118ba07bc03f816b1a4e31446978bc319920f9c408416b8116028c0f7803b070e05ac274813b056e34ac1048bc682d7022c05181ef07e23c7433e86f90e7e05ac67c83e7176905ae09d816b046608244304387989630ec6188c5517360f9c297857e870b157c916438190aa026214dc29b03e90dee2ae807300ea23c201bc40f006d0dce120824b1cb90d7e3f98dae806f092c297808722c6169401b435186a205c40b78e6e86a3223483a434f8bee152434e857a869b075c3e24347839e062a1a2cef711f50a86171877e836706cc150434386820d0c4208ab48687091c1248d3a868334cc4568d82867328dc1b98a6e866f3a741228f9482cf0dc40b3433180e62512194c7390ee50c3e21c86f10022004c27543058a0a1c3c38386830e960c140f2430d85f20efc1de801106510be617c840f06160c0c2628e9286170be420391d10606131484e43078fce337a182c5431d690c0e17c840f080e102c85191d11d2d0be617c8e8d082e433c26290c885f343248e8908f08221314867401d8032007217ac22d0b3103be11680ee85e308b43ae41758c4e05d2059c41701650bbe11683ae85030184140412d830a08b42f04015802a04b2166c50310b101ae01182cc803b007403542e5860e1e1a0bac569068102ce12580b2829b00e44244133819a05341f781750cce1bec38d841f0c361cb2026c04d0265070e0e181c5038e23b2167c43f1abd0ac675982b11d7211047c342b1887e1134757429b864209ba145c28b1ee21df4400428f9d7201fc6b4820f1e190a3601680c2835306a41a34283a23e15e402c805b0d6509de0f3813b0a2a018403286b284b70b0c040802d0c99))) (q (ReplayFast.packedGroup 6 0x4342bb86cd0e0e03a45f4845b16f1043601c83c317c210145f388230136027c16740ef89862d7202dc3e10aca279201cc03900b603bc5648bd117e2083c5cb40efa3a2016a067c4c30982442202dc039032e04e402d80cf01de2f8466e8cd5089a10fc6698c0b19a230d4086867b2259043631a86d9021a333c2059138821b03cc024867908ae15a41598ccd0c36318a077c0cf00b604e40cb8449088646346908d07189203bc33d86350db2014c17682eb19cd03be8a08cc2819f016c09c819701de00d4211810d025a04ac067815119fe101408a41518092065c25f867908ae08dc0b08ccb0bf20adc258855507e104ae09c80ef00b600d4211810d025a01240cb8d21023233dc33c82371986450415b867b10961b6438383e302a104560cb850707761b4c39484bf019e12b42fc8cca821b04e4077805b006a065c08a810d02561b64383815183de456c2118197098612fc17780cf1a36343c2b4845b19fe10141fd83f502a2323c296919704a627aa177cd211a26341c08c82eb8ad233da086c13901de016c01a8423032e141c329867b0d9a0ee4086812c83df065c67380cf19dd04b60cb8c49019e314a086c2bb0e4201d411b86dd021904560cb8c17019e307a077c19719ba04e466a85f5098612fc5c4835b1715016e01181390072065c25f80ef17c2337466a8bb10bea016c0968ccf23ca0cf411b8161022a12c4605872b0d0607ba096c40b221d045625f816102fe0614258838d0e4a1b64383830522b6005c668405b81de2ec409c8cd500722f840cb844d087e302c02d8cd081df04e40cb845d01de11242218433177a341c02dd1792206016602d8059025903be22e80230272065c0778d21177a0bbc60b8c490082046467b809708ae05fc0c2860f19860bac2fb82b7022a2b72177c1391a42065c01f811919ee025c8f28823046e339c02e8c6f0c361b8c3418721189103be0cb80ef007e033c03f8bc481df1174077819718a62fec5ce842d22f22efc392805f184a18d430d8c3881df065c02080cf183e2f148bc805d05de03bc02f8c77046e0a4c67783f10d02186a22ec197027200e45f68449084601045e840cf8a0e033a216c411227904ae1f18053226e04aa211c1970a0e00e45fa8bed019f1044067913c86fb2ef42088bc4827304e42ad4305812e02542d2428384a6030a0f7c721186906b60c483068273131409c819703de2eec01a8283035a0c148a781ed1a050a0e5dd803505060c161f38d168507065c8a78ecd1a0507be1418138835b065c68d8c1519ea00fc2278118833707b467a41398072158a08cc2ed0dd2320a07ec4c51a0500e61be8039035a10542e9404d898a312201cc0fd007201341be81ad032e04648c8813917f6305c30c872b0d06066c0b54139832e06b41be804d007203f408c91910272108c0f785e90576177a0f7c37d035a065c2fa84170c321cac39486830e8210b43458c2900aa0d6c5bf4139987a33dc60886190aaa10b208cc4230986125c8c8830f0bd230441de8ac9077e10b467d84dd176e004c33d917d0c6a058c303845b03dd03f601c804d06fa06b40cb80fd19e2456c3878683232230442168c3c81fb00e4026837d035a065c2a880fd09822b244dc8d0b0b762ee207ec6e30dbe1a0c31c872922b618642f4842d0bb900e60268ccf06fa06b40cb8c350ba6105c66a803919a211fc08c80fd192d04660cb8c35035a0df40268ccf0ba600e4668841719aa0464640800b197900e601c915b060a0adc65e404d86fa065c0d6840f098604e43778729227a013466a84bf16f612d45bf85f71979013620784c302721bbc394913d0c72456c22e84c50099117626181390de61a0c8c88c45085a3052026cd071892130c09c86f30d0619142078039049210b48988b91182e0a4c0b0804c86fb065c2b5858506fa46348d8919119a90df62c281ad032e189c1be81ef8986334c8c8830f188a305467a81ef08590df62278c1501e618a428084c30c560df467a847f08b918ae2fb8cc08c53092c66046278c4e334c01d8d03082a1d3a313c9b91a05161626285848c37130c2608c848b0b186c2b58197035a140466a803b082a1d3c6838585082a189c01d81df076e33dc36685690c6a014c673462787ce347a30dc56b035a065c30d8575098a177e2618c49226219ec31a86d90272177c67b461b8ad6065c0d68501098646442628c49182e0924216837d0cf633dc31a85df8aa22b246738d1f02c62ef22ddc3d319c515ae0cb8449087e11342dd856b19a217768c88c128b7711248c0919119a515ae0d68417032e17d428084c30bba16ec8c88c0d17f615442b545bb89823334605845b0b760d6c5c145dd8bba302c61a8cd90982080c63185df07a617fe5df8bb08bbf00e437186830bfd17768c88ac917f6306c1078b988ad73044124837c835b06b466e8c53159234a41078bc4810f021c26184bf081a444c2bd41ad9a36065c28385dd19de06b4687856919fe177c2b541ad835a065a2eec1970c36343c0d6c44322b618e436981ad0bb9186e30d83e3178a17740cb84bf035a104c22486d30e5212bc0b0816f2206307a30dc197098612fc26084c51a4206b420984490d9a1b4c31a872900a60f3c2578bc5009e05bc8bc8c1e8c33105c89e46119a2e17845dd460799c20c3c67345ffa27e32f22f4cc3d1892) (q (ReplayFast.packedGroup 6 0x104462940459732016c22584c51779005e02284fd07ae008c00b4045808a18d43668aab1899011600384c309820112004c0070986130427c84e10012005c022c0cf079e013c88f4017800e18d43668aab0e9227b45ce8bfb2236440c02c8016801301141eb86eb001101160038d29061610440f68d1e80130f5c3718683008a314c057800919fd02be003840507f6348464781ad012a332c60f8775046e083c8978bc4808b0f5c3718683000e101c208800919ee30f40d68cbf1822091c3ba400989b6454c0034005800e00e490b80050012011460540098012001407487090db6186c6318007098633640b1805d176100260028cd3008a00242208572808b001402280eb0e121b6c30d8c630bfe13041e98cd8808b03fc64b80f10089021e1048bfe808b001c01c80090092047c16091a3192d00260038039242e302a002c007000a111421e8009182a06b46894009800a10f4222800901d61c2436d80448013002404380af041e2fea057c007007201240d6847b193d021e0038087035a347a043c4c5182d002603f8007173206b45de4005800a1b3431a870701d20112002c4bf098200242158429000a13441dc83e107c6014e03f8bc080131c2436d8009008b0f5c30d804518362efc639404580a62f041f080ce80131c2436d805300b62f0402d87090db6186c003805d18e5001e08a8045000e131407780af00123054222805b1a2d002601c8087000e131c00480fc81df021c0f78006815f001c2628ce4801311fc4b080f6800f03bc08a8007082a04ec2e940079a3604ec0778115097e04ac2098007001205bc25787250e521c1c36981510742021c67785691a1d00260228c0d1ff204fc5ff8b990412306a003c0ef022a104c0228119183603bc08a84130076188430e84c3097e068c0ce81a7035613040b784af0e4a1cac39486870c6a196432286d300a6186c1d0850b0cae0ed426784cd07aa001c00491e3015e044408580e10c96191c324865f0d261ac4347909104be0a64155833b044a093a095c13b008a045460b812b027e339c02d8d1e827f00e402f91a7113612741d791af0bca1642095cbbd189204ac0228c170276021c08a867b0c6a1c1c02980e919ce15a4683412b9a3e011460b80ef0256330a09dc115027e112c68984451a0e04ec6738d1f07c20e8c3718683008a0ec40778c490256301a09fc045022a03bc60b8c15082610f4609813b181a046460d413b8ad2021a08cc11509fa03bc01d83e10aca0eda043c13f027601140778115097e021c67b8c1102de112c25787290da615dc67d4087827e04ec02280ef022a00ec89086ef0e5205cc0cb8119010d065e077813f0276448436c86cd008a045413c8c17087a304c60d84fd0ea2077c5cc83e1032e303213cc13f022a112c2228d071a3e04fc09d811509fa1d444f68bbd07c2339c0cbc45b0a7d05ce022811501de344c60a844b0af504fe022811501de131409f8c1519ea102489086ef0c7205cc681818d888a03a20b9c0ef022a102489086d90d9a131468b8481090613140228c15098e045427e875113da2eec1f0838d19ca118c1ef413f898a03bc08a84c3097e33d42048b72827704540778409082633da022c045022a03bc09d8409082615fc67b413b8276130c5a8413b8986269c07f8173007215b430e81a3033a069c0d5813f127a04ec25b84b5010223f44a182c30d560e7420d413b898224fc02280ff0072069c30b91970d721d9404082c3223a0e7448f841b05fe04ea0b9c4c3097e2dca022c1730eca01120b9c4c3097e01543d6825514e101160cb803905860e7402284c3236646ec13c911d02e626c45a285f316020bfc6544173808a00e40cb91bb23660b0c1ce80ff0ada187426181a3033a185c0c6817313fa2d245858cb4831b00e42b6861d0986068c0ce861712a226d41f98cb482e706340b991b309862ddc01c818d02e615b430e84c303461aac5084279807215b430e84c3034613045c38a1d168e26cc3558b8e832f020401c802d0d2217f4200418d81fe00e413c81ef031a15340cb856d0986067430b84c50e3a1eb412a8a4514e6390c4af41ef890e121426384270939065e01c8279032e063608a84c309822e1c5b883b316bd011601c90f9008a063401c8279098613045af8197898a44420c6c03921f21ae4160847b0022063490a81ee831b065c01c4173822a03bc20a84131a4101160b98039022a11ec0228d2907ce2f120b9c039022a0ec40b980ef082a06320f7c039098612fc2608403171a2a042389110831b00e435c818d032f065c008847a832f158487c91830b6e13a4200418d898612fc90a8b7282e70b0487c8279220a01140b984c52222152a0b9c4c51855021e60f8d21010e33fa08ac10d0ab633540778cdd082e32f42fd824b022a1ca43a0854882a3110407441398b323362096c4b702ae07440c6412b848a0ad436b4115897e05cc2fd84b2819f0e8c0678bc081df00e40778bcd022a468c5f0411597d62fd408a84110b0503ae2ac80eb0861045608a807f172d04565f8875104121b345ea863500a63fe45f140ef97e2158c5f680ef17c604345f0844b00b50436286803881df2fac2b18bed007203bc220844b17d22f842af845b22960f12077c10d172e00e4077850d17c103be1f380ee821b2fac2b18bed007213041e18be10896) (ReplayFast.packedGroup 6 0xb42a981d1098a0ae424484ff1102176c02c826b0086180413a80c10cc6184c4328731085e06fc43b8aa31ca6203202cc21f09fe030c440848f0bb60bcc27b826f09be0a6c04885a723b203e40fe80b506f1013e8e8807b040a002c27b805900a6013c12c81f8809f09ac02c85c700a601ec10284f7014a002c00482b900ca0f0429384c5010e15f4401804e80cb06fc3df400b8016019406190bd09ee0024137805900f2061c0058065018642f4137800923a2016403c834900a6028c236807b098a2204043860105f6200c1ab84a507dd021e331801f10ca26dc41087bd033101e61028079225d016627b805900f60812032c00b008b019404c400b808a4644022830700460324161823109ae062415e8237064601fc14980090b72396c90985cb019e149412980db04fa198c43c8057010e002c2fb833106bd033e183818908e214cc1744045819209a403f831f008a173410081f500d709dc9098514808b01148e88e5a808b032416484a704a609a418f80090046011428a87e703ea0a4422383ab105e149403584bd0b962272022c0c904a609a400480cf0f6e055490383ab103e132402240cfa34a0324164825304d20c8c03f831f0012008c21a801b03ea20bc0678c2b0c06036e5988b69162e0d546c640cf863e0b2421a84c503a2316a064c21f018613dc191807f063e002401691d1019e180406d9213019209bc38e81370a32099410040db843e13dc2e68471026e0bc427f863a819f030c8e881d1005a087c27b807f063e002461585cd0b9613142388879070e04dc27f888105e2024c2ed848f23b20cfc0f285ef11150306011862504ea1e82043c0570cc60d3c43c406180c20242032c26900ca174435e85ad0f9901961348053010e06d414081f703f2487c8768065099205d2043d1d110be014c136825304d208dc004829301820b1421b8087017202ec8ee81d10e7a0ffc288921f098a033c398801f0cc6184c13e803d10ba083418140cf809e200c623823904160664425844508963832027cb531d3e013a043c85f01820b1421b91d10a2a07d488f8187112e13143df81ff01a217cc2c683b3010d030626b830680bf1ec47644015863a203a004c05f0456002406080cf002a3fe41024015802a0ae410f82f1063e1fd200ac049004609b405c88550666005419240cf860e017a060c05f0012173c2ea82c313c2484c42940098b521e94004851480d310d4164406788220662031c83f0401017e02f806300ce1e942e7805304b20f72033c05f00ce0ddc034406386ee018c034c20510be114a031c05f00c6019e2e6855307b5018e02f87a50baa0c7c2cd83770401017e033806300be01a428a8519040a484c2e6860f0aa613248ee817a817f352c69982471a7502be0af81c081131fec7c54033806639f2043cdeb0faa379a036c7c903f1017628280e702110006000863e80b7078440440598d7a12e2029c58900a6172402d858b0916173401182d700b20174291820080bb0b5c4158a4d0085016e2c4826d00a6172424585e517461734415858b00fe469402d8c2b005a02f424c87c680b7014c2e6807f04d21f72029c5890b16014c31285e70bca4694293828d046e094c136838100fe00b404087bf017a09f4309801f0e621f943318531007a2124106830a80b301741bb83aa80a71624011838721da16a419a802d00b214ec12980950cea47f4029405981860cf413481f70409014e3868204809f0d5c42b844b0e223b5c026c20f1aad0116028846f08d1010e13781f1064900e609b8168806b247456c80db15c1001e299843706e60ea4254400581f20a7a000c001000a33ac003820f18710016002800700da1e54002800700da011401a820f000d00d62628039006a001c2618c4d188231241f3843d16b900e60028007007231341088c2e8073001c002806d0f2a13c406c4035806a001a002c007000a00d60868138800b001c00280390b9a131412d80431a3e306c01a804f1a1500d62258007006a063431c86d3011234a2021c03904b613142e68007009e014c0268c17087a010a029c007041e3102027c45b08e5001e01c84bf009e001c03f8bbb173a0164262825b177a2e64225850b0da61ca425781711759001e000800700a62ea41bb8cac80a7014c2324059977613141be405380a6000402c820d187101661bb8006809f00040038039009e0f0c1bb8ccc809f001c01c92171761013622291190ec1010e01c84bf09821d843668707085603ac0728c050e5e0b74043400982fe061428440018002002430840058bc2345a000c001000e010c00480050072340c68b8c15188a1064161820d196500060268009000a340c68b83e100b6112c02780011a35013e003819b1a250136004810d19a5005e02480f3237e0acc0604009801201fc00b810d0b29005e1f083e31781000626184c10a06101c17683f70db20f3c366800080130014004801700fe2ee200bc005001231041078d0a8013043400485a1000e446c02180390abe02fc264911f102e32ec1c6400980fe00241498017019e1b8c3418c4d198e0fc41238d288013005c00480390abe165c2e6804588ca32da00bc0090072157c03f80170b2e17342328467185d005e01c8017008a2e74161820d1751005e1eb86350d9a1d84107801717f6112c0264017841e005c00381ad1892)))) (q (q (ReplayFast.packedGroup 6 0xe2a034c069064d02be16480c1050e024c057412586e2377a08dc9f5004901d609d819902362cec1ce8b5300ea01fc0cd812509ee046c59d807f16a601d4534826b0f5602949188201098a01920cdc125017e29a20ccc07f16a601d40928a69032f030c05f411b824a29a41c7893d039a063409d819700023dec08d8bce832f06345a9893d00e600b45bf862f09262dba0c6c315027504961368b3b02762d4c03a8269004e04940c6829d15fd04961368b3b02760c540e58b5300ea009c0c683d1028a2de40d281250b6e24f41c3831910e22df45bf847108d6179424d418d8cc204c41e6893c8313159c03a807311e5022e0c4808b1ce5062604581a0830f061c3fc8db6830f0f8c1f3901480cb073c03280b52171060e441820d041635220bfc30d1d3905f685c80b523b105d6298854482e71b941e591aa826b21f40b940b5816a062490940b5816a001c23940b582ea061402480b50a9e06f417840b584b600b423881750312061407f817d2236025c04a809323a2118422f813502fe02d452f85670f5502d645587e9016a26da0bfc66300ae219443c85eb108505f601184f7022d05d64e7826d000e0cbc26b823a82e7351c4198e1e82df015c30982a9003d01c603882a70dce0faa0b4c1091c8101460db8050818f13a41394033808200ca023c047018d01de0e78076826712840994163837a08d2056c0f7122202b447f415f91d643fa08ec11d0b8102ee05d84d7030a153a0aac155050a089a08cc119000104ae0008081025504660408118827704ec09f8973024609b44ae81e302a223c4016815f000104ee091826d12ba054409f897306de04ea0afc0a7018638fa0acc5290b8105461bd807f024626bc09f897304da38144ae413f82461fac091837b00fe266c09f826b12ce26b429489a9134e0fa41e384c51c3a09b44ae8151077e012c05f41519bda11242258e250e62096c1ce413f8246266c03f837b0fd6385c29489ac824723c44c981cd024626b47b882c70d8e193c09f412391e2264c4cd89a702a216ac2d689ab13020f240914151934e05444c988f1019a266c1bd81dd213e21c40ac86470c2a26bc4b986fb08423a1c1e484711355056606681cd224621c409889af0d8a00b41c8836500010546179885f135623c44c981cd051620044d7921f0c5e266c03f837b040a131422989a703ba0f240988dfd1bf21b142fd8396827f266c0ee89a6827700b4000413980de0b42094cac9025208148c883bf077a14348e8800f0022136426d840103f2095c13082690f260dec07586e0825708b40264129825213140948471077e004c1de84dd22fa14342e885ad13722b248c884f3025604e409d82cb12e62b3c03a828e82770a4c1448aec82730b2c144817d158504ae7b78f831af60ac435341298a1a175a05fc0bf068209241228dde8247033403982fd03ba427c323861522b1047e2628778823308b40b541158c5e46e43444111873614f404e8bd6821b105c000410b90360cdc084c24710fd03f62628dd881f7064c7ea800081ef02a4055802481eb0204026800b801620b2078c4c501d103be040804c81d7296c2948a6c81d30a5c03f8dc681cf45540e891dd22ae062a01ec0410ce100c601f803d0061039670e84111c4501e615d82af00f1036e48582691225033e17c90e4819303ec65d40058526001415640c185960b2407a82df0521026661f8d96811b08f442e4087904a0cba042cb032222118c0dd407d819603848ae91e880f7021463c407980f22b246e74079a0a601ae1078f4e809b3a9476b807f009901960e791d880c307a43ab861f05b500d601a82af108d00d66b88af71a9d002e0058035129901660ab81c0808718141c3403982520724038851c8003010c00089fb140a253c18c88fc800323f40218039140a253c0388000809f42440d28a3c80032814021894f000227a403f85291426372c18e80810a263592000c94f140a010c093838311fa02340e482d90cb609c4349804f0c2a18c431689fb143609ac13689d1004a032c12e80010432086c0a490e113e1013e02188fd0a52048a021ca1911fa2814508894f00e2072489186470d26033402c804f1436010c4fd826b2442274486189e88087253c317909f05e6010a02cc94f11fa281403881c900b1013e4a788fd140a01c40e4804f00b311c450a812911fa1474508404f929e23f450280710392013c5268a112246192c32f89fb129e23f45028071053a27a42d6807f1746076c6ec404f929e23f45028071039212d450b8a131422448c3258719105643b41c389e90b56107450a404385fe487c4f440398636253a01ac103020e25c2005c103020a276a004cf31047a09fa003c00b007209b4021804f06c201640278043007209b412982690016002401180a3091201fc2e58881098a132423891d1064a143c003852502b2018416e82e305ea482414f863b00fa015c5634007806a20c41ca87c716a6157400387c0806b198c43c80570bee228c01a81a880b3013c029c1f30c1d013e029800b04b2010c2e6803904d2013c03581f8809f010c2e6807f040101168aa84908087011401cc00b0186010c45384f7223e484c0e8802d08b2002438e80c303060ae48e8821f09ee30ac027826b064200e2027c6011fbe0852021c00b043e030c004802300f6013c2e691d11846) (q (ReplayFast.packedGroup 6 0x249c59780cd03da264403780e10c8e1a4c325868500fe02a42be8ab9040a079c86582131512078c0ef40a98052249c59780cd03da264403780e10c9219a4323871b0df62cb403f80a9005a2cdc05e8a5301b62ccc24f8b9517262a240aa8b0681b707440ab84b701b616c40c740bd8a8602ac05e40db8322063c62d82b301d902f66e68d4b000e1e9a054c927165a27e404e8b37043a05e4599815d160d02764fc8b31020604cc8d98b328107376402cce19048e35f2014c38f0052020c08882f300b202740af80a902621b141c882c7025e0c7c09540a981520d148918a06815305442d7409d80b20e3c014808302220bcc04e85ad063e02a405e83910d8e193c06d815106f5036e2d781a8817b2e8c05e40a9871e020c1a28a0713b6448c09886c507222e8c29b409d80b200a408882f3013a28341a283a6813b04441798059015246cc04e84a113422d8409c8b6a81530dec0f78b50813b04441c7832f23660164014808305e602a404e819506a6262458b806f1632197204ec6a11eee146c28684c505060a8a02cc38f0052020c08882f311f624b44978059013a24dc31882c70d8e1c0c8d9893502ca2e5406d409d91de0bcc1c785ad063e245c1b283910d8e19b40438ba30bca248c49a84a10295016649688ef11f624e437284ab0d8e05cc336893500b216b418f891702960f04491405991f624e447781ff126d00a608882f3071e00b40e88059039a057c08a812b0c620b1c11386c30eb200a484f83170aae028c4db876504aa09a40c4856f013a16742df409d897602740c58ec723221e12014c059039a0444179802d022a00a4095411582220bcc016805902be16b418f811482bf0dec09acb51102a2d6a08ac007039a00b41c78135134a25c44cf83670aea12943b28114826b073401681350c5e2d945658b6900de04146529122826b062409a815f09262b1209ac02d044e0d9c2528575073e17648f781bd0b450166088802d127218bc17988ef03960e6435f86930d8e1c0c497892d03a201fc02c891321962e540f381eb1269016649c892d05e609a448581c706fe3cc449a82e304ca0162088c38f022216e431887a7026a01fc0168227030623bc496892f03960b1c360868f0346244c134890b038e0dac6e69051041e1604051825083471afc34986c30cbe432c0d181e7236a31ec49941838c620e3c2dc87a70306427c1bd8631071e16e43d3909f062e02ac4db81cd058e09a484f85a3133a068c4b24183871e16e43d381cd00530b1c361865f034a0334014899c826b04441c785b90f4e020c16386c70c9e04d4262818306f624b40d4d12316a1060e03f81831b9a372420884171b7e474469c41838d8e193c03f834502a224bc0d1891304d2030c434818283471afc34986c70e06432c8f4820907da0be4828415183ca01bc4ce413582220e3c2dc81a8822308b41c78111126e24b40db81a2824721c4317821a8223048c03f822d071e00b40958007026a3a7c088921f0a1a30cc3b284ba826b04d40a881a3800e487c2e884c50a1a213a09ac0070a3e01bc90f8dc11a7217446e584c50a2e143409a8dbf007614aa095c38f0f4e08c2091c1cd045a0e3c09187a7141a08ac118813117461b1458d83530721048e11685d50ba2001c03f84c50a1a048c0d1884e82470e3c74f812b0246000403a8a21033e2d6a11ac99d0fde256a118c93716da464c40a8b62845b0e3c2d687a70b6e11cc074418996ba06242494227844e24e2115ca0d16b207945b14227839a0e3c4d283ef00de08962d1821b873206948b541a7834e289a06fc1bd01bd07fe692893083db07244c841c7925a242c2a18938801702040054173838e221c0b9836d081e12320c9c31d08f105a6760824b1c5504463d386f712fd04367aa810d23a238fa086d1911eb613140518f5703262214086403f822200fc3df4111882a028c05f803b1ff20ec402b82cd0f7e14bc2988dd51b460d7402a826101c60f0201fc415005e13ec05183e70ea21c4c368873f041e3c9413080e30a9a3d4c08782370f2207fc13782e3022100be03f8ddd007e41e4017905d082a0dea017d191007e2b246ee802f014641e40b581ed20d20be42978f5902d2143483d82bb109107b60f6816b007e028c83c822520e907b618789b920dd00fe8388e6f23a2417483c803f0822131483a403f843640a401f809502d6089c8e881ed20ba41bc2228074844f41d410d9029007e02540b591d120ba02962258074812b02d422b403f807e474482e403f807e094c04a912f014900fe113816b007e13148384227843640a405a8306807f41d483c9069007e112c3dc8476844b0d440c9810c843701fc3ec421582d6041c03a41ff85ba09320fec4eb1501029612984f7014a36320f9c311243e0bda0f8c25504dd07be1688b58836b44fc0da867f09aa0ca20f2c0a91235078603f8d8c83bf09a452941db8bfa09ea0e7c89f1ace0f9c3e541bd8196033454741bb8f2a279c8c4407980f201320dbc927062a23ba0dac2470bee0662005c00b02d502c61498e231a92381c0588d80835708dc3c841a98f4e03a20d3d1e914b9068e44482110269068616e839b0a2101ae829806b1b9d060e0c1883c833b02d4875419b87b238f208ac9a5134204544c8419587f206520ccc5050c85065e11b8196806300c475440c18c46) (ReplayFast.packedGroup 6 0x35c401f8247009203c46e484110762112421e804b1b9e03a46e28205070a03cc00f82b30e763c7203dc3b11ae201ec123803e80f735c46df804d01e2372422580a10445012e6df8085040a01ec225843d009a03a46e28049018a157c02581850832024c04140a1856a00fa042cdbf1b9e18f42278449009a3b346e4407b81e2372201dc7ff1a721e7c6df8d7100f6368401d8503233200fc04285490a8e1bb42f884d31b9e372c00f852b1e3a16e43d940859b7e1d0c36a801f155501ee01d850300f611d404681610526041c0774083819211bc03440779c0635142078e1880e70be40bf80cf081a4352030d1cb0381015e08f8c2a80a704ec4948053167a2cb401c8b3880a701fc4948b2d00e6015c02980611a12002c28f831f054a00fa030c07f12522cb402b8b41167214a409d8f7100e60334153804f00e2192c3af865f0d0a17047168217032e31aa02bc05300ae11c4042921280af3dc409d8b4100ea00b45a18929165a14a4027875f029d014e5798929027601dc40081c9024e051432d86930d520184545805300fe0cb4238826901062952029c13b024e24a40e48077028a196c35480e908e201fc5a090d103ce0812027c6510cca013a014c1c92245002e0298589077a015c004801500fe02842c5802d0a36188c005802901a235ba02bc5890012005403f80a10b1600b42e385cd08da2e8c1de82050fa6002c01480d100ad0286302848b073a162c302846d091607cc074403d8d3e00f2028c1b100a1012e0d88162808f012c023409d857e0b5203dc24300f502461038866800709040014077847e24a202ac0ad000229b40538940807b04347a84033827601d45368a6f0ade051a005c02d236618342f1800b00aa4524201801100421eb412a8499024221a40128a3514be041c717400b8c1e1434016803d0016214c3b3400b8a3600b4019800a807b146c016803d00022b0c0198214807b00243b3403380022b0c1ac8b14806300f4019803080db009c195402b85f2438a011c023005501a6011811680bf00fc017820f021901763b684170ff900fe6ef805d1a7603f46ed8417007e37448c880fa807f017469d8d8d007e377a02ecdd900ba13146ed405d80be05ac8e88dd100ba377a02fc307016a1efa02ec4110149010e1cd81928053010c2518766802b0e7413680150a1a0054004826b00520e6c02e82c30f5a06cc1a480a10216017c03a813f0002040c0b58169041201fc0cb405f835e300202ec0090f5a07f4131822f01f2056a014c9b700fe00a4004802d004a02042e28fd5098a3582014c01505860c7415f858b052609ac179856d001201fc4db805f0052258c2948d651b02388c6db918f00b900a6135802900d228b45128529023a2f2a014c9110a5200a401740698392032c070864b0cbe1d645e58159148d017e4ad890b144e298c520802d039207a408d82e4802b017c00a82cb00d20054135860900be0b241c9800907360c7403b9095102e182a00ac60f098a01b402f826d04d61a843078609103e229c1958015069a18243d180090f5a115451d406d8c1e1314004826d0d4209ac30487a30f5a183c564805f103e1e54195801503ae2b240048851137226dc1d6405f80be01a6262860e80bf0a84135860f037601fc1cd831d0c16060423c820080130024146866f051a094c00484c704da1314003802d0a2a447c1348091096a455c8e887e7046e17c404e82930b0e01b410280690c120afc8ca8f3104fe363429880d100be00cc0cc40698bce1814057806880db01b40fa86051e21027619782050622215461580f4801300b404e807f018609b428a860d0bca03048a485e70c1e09a490b820510aa07d4004801f00ae184c33180d1041a0be204ec60d0bca183c003802d0fce030c2bc826904da02742c782bf09ea469405485b500120e942398c2a815300b4061826d000e0cb204ec02d018609b4003832e80df061c809900f07ca36ba014c5291c2e388c6a484c501663872013c00904d60e7418e8321004e24bc5b18ac5133a06f40e4806f01c2192c32f831316b9009e004839d06420c74013813b06f62d64561892d0392448c325865f062601d2013c009073a0c8418e802712e2268c014826d04d60e7417989b7013a0824017837106de26940168344813b23bc055896521961a5c34d86950eb2193c3a380df038a0d1401689a50a86059a014c97111de0e74179826d12b602ac0f180dd0c96191c34286fb0426079c014402780120e7418e807f004e02741368917121602a449c802d018621a447d836f1a7502a62a18124813b0e7418e891704da26dc0f1809d005a24e40e383711eb502761ce831d122e09b44db81010689009e0e4800904d606f41ce8321063a01bc070864b0c8e197c34986fb0052079c8658a9314f60c4c013402983a60e74135807f04da3cc403f8029013a0d0c0d3409d881e18ca014c07f09ee087c0ce80c30122477407c84e70f6a32540d34009805201fc5978927132201bc06681ed01c2192c3238693015202f417986490cd21bec32f8b2d01b6027459b800914a609a45448b950caa2ccc10c85ed160e05e44fc814301fe4772004c0090a86360a04ec991005a0272004c2031e6200242a682f881b72cb46cd90cb151209a45298543017e0a3459b40bd83ce432c544826914a609843d540a98052))) (q (q (ReplayFast.packedGroup 6 0x131400882f304d20cb40138053065e04ec06685a310e20c6430a8a97170a0c04307858f03ce132c11d402180a6004417981d514da0b44486401f80220cbc0018237003e0d243d6401f80a60da40f0401780fe0dec70b801704da00fc02c80ea802f0dec03f8011000a000c19782330526005a00dc13b0032006c029401d81622504294892c80372d4449d831916e900661368161000601fc1bd80191a92065c0754019802201fc1bd803f04da00540b082f300060154434816d0a52388c0848032802f000c70c8d451c0635f4297814c802301fc008839d002e0dec01a4017831a014a008c005002203c4001804b00ba4132008c011000a005c17c820b1f29005e108801180fe001400184ef000601ec6c1400d800601da004c529000e0b4c16e8aec800f000c42d40058006153412a800705e6005c1f6800503aa04ec4868a67019a296c15381c90c8e01f437d8a29083e09ac30a909f00a5001600382f3000a005c1f680091216243c006890323d2044c38289070d920c7418f8909122211f44744009802e00440048a5c802301fc001800d003a004400c801b07fa3f1c26d849d0de2015a00dc00d003a027c03f8007000a000c13780430035007603f8007000610041ff84e901c6006e3b280f70c65003603f854d0006003420084e309b600dc1de8056801b01fc2a68003002200840bb8ff9077e015a004c54d002e0fb40138a410226289c1358009001a3f1c1ff80190929003652980cd00060a548d98a650c5e168c11a40098a9a09ac03f8005000621d43bb80d30c66258406a86ad00d204b2003c54d002e000c03f839d001208147fc8007001a015c013897e801b000c12a8820800f01fc01a800706f50026286800523220b2a002c07f000a006c0948551001200d4011801d004e003447583e52322143403c8f42803b005c002801b00fe0e7400e82690b790026002839d002e002200dc005073a005c00d800980120c2200dc00500fe08147fc8017006a001c00f81d5004e09a400d40238006201a00ec309136e00d2002c54d003a001401187770a6a021a011c0050a9a000c0f84005803a005c1f6826d073609ac01880150046189461b802f007600940dc915501020012018c957144628e4482883b039201f2012c0150046189461b802f0076153400b800306960b8401280311aa61dbc06b8041220e0a7c409883b007d00c661b801500060704173832b0b96050401e80310083076c1a34031a20e00c201ec1c1000604dc2288e950063001445788131f8500be2008637004b0064010809b0f520702011c017000612ec274838708021214008809b223615041c48025136e3f5200ec01d073609ac071805109d2031c030401d8012153400b800304de01fc19783250b5a21ec87685ed094612140df803f03aa017c2d940098a9a002200dc1f709da07d200bc0030a9a1eb2004c00304a9001e03f8003006a066c1078de0800701fc004800704d6000c13684f71161002600391d10006009c0318c2a800f005c00391d100060cb40138c2b1ff20802001c0170012025407380c30a2a09b413480028013474426284c9005e008c00b801b000e002401e801d04d2030c0be878d016e0be412385290fda295a00ec017000e1314264803d065e0a4c196802f23a2002413780030a2a02d40be8253098a00c48ee83a9046e008c00e801a806302640e740239e623fe4331401d8062132426285fb00463fe40bd83a504fe007404e85310c76066462380748047184c13e85310331000e1378017000e0cbc19684c5099200bc00d91d10012094c011804104520a141d2806f0c26198c13e81cf000605c48df8730808320142c683f310ce0244068852901ca01c2011cc5b004500f600b91d1001209ac13680c309ee02d48ee88c900ca206421c88731e6221b46cb89b700ce29ba017c017000e0024013832d04da09ac06184f7016a4774464817d103210e4439843b1b2d006e01e803f041e00ba00bc007002e1e548e882050012028c1ce84c51ff209bc27b826100361e9c01382fb092a2204401401b803e21943e84017a3a2005c13687a7002e081442a861302de198c129827d04da082c1068ded008202341d98844802f474400b820510aa094c11b8045040a215400f82690012021200bc017040a09b4134801b050207e405d853880371efc10285210092006400d82b3237d012602481f500b602e41b1822901a1005e102885504d2094c11b8009002e09dc0fc84e5035a0116035804d0106113c42b4017840a21541348253046e0024401801f002e0114042c4e5004e07da022c7370105005e04b8017008a115a041c031006a0ab404180851e9e30747a08f231e7e17dc0ba4085810a40e40da9020810b10944254083a06e3d343c1884a80f734cc2078d788097125c02e876d081a410201dc48b0b25003605190511bc20be420b904b061e0efc1de800d208900de7fc8d5104cd00d66e68d71009601ec69c88370a0a00ec6df8dcf0106013401a87210cf619f439f8dcb01b200dc6d082210d16095c6e48c3f1b82145c0ec8dc5061e043c6e14037906e0364041804d1b9e01ec69c850504c200fc01b85f702da370c0a981c2810700ec8c88dbe80f700ec8e88dbe809700ec2868dbe807737341d8804b00760812025c0f11b9210446b8879d007e091c2fd886f00f6) (ReplayFast.packedGroup 4 0x9a4023400d80fe0004002800b8056003410780030111000600882f302760dec00c826d0002050c3308131003624340148a6680030064136826b002a002c000802d03a204ec00180ff036601d4082801d002e1eb43e78a6c803b00b4001813d0ae2022c51b401780220064005800100060d1c0a4826d03a209ac0d9859f002a0dec09d831d0f5a005c536890d1452299c5218a4b0392023a00cc015001600041bd802d02760044179807f00a60cbc0e5801d2402089200ac00b00020dec016813b00220bcc03a80151286006402981cb0c5e0e6490286c3020a197c48c829d063e247a00cc01506f600441918018802b01fc03a837b0276004417981c9003e014c1368321064600fc00a8021019a1d140a18145020a1e3a010ca6706e22b3200fc13b0392002c000807f06f600b400882f3026a013c382801f02462dda00fc0cd092600e44388615170610842a984711071006e001807f017d00561368015000606ac537401984da00544a1890d12320dc400bc07f007d002e09d801700320dec029801105e601d4081819f02861984098800b16b6250c0ee8b768033005c0b08011002a09b4191811906720dd41b78ad4802f00641bd801b003e00840118016803b0014001801c80470044196832f00fe001400180270046250429480b08047)) (q (ReplayFast.packedGroup 2 0x4564800a800f1434008807f2322003400084c500120b2400786af000d003e008826b0342001a004c00323221314002800100e61434279801100fe0034195800900d90036000800d00fe004400280030b9a11c461985c3077e0ef48c889b9001e004c26c84dd22fa131400381fb03f20b74130831f04ae) (ReplayFast.packedGroup 0 0x1c0018001000a2242003c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24086 : (runProg 6 (evenMask 217) (s24086,get4 s24086 0) p24086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106 h112 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4264,(R Z7466 u118 118),(R u1 Z3 1)⟩,⟨(R u20 Z973 20),Z5146,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6110,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z3200,Z6857,Z3200,Z3200⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z4506,Z7735,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1259,Z5429,Z1259,Z1259⟩,⟨Z2327,Z6311,Z2327,Z2327⟩,⟨Z3495,(R Z6999 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z471,(R Z4767 u72 72),Z471,Z471⟩,⟨Z1401,(R (R Z5625 u103 103) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2546 49),Z6626,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3684,(R (R Z7164 u44 44) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z704,(R (R Z4982 u76 76) u102 102),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2991,(R (R Z6761 u82 82) u116 116),Z2991,Z2991⟩,⟨(R Z3986 u72 72),(R Z7279 u82 82),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4322,(R Z7633 u94 94),(R u65 Z28 65)⟩,⟨Z1046,Z5192,Z1046,Z1046⟩,⟨(R Z2002 u40 40),Z6166,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4554 u100 100) u102 102),(R Z7762 u44 44),(R u65 Z239 65)⟩,⟨Z1295,(R Z5493 u106 106),Z1295,Z1295⟩,⟨Z2357,(R Z6438 u116 116),Z2357,Z2357⟩,⟨Z3557,(R Z7036 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R Z510 u106 106),(R Z4838 u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1427,(R Z5674 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2635 113),(R Z6695 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,(R Z7187 u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5016 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5967,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z3025 63),Z6781,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4030 u72 72),Z7297,(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4388 u102 102),(R Z7665 u118 118),(R u1 Z45 1)⟩,⟨Z1085,(R Z5342 u100 100),Z1085,Z1085⟩,⟨Z2143,(R Z6211 u82 82),Z2143,Z2143⟩,⟨Z3366,(R Z6907 u82 82),Z3366,Z3366⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4620 u102 102),(R (R Z7794 u116 116) u118 118),(R (R Z296 u72 72) u102 102)⟩,⟨Z1324,Z5541,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6515 u44 44) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3615,(R Z7066 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4874 u72 72) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1492,(R Z5723 u102 102),Z1492,Z1492⟩,⟨Z2770,Z6723,Z2770,Z2770⟩,⟨Z3814,(R Z7228 u82 82),Z3814,Z3814⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5077,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6019 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z3095 u44 44),Z6820,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4074 u76 76),(R Z7343 u94 94),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R Z7699 u94 94),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R Z5377 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2224,Z6254,Z2224,Z2224⟩,⟨Z3436,Z6972,Z3436,Z3436⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4704,(R (R Z7843 u44 44) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,Z5576,Z1371,Z1371⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3649,Z7128,Z3649,Z3649⟩⟩,⟨⟨Z671,(R (R Z4945 u76 76) u106 106),Z671,Z671⟩,⟨Z1510,(R (R Z5763 u100 100) u103 103),Z1510,Z1510⟩,⟨(R u113 Z2947 113),(R Z6743 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R Z7249 u82 82),Z3866,Z3866⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5113,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,Z6063,Z1821,Z1821⟩,⟨(R u127 Z3151 127),(R Z6838 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4138,Z7413,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4274 u100 100),(R Z7488 u118 118),(R u1 Z9 1)⟩,⟨(R u20 Z980 20),(R (R Z5150 u100 100) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z6861 u118 118),(R (R (R Z3225 u94 94) u118 118) u128 128),(R (R (R Z3225 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4518 u102 102),Z7740,(R u1 Z206 1)⟩,⟨Z1282,(R Z5454 u100 100),Z1282,Z1282⟩,⟨Z2340,Z6334,Z2340,Z2340⟩,⟨Z3521,(R Z7011 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z480,(R Z4788 u72 72),Z480,Z480⟩,⟨(R u20 Z1405 20),(R Z5654 u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2550 49),(R Z6662 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3699,Z7169,Z3699,Z3699⟩⟩,⟨⟨Z715,(R (R Z4992 u76 76) u100 100),Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5818 u103 103) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3002,Z6766,Z3002,Z3002⟩,⟨(R Z3998 u72 72),(R (R (R Z7284 u44 44) u82 82) u116 116),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4334 u102 102),(R (R Z7640 u94 94) u116 116),(R u65 Z32 65)⟩,⟨Z1057,(R Z5318 u102 102),Z1057,Z1057⟩,⟨Z2104,(R Z6175 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3259 127),(R Z6884 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z262,(R Z4568 u100 100),(R (R Z7766 u116 116) u118 118),Z262⟩,⟨Z1299,(R Z5514 u106 106),Z1299,Z1299⟩,⟨Z2367,(R Z6451 u94 94),Z2367,Z2367⟩,⟨Z3572,(R Z7043 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4850 u72 72) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1443 u76 76),(R Z5692 u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u20 Z2667 20),(R (R Z6703 u116 116) u118 118),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3746,(R Z7198 u82 82),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5983,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z3049 127),Z6789,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4046 u72 72),(R Z7304 u116 116),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4413,(R Z7681 u44 44),(R u65 Z66 65)⟩,⟨Z1095,Z5352,Z1095,Z1095⟩,⟨Z2153,(R Z6219 u82 82),Z2153,Z2153⟩,⟨Z3393,(R (R Z6914 u82 82) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z300,(R Z4632 u103 103),(R (R Z7809 u44 44) u116 116),Z300⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5549 u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z6526 u94 94) u118 118),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3619,Z7098,Z3619,Z3619⟩⟩,⟨⟨Z618,(R Z4909 u76 76),Z618,Z618⟩,⟨(R Z1496 u94 94),(R Z5731 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2777 u56 56),(R Z6728 u116 116),(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3830,(R Z7234 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z763 15),(R Z5081 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,Z6027,Z1770,Z1770⟩,⟨Z3101,Z6825,Z3101,Z3101⟩,⟨(R (R Z4086 u76 76) u102 102),(R (R Z7351 u94 94) u118 118),(R (R Z4086 u76 76) u102 102),(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4468,(R (R Z7709 u94 94) u116 116),(R u65 Z130 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R Z5383 u102 102) u106 106),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R Z2236 u111 111),Z6270,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3452,(R Z6980 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4735 u72 72) u76 76),(R (R Z7852 u116 116) u118 118),(R u1 Z415 1)⟩,⟨Z1388,(R Z5589 u102 102),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z6590 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3661,Z7133,Z3661,Z3661⟩⟩,⟨⟨Z682,(R (R Z4959 u76 76) u106 106),Z682,Z682⟩,⟨Z1514,(R (R Z5773 u100 100) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2956 113),Z6747,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3876,(R (R Z7254 u82 82) u116 116),Z3876,Z3876⟩⟩,⟨⟨(R u20 Z922 20),(R Z5118 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6079,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z3163 127),(R Z6843 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4148,(R Z7423 u94 94),Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4282 u103 103),Z7593,(R u65 Z20 65)⟩,⟨(R u20 Z990 20),(R (R Z5157 u102 102) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1941,Z6139,Z1941,Z1941⟩,⟨(R u63 Z3232 63),(R Z6872 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4528 u106 106),(R Z7746 u118 118),(R u65 Z221 65)⟩,⟨Z1287,(R (R Z5466 u100 100) u106 106),Z1287,Z1287⟩,⟨(R Z2344 u111 111),Z6346,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3533,Z7015,Z3533,Z3533⟩⟩,⟨⟨Z484,(R Z4797 u72 72),Z484,Z484⟩,⟨(R u20 Z1409 20),Z5661,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2594,Z6670,Z2594,Z2594⟩,⟨Z3707,(R Z7176 u82 82),Z3707,Z3707⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5002 u76 76) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1627 u24 24),Z5891,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z3012 u106 106),Z6770,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨(R Z4008 u72 72),(R (R Z7288 u82 82) u118 118),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4342 u106 106),Z7644,(R u1 Z37 1)⟩,⟨Z1072,Z5328,Z1072,Z1072⟩,⟨Z2109,(R (R Z6190 u82 82) u94 94),Z2109,Z2109⟩,⟨(R u63 Z3271 63),(R Z6898 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z270,(R Z4588 u100 100),(R Z7782 u44 44),Z270⟩,⟨Z1303,(R Z5523 u102 102),Z1303,Z1303⟩,⟨(R Z2371 u48 48),Z6470,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3589,(R (R Z7048 u44 44) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R (R Z5710 u100 100) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2707 49),Z6713,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3765,(R Z7218 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5991,Z1712,Z1712⟩,⟨(R u127 Z3057 127),Z6809,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4058 u76 76),Z7322,(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4426,(R (R Z7685 u116 116) u118 118),(R u1 Z91 1)⟩,⟨(R Z1102 u24 24),Z5362,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2159 u44 44),(R (R Z6226 u82 82) u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3399,(R Z6921 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z320 15),(R Z4648 u103 103),(R Z7813 u118 118),(R u15 Z320 15)⟩,⟨Z1344,(R Z5553 u102 102),Z1344,Z1344⟩,⟨(R u49 Z2511 49),Z6547,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3635,(R Z7107 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4913 u76 76) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1502,Z1502⟩,⟨Z2912,Z6732,Z2912,Z2912⟩,⟨Z3848,(R (R Z7238 u82 82) u94 94),Z3848,Z3848⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5093 u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1788,(R Z6035 u82 82),Z1788,Z1788⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6829 u94 94),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R Z4098 u76 76),Z7371,(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4476 u100 100),(R (R (R Z7724 u44 44) u94 94) u116 116),Z159⟩,⟨Z1235,(R Z5392 u103 103),Z1235,Z1235⟩,⟨(R u112 Z2274 112),(R Z6282 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3460,(R (R Z6990 u94 94) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4742 u72 72) u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5598 u100 100),Z1393,Z1393⟩,⟨(R u113 Z2537 113),Z6607,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3668,(R Z7142 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z690,(R (R Z4969 u76 76) u100 100),Z690,Z690⟩,⟨Z1518,(R (R Z5790 u102 102) u103 103),Z1518,Z1518⟩,⟨Z2978,(R Z6752 u82 82),Z2978,Z2978⟩,⟨Z3881,(R (R Z7260 u44 44) u82 82),Z3881,Z3881⟩⟩,⟨⟨Z961,(R Z5129 u102 102),Z961,Z961⟩,⟨Z1881,(R Z6091 u116 116),Z1881,Z1881⟩,⟨Z3177,Z6847,Z3177,Z3177⟩,⟨(R Z4162 u106 106),(R (R Z7442 u94 94) u118 118),(R Z4162 u106 106),(R Z4162 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R Z7609 u116 116),(R u65 Z24 65)⟩,⟨Z1023,(R Z5163 u102 102),Z1023,Z1023⟩,⟨(R Z1945 u40 40),(R Z6158 u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z3237 63),(R (R Z6876 u44 44) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4546,(R Z7756 u116 116),(R u65 Z232 65)⟩,⟨Z1291,(R (R Z5481 u103 103) u106 106),Z1291,Z1291⟩,⟨Z2353,Z6418,Z2353,Z2353⟩,⟨Z3540,(R Z7032 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4817 u72 72) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,(R Z5667 u100 100),Z1413,Z1413⟩,⟨(R u49 Z2598 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3719,(R (R Z7183 u44 44) u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z727 15),(R Z5011 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z5959,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z3016 u106 106),(R Z6776 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨(R (R Z4016 u72 72) u102 102),(R (R Z7292 u82 82) u118 118),(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4370,Z7651,(R u1 Z41 1)⟩,⟨Z1081,(R Z5332 u103 103),Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z6199 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3324,(R Z6902 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z281,(R Z4600 u102 102),(R (R Z7788 u44 44) u116 116),Z281⟩,⟨Z1307,(R Z5532 u100 100),Z1307,Z1307⟩,⟨Z2384,(R Z6486 u118 118),Z2384,Z2384⟩,⟨Z3601,(R Z7052 u82 82),Z3601,Z3601⟩⟩,⟨⟨Z567,(R (R Z4867 u72 72) u100 100),Z567,Z567⟩,⟨Z1455,(R (R Z5717 u102 102) u103 103),Z1455,Z1455⟩,⟨(R u113 Z2745 113),Z6719,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3774,(R (R Z7224 u82 82) u116 116),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5041 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,Z6007,Z1736,Z1736⟩,⟨Z3071,(R Z6816 u118 118),Z3071,Z3071⟩,⟨(R Z4066 u76 76),Z7331,(R Z4066 u76 76),(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4436 u102 102),(R (R Z7692 u44 44) u94 94),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),Z5372,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2214 u44 44),Z6234,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3420,(R Z6935 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z374 u24 24),(R Z4668 u106 106),(R Z7836 u44 44),(R Z374 u24 24)⟩,⟨Z1364,(R Z5565 u103 103),Z1364,Z1364⟩,⟨(R u113 Z2525 113),(R Z6559 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3642,Z7117,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z656 79),(R Z4941 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5759 u100 100) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2932 49),(R Z6737 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5104,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6050,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z3124,(R (R Z6834 u44 44) u94 94),Z3124,Z3124⟩,⟨(R Z4116 u76 76),(R Z7392 u116 116),(R Z4116 u76 76),(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4486 u106 106),(R (R (R Z7730 u94 94) u116 116) u118 118),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1248,Z5419,Z1248,Z1248⟩,⟨Z2316,Z6290,Z2316,Z2316⟩,⟨Z3467,Z6995,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z449 65),(R Z4757 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z5607,Z1397,Z1397⟩,⟨Z2541,(R Z6618 u116 116),Z2541,Z2541⟩,⟨Z3679,(R Z7158 u44 44),Z3679,Z3679⟩⟩,⟨⟨Z695,(R Z4978 u76 76),Z695,Z695⟩,⟨Z1525,(R (R Z5796 u102 102) u106 106),Z1525,Z1525⟩,⟨Z2987,(R Z6756 u82 82),Z2987,Z2987⟩,⟨(R Z3934 u100 100),(R (R Z7267 u44 44) u82 82),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5138 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z6102 u82 82),Z1894,Z1894⟩,⟨Z3196,Z6852,Z3196,Z3196⟩,⟨Z4254,(R Z7450 u116 116),Z4254,Z4254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4266,(R Z7484 u118 118),(R u1 Z4 1)⟩,⟨(R u20 Z974 20),Z5147,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1922 u102 102),Z6118,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3201,(R Z6858 u44 44),Z3201,Z3201⟩⟩,⟨⟨Z194,Z4510,(R Z7736 u44 44),Z194⟩,⟨Z1260,(R Z5436 u106 106),Z1260,Z1260⟩,⟨Z2328,Z6318,Z2328,Z2328⟩,⟨Z3496,Z7000,Z3496,Z3496⟩⟩,⟨⟨Z472,(R Z4784 u72 72),Z472,Z472⟩,⟨(R u20 Z1402 20),(R Z5636 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2547 49),(R Z6655 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3686,(R Z7166 u44 44),Z3686,Z3686⟩⟩,⟨⟨Z706,(R (R Z4984 u76 76) u106 106),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2992,(R (R Z6762 u82 82) u118 118),Z2992,Z2992⟩,⟨(R Z3990 u72 72),(R (R Z7280 u82 82) u116 116),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4326,(R Z7635 u94 94),(R u65 Z29 65)⟩,⟨Z1048,Z5313,Z1048,Z1048⟩,⟨Z2083,(R Z6170 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3247 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z247,(R (R Z4556 u100 100) u102 102),(R Z7763 u116 116),Z247⟩,⟨Z1296,Z5509,Z1296,Z1296⟩,⟨Z2358,(R Z6442 u118 118),Z2358,Z2358⟩,⟨Z3559,(R Z7040 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4839 u72 72) u100 100),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1433,(R Z5675 u102 102),Z1433,Z1433⟩,⟨(R u113 Z2636 113),Z6697,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3741,(R Z7190 u82 82),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5019 u76 76) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3037 63),(R Z6782 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4032 u72 72),Z7299,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4396 u106 106),Z7674,(R u65 Z62 65)⟩,⟨Z1086,(R Z5343 u102 102),Z1086,Z1086⟩,⟨Z2144,(R (R Z6214 u44 44) u82 82),Z2144,Z2144⟩,⟨Z3375,(R Z6909 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4624 u103 103) u106 106),(R Z7795 u116 116),(R (R Z297 u72 72) u102 102)⟩,⟨Z1330,(R (R Z5542 u100 100) u102 102),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6519 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3616,Z7067,Z3616,Z3616⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4875 u72 72) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1493,(R Z5724 u102 102),Z1493,Z1493⟩,⟨Z2773,Z6725,Z2773,Z2773⟩,⟨Z3816,(R Z7229 u82 82),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z759 15),(R Z5078 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6022 u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z3096 u44 44),Z6821,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4078 u76 76),(R (R Z7348 u44 44) u94 94),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R Z7701 u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z5380 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,Z6255,Z2229,Z2229⟩,⟨Z3437,Z6974,Z3437,Z3437⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4706,(R (R (R Z7846 u44 44) u116 116) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,Z5579,Z1375,Z1375⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3651,Z7129,Z3651,Z3651⟩⟩,⟨⟨Z676,(R Z4950 u76 76),Z676,Z676⟩,⟨Z1511,(R (R Z5766 u100 100) u103 103),Z1511,Z1511⟩,⟨(R u113 Z2952 113),Z6744,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3873,(R Z7251 u82 82),Z3873,Z3873⟩⟩,⟨⟨(R u20 Z875 20),Z5114,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,Z6067,Z1822,Z1822⟩,⟨(R u127 Z3152 127),Z6839,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4142,Z7415,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4276 u100 100),(R Z7567 u94 94),(R u1 Z12 1)⟩,⟨(R u20 Z984 20),(R Z5152 u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1932,Z6131,Z1932,Z1932⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z6869 u44 44),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4520 u102 102),(R Z7743 u44 44),(R u1 Z207 1)⟩,⟨Z1283,(R Z5455 u102 102),Z1283,Z1283⟩,⟨Z2341,(R Z6338 u116 116),Z2341,Z2341⟩,⟨Z3522,Z7012,Z3522,Z3522⟩⟩,⟨⟨Z481,(R (R Z4789 u72 72) u100 100),Z481,Z481⟩,⟨Z1406,(R Z5655 u103 103),Z1406,Z1406⟩,⟨(R u49 Z2551 49),(R Z6663 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3703,(R (R Z7170 u116 116) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4993 u76 76) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5822 u103 103) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3004,Z6767,Z3004,Z3004⟩,⟨(R Z4000 u72 72),(R (R (R Z7285 u44 44) u82 82) u118 118),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4336 u102 102),(R (R Z7641 u94 94) u118 118),(R u65 Z34 65)⟩,⟨Z1065,(R Z5320 u106 106),Z1065,Z1065⟩,⟨Z2105,(R Z6182 u82 82),Z2105,Z2105⟩,⟨(R (R u127 (R (R Z3263 u111 111) u119 119) 127) u128 128),Z6885,(R (R u127 (R (R Z3263 u111 111) u119 119) 127) u128 128),(R (R u127 (R (R Z3263 u111 111) u119 119) 127) u128 128)⟩⟩,⟨⟨Z263,(R Z4572 u100 100),(R Z7767 u116 116),Z263⟩,⟨Z1300,Z5519,Z1300,Z1300⟩,⟨Z2368,Z6454,Z2368,Z2368⟩,⟨Z3575,(R Z7044 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z531 15),(R Z4858 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5707,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2668 u56 56),(R Z6706 u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3749,(R (R Z7199 u82 82) u116 116),Z3749,Z3749⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5023 u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5986 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3050 127),(R Z6790 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4048 u72 72),(R Z7305 u118 118),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4415,(R Z7682 u116 116),(R u65 Z68 65)⟩,⟨Z1096,(R Z5354 u102 102),Z1096,Z1096⟩,⟨Z2154,(R (R Z6222 u82 82) u116 116),Z2154,Z2154⟩,⟨Z3394,(R (R Z6915 u82 82) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z308 15),(R Z4642 u103 103),(R (R Z7810 u44 44) u118 118),(R u15 Z308 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5550 u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R Z6527 u94 94) u118 118),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3620,(R Z7102 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z621 15),(R Z4910 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),(R Z5736 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2778,(R Z6729 u118 118),Z2778,Z2778⟩,⟨Z3842,(R (R Z7235 u82 82) u116 116),Z3842,Z3842⟩⟩,⟨⟨(R u15 Z764 15),Z5082,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1773,Z6030,Z1773,Z1773⟩,⟨Z3107,(R Z6826 u116 116),Z3107,Z3107⟩,⟨(R (R Z4088 u76 76) u102 102),Z7356,(R (R Z4088 u76 76) u102 102),(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z139,Z4470,(R (R Z7710 u94 94) u118 118),Z139⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5384 u102 102),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R Z2238 u111 111),(R Z6274 u44 44),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3455,(R Z6982 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4737 u72 72) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5591 u106 106),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z6591 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3663,(R Z7134 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z4966 u76 76),Z683,Z683⟩,⟨Z1515,(R Z5781 u100 100),Z1515,Z1515⟩,⟨(R u113 Z2958 113),(R Z6748 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3878,(R (R Z7255 u82 82) u118 118),Z3878,Z3878⟩⟩,⟨⟨(R u20 Z926 20),Z5125,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6083 u44 44),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z3165 127),Z6844,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4152 u100 100),(R Z7432 u118 118),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4290,(R Z7594 u116 116),(R u65 Z21 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5158 u102 102) u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1942,Z6147,Z1942,Z1942⟩,⟨(R u63 Z3233 63),Z6873,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4530,Z7747,(R u65 Z225 65)⟩,⟨Z1288,(R Z5471 u100 100),Z1288,Z1288⟩,⟨(R Z2345 u111 111),Z6402,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3536,(R (R Z7028 u44 44) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z485,(R (R Z4803 u72 72) u100 100),Z485,Z485⟩,⟨Z1410,Z5662,Z1410,Z1410⟩,⟨(R u49 Z2595 49),(R Z6675 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3715,(R (R Z7177 u82 82) u94 94),Z3715,Z3715⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5003 u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1628 u24 24),Z5895,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z3013,Z6771,Z3013,Z3013⟩,⟨(R (R Z4010 u72 72) u100 100),(R Z7289 u82 82),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4350,Z7648,(R u1 Z38 1)⟩,⟨Z1074,Z5329,Z1074,Z1074⟩,⟨(R Z2130 u106 106),(R Z6194 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3317,(R Z6899 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z271,(R (R Z4592 u102 102) u103 103),Z7783,Z271⟩,⟨Z1304,(R Z5525 u106 106),Z1304,Z1304⟩,⟨(R Z2372 u48 48),(R Z6475 u44 44),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3591,(R Z7049 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4862 u72 72) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z5712 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2719 49),(R Z6714 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3769,(R Z7219 u82 82),Z3769,Z3769⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5030 u76 76) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1723,Z5994,Z1723,Z1723⟩,⟨(R u127 Z3061 127),(R Z6813 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4060 u76 76),Z7324,(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R Z7686 u116 116),(R u1 Z92 1)⟩,⟨(R u88 Z1105 88),(R Z5363 u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2189,(R (R Z6227 u82 82) u118 118),Z2189,Z2189⟩,⟨Z3412,(R Z6929 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z340 79),(R Z4652 u106 106),Z7814,(R u79 Z340 79)⟩,⟨Z1350,(R Z5557 u102 102),Z1350,Z1350⟩,⟨(R u49 Z2514 49),(R Z6551 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3637,Z7108,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4914 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2920 49),Z6733,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3849,(R (R Z7240 u82 82) u94 94),Z3849,Z3849⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5094 u103 103),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R Z3120 u128 128),(R Z6830 u94 94),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4100 u76 76),(R Z7375 u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4478 u102 102),(R (R Z7726 u44 44) u94 94),(R u20 Z160 20)⟩,⟨Z1236,(R Z5395 u103 103),Z1236,Z1236⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6283 u116 116),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3463,(R Z6991 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5599 u102 102),Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R Z6610 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3670,Z7144,Z3670,Z3670⟩⟩,⟨⟨Z691,(R (R Z4970 u76 76) u102 102),Z691,Z691⟩,⟨Z1519,(R (R Z5791 u102 102) u103 103),Z1519,Z1519⟩,⟨Z2981,(R (R Z6753 u82 82) u94 94),Z2981,Z2981⟩,⟨Z3884,(R Z7261 u82 82),Z3884,Z3884⟩⟩,⟨⟨Z963,(R Z5131 u106 106),Z963,Z963⟩,⟨Z1886,(R Z6094 u118 118),Z1886,Z1886⟩,⟨Z3192,Z6848,Z3192,Z3192⟩,⟨(R Z4164 u106 106),(R Z7443 u94 94),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4314,(R Z7618 u44 44),(R u65 Z25 65)⟩,⟨Z1025,(R Z5164 u102 102),Z1025,Z1025⟩,⟨(R Z1948 u40 40),(R Z6159 u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z3238 63),(R Z6877 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4548,Z7758,(R u65 Z233 65)⟩,⟨Z1292,(R Z5488 u106 106),Z1292,Z1292⟩,⟨Z2354,(R Z6430 u44 44),Z2354,Z2354⟩,⟨Z3542,Z7033,Z3542,Z3542⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4824 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5670 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2609 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3733,(R Z7184 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),(R Z5962 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z3017 u106 106),(R Z6777 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨(R (R Z4018 u72 72) u103 103),Z7294,(R (R Z4018 u72 72) u103 103),(R (R Z4018 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4372,(R Z7657 u116 116),(R u1 Z42 1)⟩,⟨Z1082,(R Z5333 u106 106),Z1082,Z1082⟩,⟨Z2135,(R Z6202 u82 82),Z2135,Z2135⟩,⟨Z3325,(R Z6904 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z290,(R Z4604 u102 102),(R Z7790 u44 44),Z290⟩,⟨Z1308,(R Z5533 u102 102),Z1308,Z1308⟩,⟨(R u112 Z2390 112),Z6490,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3602,Z7058,Z3602,Z3602⟩⟩,⟨⟨Z579,(R (R (R Z4868 u72 72) u102 102) u103 103),Z579,Z579⟩,⟨Z1470,(R (R Z5718 u102 102) u106 106),Z1470,Z1470⟩,⟨(R (R Z2750 u118 118) u119 119),(R Z6720 u94 94),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩,⟨Z3794,(R (R Z7225 u82 82) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z749 79),Z5073,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1737,(R Z6011 u44 44),Z1737,Z1737⟩,⟨Z3073,Z6817,Z3073,Z3073⟩,⟨(R Z4068 u76 76),(R Z7332 u94 94),(R Z4068 u76 76),(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4438 u103 103),(R Z7693 u94 94),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R (R Z5373 u100 100) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2217,Z6242,Z2217,Z2217⟩,⟨Z3432,(R Z6944 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R Z375 u40 40),(R Z4672 u106 106),(R Z7837 u116 116),(R Z375 u40 40)⟩,⟨Z1366,(R Z5570 u106 106),Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R Z6562 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3644,(R (R Z7123 u44 44) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4942 u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R (R Z5760 u100 100) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2940 113),Z6738,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5105 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6054,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z3127 63),(R Z6835 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4126,Z7394,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4488 u106 106),(R (R Z7731 u94 94) u116 116),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1251,(R Z5421 u100 100),Z1251,Z1251⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨Z3488,(R Z6996 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4758 u72 72) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5608 u100 100) u102 102),Z1398,Z1398⟩,⟨(R u49 Z2542 49),(R Z6619 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3680,Z7159,Z3680,Z3680⟩⟩,⟨⟨Z696,(R Z4979 u76 76),Z696,Z696⟩,⟨Z1526,(R (R Z5797 u102 102) u106 106),Z1526,Z1526⟩,⟨Z2988,(R Z6758 u82 82),Z2988,Z2988⟩,⟨(R (R Z3976 u72 72) u76 76),(R Z7268 u82 82),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5139 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z6103 u82 82),Z1897,Z1897⟩,⟨Z3197,(R Z6853 u116 116),Z3197,Z3197⟩,⟨Z4256,(R Z7451 u118 118),Z4256,Z4256⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4270,(R (R Z7486 u116 116) u118 118),(R u1 Z5 1)⟩,⟨(R u20 Z978 20),(R (R Z5148 u100 100) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1929,Z6119,Z1929,Z1929⟩,⟨Z3209,Z6859,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z200 1),Z4512,Z7737,(R u1 Z200 1)⟩,⟨Z1262,(R Z5446 u103 103),Z1262,Z1262⟩,⟨Z2329,Z6326,Z2329,Z2329⟩,⟨Z3510,Z7003,Z3510,Z3510⟩⟩,⟨⟨Z475,(R Z4785 u72 72),Z475,Z475⟩,⟨(R u20 Z1403 20),(R Z5637 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2548 49),Z6658,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3688,(R Z7167 u116 116),Z3688,Z3688⟩⟩,⟨⟨Z708,(R Z4989 u76 76),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5816 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2995,(R Z6763 u82 82),Z2995,Z2995⟩,⟨(R Z3992 u72 72),(R (R Z7281 u82 82) u118 118),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4330 u100 100),(R Z7637 u94 94),(R u65 Z30 65)⟩,⟨Z1049,Z5314,Z1049,Z1049⟩,⟨Z2084,(R Z6171 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3253 127),(R Z6882 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z256,(R (R Z4560 u100 100) u103 103),(R Z7764 u118 118),Z256⟩,⟨Z1297,Z5510,Z1297,Z1297⟩,⟨Z2365,Z6446,Z2365,Z2365⟩,⟨Z3560,(R Z7041 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z512,(R Z4848 u72 72),Z512,Z512⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5678 u102 102),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2645 u116 116) u119 119),Z6698,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3742,(R (R Z7191 u82 82) u94 94),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5020 u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3042,Z6783,Z3042,Z3042⟩,⟨(R Z4042 u72 72),Z7301,(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4398,(R Z7675 u116 116),(R u65 Z63 65)⟩,⟨Z1093,(R Z5344 u103 103),Z1093,Z1093⟩,⟨Z2145,(R (R Z6215 u44 44) u82 82),Z2145,Z2145⟩,⟨Z3380,(R Z6911 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z298 u102 102),(R Z4628 u103 103),(R Z7803 u44 44),(R Z298 u102 102)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5543 u100 100) u103 103),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z6522 u94 94) u116 116),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3617,Z7095,Z3617,Z3617⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4888 u72 72) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1494 u94 94),(R (R Z5725 u103 103) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2775 u56 56),(R Z6726 u44 44),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3817,(R Z7230 u82 82),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z760 15),(R Z5079 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6023 u118 118),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z3097 u44 44),Z6823,(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z4080 u76 76),(R Z7349 u94 94),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4462,(R (R Z7702 u94 94) u116 116),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R Z5381 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2230,Z6258,Z2230,Z2230⟩,⟨Z3439,Z6978,Z3439,Z3439⟩⟩,⟨⟨Z406,Z4708,(R (R Z7849 u116 116) u118 118),Z406⟩,⟨Z1376,Z5586,Z1376,Z1376⟩,⟨(R u113 Z2531 113),(R Z6583 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3654,Z7131,Z3654,Z3654⟩⟩,⟨⟨Z677,(R (R Z4956 u76 76) u100 100),Z677,Z677⟩,⟨Z1512,(R (R Z5767 u100 100) u103 103),Z1512,Z1512⟩,⟨(R u113 Z2953 113),(R Z6745 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,(R (R Z7252 u44 44) u82 82),Z3874,Z3874⟩⟩,⟨⟨Z889,Z5115,Z889,Z889⟩,⟨Z1828,Z6070,Z1828,Z1828⟩,⟨(R u127 Z3153 127),Z6840,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4146,Z7417,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4278 u102 102),(R Z7587 u94 94),(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R Z5155 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1933,Z6135,Z1933,Z1933⟩,⟨(R (R (R Z3227 u94 94) u118 118) u128 128),Z6870,(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R (R Z3227 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4522 u103 103),Z7744,(R u1 Z213 1)⟩,⟨Z1285,(R Z5457 u106 106),Z1285,Z1285⟩,⟨(R Z2342 u111 111),(R Z6342 u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3524,(R Z7013 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z482,(R (R Z4790 u72 72) u102 102),Z482,Z482⟩,⟨Z1407,(R Z5656 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2575 113),(R Z6666 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3704,(R Z7171 u116 116),Z3704,Z3704⟩⟩,⟨⟨Z719,(R (R Z4995 u76 76) u106 106),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5823 u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3006,(R Z6768 u94 94),Z3006,Z3006⟩,⟨(R Z4002 u72 72),(R (R Z7286 u44 44) u82 82),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨Z35,(R Z4338 u103 103),(R Z7642 u94 94),Z35⟩,⟨Z1070,Z5325,Z1070,Z1070⟩,⟨Z2107,(R Z6186 u82 82),Z2107,Z2107⟩,⟨(R u63 Z3265 63),(R Z6890 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z267,(R Z4584 u100 100),(R Z7768 u118 118),Z267⟩,⟨Z1301,Z5521,Z1301,Z1301⟩,⟨(R Z2369 u48 48),Z6459,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3577,(R Z7045 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5708 u100 100) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2700,(R Z6707 u116 116),Z2700,Z2700⟩,⟨Z3756,(R (R Z7200 u82 82) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5027 u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5987 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3051 127),(R Z6791 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4050 u76 76),Z7306,(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4418,(R Z7683 u118 118),(R u65 Z70 65)⟩,⟨(R Z1097 u24 24),(R Z5356 u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2155,(R (R Z6223 u82 82) u116 116),Z2155,Z2155⟩,⟨Z3395,(R Z6916 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z309 15),(R Z4644 u103 103),(R Z7811 u44 44),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5551 u102 102) u103 103),Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z6535,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,(R Z7104 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4911 u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5737 u106 106),Z1499,Z1499⟩,⟨(R Z2779 u56 56),Z6730,(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3845,(R (R Z7236 u82 82) u118 118),Z3845,Z3845⟩⟩,⟨⟨(R u15 Z766 15),Z5086,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1786,Z6031,Z1786,Z1786⟩,⟨Z3113,(R Z6827 u118 118),Z3113,Z3113⟩,⟨(R (R Z4092 u76 76) u103 103),(R Z7360 u118 118),(R (R Z4092 u76 76) u103 103),(R (R Z4092 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨Z141,Z4472,(R (R Z7718 u44 44) u94 94),Z141⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5388 u102 102),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R Z2240 u111 111),Z6278,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3456,(R Z6988 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4740 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨(R u113 Z2535 113),(R Z6594 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3665,(R Z7135 u118 118),Z3665,Z3665⟩⟩,⟨⟨Z688,(R Z4967 u76 76),Z688,Z688⟩,⟨Z1516,(R Z5788 u100 100),Z1516,Z1516⟩,⟨Z2965,(R Z6749 u82 82),Z2965,Z2965⟩,⟨Z3879,(R Z7256 u82 82),Z3879,Z3879⟩⟩,⟨⟨Z934,Z5127,Z934,Z934⟩,⟨Z1871,Z6087,Z1871,Z1871⟩,⟨(R u127 Z3166 127),(R Z6845 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4156 u102 102),(R Z7436 u94 94),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R Z7602 u116 116),(R u65 Z22 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5159 u102 102),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1943,(R Z6151 u44 44),Z1943,Z1943⟩,⟨(R u63 Z3234 63),(R Z6874 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4534,(R Z7754 u44 44),(R u65 Z226 65)⟩,⟨Z1289,(R (R Z5474 u102 102) u106 106),Z1289,Z1289⟩,⟨(R Z2347 u111 111),Z6410,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3538,(R (R Z7029 u44 44) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z491,(R (R Z4806 u72 72) u106 106),Z491,Z491⟩,⟨(R u20 Z1411 20),(R (R Z5663 u100 100) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2596 49),(R (R Z6678 u44 44) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3716,(R Z7178 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5005 u76 76) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1629,(R Z5943 u116 116),Z1629,Z1629⟩,⟨(R Z3014 u106 106),(R Z6774 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨(R (R Z4012 u72 72) u100 100),(R (R (R Z7290 u82 82) u116 116) u118 118),(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4362,(R Z7649 u116 116),(R u1 Z39 1)⟩,⟨Z1075,(R Z5330 u100 100),Z1075,Z1075⟩,⟨(R Z2131 u106 106),(R Z6195 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3318,Z6900,Z3318,Z3318⟩⟩,⟨⟨Z272,(R (R Z4593 u102 102) u106 106),(R Z7785 u118 118),Z272⟩,⟨Z1305,Z5530,Z1305,Z1305⟩,⟨(R u112 Z2377 112),(R Z6482 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3593,(R (R Z7050 u82 82) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4863 u72 72) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1453,(R Z5715 u100 100),Z1453,Z1453⟩,⟨(R u113 Z2743 113),Z6715,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3771,(R (R Z7222 u44 44) u82 82),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5035 u76 76) u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R u127 Z3062 127),Z6814,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4062 u76 76),Z7328,(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4430 u100 100),(R Z7688 u94 94),(R u1 Z100 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5364 u102 102),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2204,(R Z6230 u82 82),Z2204,Z2204⟩,⟨Z3417,(R Z6930 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z343 79),(R Z4654 u106 106),(R (R Z7815 u116 116) u118 118),(R u79 Z343 79)⟩,⟨Z1355,(R Z5558 u102 102),Z1355,Z1355⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3639,Z7114,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z647 79),(R Z4920 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5755 u100 100) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2921 49),Z6735,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3854,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,Z6039,Z1791,Z1791⟩,⟨(R (R Z3122 u116 116) u128 128),(R Z6831 u94 94),(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩,⟨(R Z4104 u76 76),Z7387,(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4480 u102 102),(R (R Z7727 u94 94) u116 116),(R u20 Z161 20)⟩,⟨Z1239,(R Z5402 u106 106),Z1239,Z1239⟩,⟨Z2295,(R Z6286 u118 118),Z2295,Z2295⟩,⟨Z3464,Z6992,Z3464,Z3464⟩⟩,⟨⟨(R u65 Z446 65),(R Z4752 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5601 u106 106),Z1395,Z1395⟩,⟨(R u113 Z2539 113),(R Z6611 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3672,Z7148,Z3672,Z3672⟩⟩,⟨⟨Z693,(R (R Z4972 u76 76) u106 106),Z693,Z693⟩,⟨Z1520,(R (R Z5794 u102 102) u103 103),Z1520,Z1520⟩,⟨Z2984,(R Z6754 u82 82),Z2984,Z2984⟩,⟨Z3885,(R (R Z7262 u82 82) u116 116),Z3885,Z3885⟩⟩,⟨⟨(R Z964 u84 84),Z5136,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1892,(R Z6095 u118 118),Z1892,Z1892⟩,⟨Z3194,Z6850,Z3194,Z3194⟩,⟨Z4170,Z7444,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4318,Z7629,(R u65 Z26 65)⟩,⟨Z1044,(R Z5166 u103 103),Z1044,Z1044⟩,⟨Z1989,(R Z6162 u118 118),Z1989,Z1989⟩,⟨(R u63 Z3239 63),(R Z6878 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4550,(R (R Z7760 u44 44) u116 116),(R u65 Z237 65)⟩,⟨Z1293,(R Z5489 u106 106),Z1293,Z1293⟩,⟨Z2355,Z6434,Z2355,Z2355⟩,⟨Z3543,(R (R Z7034 u116 116) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4825 u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1421,(R Z5671 u100 100),Z1421,Z1421⟩,⟨(R u49 Z2610 49),(R Z6685 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3735,(R (R Z7185 u82 82) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5013 u76 76) u100 100) u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5963 u82 82),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z3018,Z6778,Z3018,Z3018⟩,⟨(R (R Z4020 u72 72) u103 103),Z7295,(R (R Z4020 u72 72) u103 103),(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4374,(R Z7658 u118 118),(R u1 Z43 1)⟩,⟨Z1083,Z5338,Z1083,Z1083⟩,⟨Z2141,(R Z6203 u82 82),Z2141,Z2141⟩,⟨Z3326,(R Z6905 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z294 u72 72),(R Z4616 u102 102),(R Z7791 u116 116),(R Z294 u72 72)⟩,⟨Z1317,(R Z5535 u106 106),Z1317,Z1317⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6495 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3613,Z7062,Z3613,Z3613⟩⟩,⟨⟨Z586,(R (R (R Z4869 u72 72) u102 102) u106 106),Z586,Z586⟩,⟨Z1471,(R Z5719 u102 102),Z1471,Z1471⟩,⟨Z2761,Z6721,Z2761,Z2761⟩,⟨Z3810,(R Z7226 u82 82),Z3810,Z3810⟩⟩,⟨⟨(R u79 Z751 79),Z5074,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6015,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z3086,(R Z6818 u94 94),Z3086,Z3086⟩,⟨(R Z4070 u76 76),Z7339,(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4440 u103 103),(R (R Z7694 u94 94) u116 116),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z5374 u100 100) u103 103),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2218,Z6246,Z2218,Z2218⟩,⟨Z3433,Z6945,Z3433,Z3433⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4674,Z7839,(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R Z5571 u106 106),Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R Z6563 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3645,(R (R Z7125 u94 94) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4943 u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R (R (R Z5761 u100 100) u103 103) u106 106),Z1508,Z1508⟩,⟨(R u113 Z2943 113),Z6739,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3863,(R (R Z7247 u82 82) u94 94),Z3863,Z3863⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6058 u94 94),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z3128 63),(R (R Z6836 u94 94) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4130,(R (R Z7395 u116 116) u118 118),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4490,(R (R Z7732 u94 94) u118 118),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1254,(R Z5422 u102 102),Z1254,Z1254⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4759 u72 72) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1399 20),(R Z5611 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2544 49),(R Z6622 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3682,(R Z7160 u116 116),Z3682,Z3682⟩⟩,⟨⟨Z697,(R Z4980 u76 76),Z697,Z697⟩,⟨Z1553,(R (R Z5800 u102 102) u106 106),Z1553,Z1553⟩,⟨Z2989,(R (R Z6759 u44 44) u82 82),Z2989,Z2989⟩,⟨(R Z3978 u72 72),(R (R Z7269 u82 82) u116 116),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩,⟨⟨Z969,(R Z5140 u103 103),Z969,Z969⟩,⟨(R (R Z1918 u102 102) u103 103),Z6106,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z3198,(R Z6854 u118 118),Z3198,Z3198⟩,⟨Z4258,(R Z7458 u116 116),Z4258,Z4258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4272,(R Z7487 u116 116),(R u1 Z8 1)⟩,⟨(R u20 Z979 20),(R (R Z5149 u100 100) u103 103),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1930,(R Z6127 u94 94),Z1930,Z1930⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z6860 u116 116),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4516 u100 100),(R Z7739 u118 118),(R u1 Z201 1)⟩,⟨Z1264,(R Z5447 u106 106),Z1264,Z1264⟩,⟨Z2330,(R Z6330 u44 44),Z2330,Z2330⟩,⟨Z3517,(R Z7006 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z478,(R Z4786 u72 72),Z478,Z478⟩,⟨Z1404,(R Z5653 u100 100),Z1404,Z1404⟩,⟨(R u49 Z2549 49),Z6659,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3697,(R Z7168 u118 118),Z3697,Z3697⟩⟩,⟨⟨Z712,(R Z4991 u76 76),Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5817 u103 103) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2998,Z6764,Z2998,Z2998⟩,⟨(R Z3994 u72 72),(R Z7282 u82 82),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4332 u100 100),(R Z7639 u94 94),(R u65 Z31 65)⟩,⟨Z1051,(R Z5317 u100 100),Z1051,Z1051⟩,⟨Z2096,(R Z6174 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3256 127),(R Z6883 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z261,(R (R Z4564 u100 100) u106 106),Z7765,Z261⟩,⟨Z1298,(R Z5512 u102 102),Z1298,Z1298⟩,⟨Z2366,(R Z6450 u94 94),Z2366,Z2366⟩,⟨Z3561,(R (R Z7042 u82 82) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4849 u72 72) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1442 u84 84),(R Z5679 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u20 Z2656 20),(R (R Z6702 u116 116) u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3745,(R Z7196 u82 82),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5021 u76 76) u102 102) u103 103),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5979,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3045 127),Z6784,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4044 u72 72),Z7303,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4402,(R (R Z7679 u44 44) u116 116),(R u65 Z65 65)⟩,⟨Z1094,Z5350,Z1094,Z1094⟩,⟨Z2146,(R Z6218 u82 82),Z2146,Z2146⟩,⟨Z3392,(R (R Z6912 u44 44) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4630 u103 103),Z7804,(R (R Z299 u72 72) u102 102)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5544 u100 100) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z6523 u94 94) u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3618,(R Z7096 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R Z591 u44 44),(R Z4905 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1495 u94 94),(R Z5726 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2776 u56 56),Z6727,(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3823,(R (R Z7233 u44 44) u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z761 15),(R Z5080 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨Z3100,(R Z6824 u44 44),Z3100,Z3100⟩,⟨(R (R Z4084 u76 76) u100 100),(R (R Z7350 u94 94) u116 116),(R (R Z4084 u76 76) u100 100),(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4464,(R Z7708 u94 94),(R u65 Z129 65)⟩,⟨(R Z1181 u119 119),(R (R Z5382 u102 102) u103 103),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2231,Z6262,Z2231,Z2231⟩,⟨Z3451,(R Z6979 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4733 u72 72) u76 76),(R Z7850 u116 116),(R u1 Z414 1)⟩,⟨Z1377,Z5587,Z1377,Z1377⟩,⟨(R u113 Z2532 113),Z6587,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3660,(R Z7132 u44 44),Z3660,Z3660⟩⟩,⟨⟨Z679,(R (R Z4957 u76 76) u102 102),Z679,Z679⟩,⟨Z1513,(R (R Z5769 u100 100) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2955 113),(R Z6746 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,(R Z7253 u82 82),Z3875,Z3875⟩⟩,⟨⟨Z917,Z5116,Z917,Z917⟩,⟨Z1834,Z6071,Z1834,Z1834⟩,⟨(R u127 Z3154 127),Z6842,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4147,Z7419,Z4147,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4280 u102 102),Z7588,(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R Z5156 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1934,Z6138,Z1934,Z1934⟩,⟨(R (R (R Z3229 u94 94) u118 118) u128 128),(R Z6871 u116 116),(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R (R Z3229 u94 94) u118 118) u128 128)⟩⟩,⟨⟨Z218,(R Z4524 u103 103),(R Z7745 u116 116),Z218⟩,⟨Z1286,(R (R Z5465 u100 100) u103 103),Z1286,Z1286⟩,⟨(R Z2343 u111 111),(R Z6343 u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3528,(R Z7014 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z483,(R (R Z4791 u72 72) u103 103),Z483,Z483⟩,⟨(R u20 Z1408 20),Z5657,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6667 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3706,(R Z7173 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R Z720 u94 94),(R Z5001 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1606,(R Z5827 u103 103),Z1606,Z1606⟩,⟨Z3009,Z6769,Z3009,Z3009⟩,⟨(R Z4006 u72 72),(R (R Z7287 u82 82) u116 116),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4340 u103 103),Z7643,(R u1 Z36 1)⟩,⟨Z1071,Z5327,Z1071,Z1071⟩,⟨Z2108,(R Z6187 u82 82),Z2108,Z2108⟩,⟨(R u63 Z3268 63),Z6897,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z269,(R Z4586 u100 100),Z7770,Z269⟩,⟨Z1302,(R Z5522 u100 100),Z1302,Z1302⟩,⟨(R Z2370 u48 48),Z6462,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3578,(R Z7047 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5709 u100 100) u103 103),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2706 49),(R Z6710 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3763,(R (R Z7216 u82 82) u94 94),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5028 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3056 127),Z6808,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4052 u76 76),Z7320,(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4422,Z7684,Z88⟩,⟨(R Z1098 u24 24),Z5361,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2156,(R (R Z6225 u82 82) u118 118),Z2156,Z2156⟩,⟨Z3397,Z6917,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z314 15),(R Z4646 u103 103),(R Z7812 u116 116),(R u15 Z314 15)⟩,⟨Z1343,(R (R Z5552 u102 102) u106 106),Z1343,Z1343⟩,⟨(R u49 Z2510 49),Z6539,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,Z7106,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4912 u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,Z5752,Z1501,Z1501⟩,⟨(R u63 Z2826 63),(R Z6731 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3847,(R Z7237 u82 82),Z3847,Z3847⟩⟩,⟨⟨(R u79 Z787 79),Z5091,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,(R Z6034 u82 82),Z1787,Z1787⟩,⟨(R (R Z3118 u116 116) u128 128),Z6828,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R (R Z4096 u76 76) u106 106),Z7361,(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4474 u100 100),(R (R Z7720 u94 94) u116 116),(R u20 Z158 20)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5389 u102 102),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R Z2241 u111 111),Z6279,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3458,(R (R Z6989 u94 94) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4741 u72 72) u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5597,Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R Z6595 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3666,Z7136,Z3666,Z3666⟩⟩,⟨⟨Z689,(R Z4968 u76 76),Z689,Z689⟩,⟨Z1517,(R (R (R Z5789 u102 102) u103 103) u106 106),Z1517,Z1517⟩,⟨Z2977,(R Z6751 u82 82),Z2977,Z2977⟩,⟨Z3880,(R Z7259 u82 82),Z3880,Z3880⟩⟩,⟨⟨Z935,(R Z5128 u100 100),Z935,Z935⟩,⟨Z1873,(R Z6090 u116 116),Z1873,Z1873⟩,⟨Z3175,(R Z6846 u118 118),Z3175,Z3175⟩,⟨(R Z4160 u103 103),(R (R Z7441 u94 94) u116 116),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,Z7604,(R u65 Z23 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5160 u102 102),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1944,Z6155,Z1944,Z1944⟩,⟨(R u63 Z3235 63),(R (R Z6875 u44 44) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4536,Z7755,(R u65 Z227 65)⟩,⟨Z1290,(R Z5479 u102 102),Z1290,Z1290⟩,⟨Z2348,Z6411,Z2348,Z2348⟩,⟨Z3539,(R Z7031 u116 116),Z3539,Z3539⟩⟩,⟨⟨Z502,(R (R Z4816 u72 72) u100 100),Z502,Z502⟩,⟨(R u20 Z1412 20),(R (R Z5665 u100 100) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2597 49),(R (R Z6679 u44 44) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3718,(R Z7180 u82 82),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z726 15),(R Z5010 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z5955,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z3015 u106 106),Z6775,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨(R (R Z4014 u72 72) u102 102),(R (R Z7291 u82 82) u116 116),(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4366,(R Z7650 u118 118),(R u1 Z40 1)⟩,⟨Z1076,(R Z5331 u102 102),Z1076,Z1076⟩,⟨(R Z2133 u106 106),(R Z6198 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3320,(R Z6901 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z273,(R (R Z4596 u102 102) u106 106),Z7786,Z273⟩,⟨Z1306,Z5531,Z1306,Z1306⟩,⟨(R u112 Z2378 112),(R Z6483 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3598,(R (R Z7051 u82 82) u118 118),Z3598,Z3598⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4866 u72 72) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1454,(R Z5716 u100 100),Z1454,Z1454⟩,⟨(R u113 Z2744 113),Z6716,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3773,(R Z7223 u82 82),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5040 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z5999,Z1735,Z1735⟩,⟨(R u127 Z3063 127),(R Z6815 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4064 u76 76),(R Z7330 u118 118),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4432 u100 100),(R Z7689 u94 94),(R u1 Z104 1)⟩,⟨Z1129,Z5371,Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z6231 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3418,Z6934,Z3418,Z3418⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4656 u106 106),(R Z7817 u118 118),(R (R Z349 u72 72) u103 103)⟩,⟨Z1363,(R Z5564 u103 103),Z1363,Z1363⟩,⟨(R u49 Z2524 49),(R Z6558 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,(R Z7115 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z648 79),(R Z4938 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z5756 u100 100) u102 102),Z1505,Z1505⟩,⟨(R u49 Z2926 49),Z6736,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3855,(R (R Z7244 u82 82) u94 94),Z3855,Z3855⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5103,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1811,Z6042,Z1811,Z1811⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6833 u94 94),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R Z4114 u76 76),(R (R Z7389 u44 44) u116 116),(R Z4114 u76 76),(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4482 u103 103),(R (R Z7728 u94 94) u118 118),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1242,Z5417,Z1242,Z1242⟩,⟨Z2300,(R Z6287 u118 118),Z2300,Z2300⟩,⟨Z3465,Z6993,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z447 65),(R Z4756 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1396 20),Z5606,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2540 113),Z6615,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3675,(R Z7150 u118 118),Z3675,Z3675⟩⟩,⟨⟨Z694,(R Z4977 u76 76),Z694,Z694⟩,⟨Z1521,(R (R Z5795 u102 102) u103 103),Z1521,Z1521⟩,⟨Z2986,(R Z6755 u82 82),Z2986,Z2986⟩,⟨Z3886,(R Z7264 u82 82),Z3886,Z3886⟩⟩,⟨⟨(R Z965 u84 84),Z5137,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1893,Z6098,Z1893,Z1893⟩,⟨Z3195,(R Z6851 u44 44),Z3195,Z3195⟩,⟨Z4184,Z7449,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,(R Z7631 u116 116),(R u65 Z27 65)⟩,⟨Z1045,(R Z5177 u106 106),Z1045,Z1045⟩,⟨(R Z2001 u40 40),(R Z6163 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3241 63),(R Z6879 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4552,(R (R Z7761 u44 44) u118 118),(R u65 Z238 65)⟩,⟨Z1294,(R Z5492 u106 106),Z1294,Z1294⟩,⟨Z2356,Z6435,Z2356,Z2356⟩,⟨Z3553,(R Z7035 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4829 u72 72) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1424,(R (R Z5673 u102 102) u106 106),Z1424,Z1424⟩,⟨(R u113 Z2634 113),(R Z6691 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3738,(R (R Z7186 u82 82) u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z5966,Z1659,Z1659⟩,⟨(R u63 Z3024 63),Z6780,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4024 u72 72) u106 106),(R Z7296 u94 94),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4384 u100 100),Z7663,(R u1 Z44 1)⟩,⟨Z1084,Z5339,Z1084,Z1084⟩,⟨Z2142,(R Z6210 u82 82),Z2142,Z2142⟩,⟨Z3327,(R (R Z6906 u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4618 u102 102),Z7793,(R (R Z295 u72 72) u102 102)⟩,⟨Z1318,Z5540,Z1318,Z1318⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6503 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3614,Z7064,Z3614,Z3614⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4870 u72 72) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R Z5720 u102 102),Z1491,Z1491⟩,⟨Z2762,Z6722,Z2762,Z2762⟩,⟨Z3813,(R (R Z7227 u82 82) u94 94),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z752 79),Z5075,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6018 u116 116),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z3094 u44 44),Z6819,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4072 u76 76),(R Z7340 u116 116),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4444 u106 106),(R (R Z7695 u94 94) u118 118),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R (R Z5375 u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2219,(R Z6250 u94 94),Z2219,Z2219⟩,⟨Z3434,(R Z6971 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4676,(R Z7841 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z5575,Z1370,Z1370⟩,⟨(R u113 Z2528 113),Z6566,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3647,(R Z7127 u94 94),Z3647,Z3647⟩⟩,⟨⟨Z669,(R (R Z4944 u76 76) u103 103),Z669,Z669⟩,⟨Z1509,(R (R Z5762 u100 100) u103 103),Z1509,Z1509⟩,⟨(R u113 Z2946 113),Z6742,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,(R Z7248 u82 82),Z3864,Z3864⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5108 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z6062,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z3140 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4134,(R Z7396 u116 116),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z4494,Z7733,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1256,(R Z5424 u106 106),Z1256,Z1256⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3493,(R Z6998 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z459,(R Z4766 u72 72),Z459,Z459⟩,⟨Z1400,(R (R Z5618 u102 102) u106 106),Z1400,Z1400⟩,⟨(R u49 Z2545 49),(R Z6623 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3683,Z7162,Z3683,Z3683⟩⟩,⟨⟨Z702,(R (R Z4981 u76 76) u100 100),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5801 u102 102) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2990,(R Z6760 u82 82),Z2990,Z2990⟩,⟨(R Z3980 u72 72),(R (R Z7270 u82 82) u118 118),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩,⟨⟨(R u20 Z972 20),(R Z5141 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6107,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3199,Z6855,Z3199,Z3199⟩,⟨Z4262,(R Z7465 u116 116),Z4262,Z4262⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24086 ok24086)
