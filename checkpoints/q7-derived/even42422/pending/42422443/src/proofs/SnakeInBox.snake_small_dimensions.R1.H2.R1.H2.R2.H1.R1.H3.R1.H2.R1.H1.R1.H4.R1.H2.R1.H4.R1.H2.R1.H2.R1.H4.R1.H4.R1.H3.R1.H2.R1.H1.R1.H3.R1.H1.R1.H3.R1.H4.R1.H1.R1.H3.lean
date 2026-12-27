import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s12608 : Store4 := (node (node (node (node (node (lf 155653) (lf 103916399648923) (lf 3260781) (lf 74774039298056)) (node (lf 14026940553) (lf 1712209) (lf 7600833269868454576168) (lf 828755793682972708)) (node (lf 319523) (lf 7584161833) (lf 113256140750900) (lf 846770192460939306)) (node (lf 12684992683) (lf 2105595) (lf 122609505894480) (lf 936852083834486844))) (node (node (lf 11208302727) (lf 139100906021021) (lf 3391869) (lf 6174408724)) (node (lf 1499287) (lf 7583965201) (lf 100066832859176) (lf 846774590507466788)) (node (lf 100066833784966) (lf 1974385) (lf 786518) (lf 846777889042399280)) (node (lf 62125695688749) (lf 8657969249) (lf 74774575480840) (lf 108859436630086))) (node (node (lf 1171595) (lf 5839118407) (lf 79171280076816) (lf 891816085010481172)) (node (lf 12550627475) (lf 137453853434058) (lf 981879282806980652) (lf 103361072824356)) (node (lf 31338833158153) (lf 8121147507) (lf 105012488110088) (lf 6980075568)) (node (lf 33538661834789) (lf 3359023) (lf 747672312182259720) (lf 114356189364304))) (node (node (lf 1171471) (lf 6241787979) (lf 95667980976156) (lf 114356457701396)) (node (lf 1319067) (lf 778327) (lf 100067235512366) (lf 6174687268)) (node (lf 102816082649227) (lf 16846119099) (lf 105014501474342) (lf 909828287583830072)) (node (lf 93696104730989123407855638) (lf 3490127) (lf 846751503984590856) (lf 93696104730989123407855638)))) (node (node (node (lf 1138823) (lf 9224227824150620029098) (lf 3506545) (lf 101158828146708)) (node (lf 3422724115) (lf 7583965263) (lf 8855211866882985787432) (lf 93464662720548)) (node (lf 10773132750418941878306) (lf 7181262891) (lf 1135026961187029044) (lf 801734199945347114)) (node (lf 91277957943850287122169870) (lf 2105535) (lf 14966161500) (lf 103361073086524))) (node (node (lf 11208417415) (lf 138551150198940) (lf 3539327) (lf 891810587452260372)) (node (lf 1515671) (lf 14027440272) (lf 119858042454056) (lf 97864319909924)) (node (lf 31338833174565) (lf 111225898279995991999184976) (lf 138553095848026) (lf 101162317971504)) (node (lf 26941055115281) (lf 3457297) (lf 801715503818375176) (lf 936859780952752202))) (node (node (lf 11476787339) (lf 13826056326) (lf 113259361976336) (lf 103360267517972)) (node (lf 14698373275) (lf 6510321755) (lf 100067101294636) (lf 108858899480612)) (node (lf 57728186064937) (lf 2023606) (lf 12818546708) (lf 891810590539431986)) (node (lf 64324987412517) (lf 3359031) (lf 828737101985349640) (lf 114356994768976))) (node (node (lf 9731956875) (lf 182526178721872) (lf 85768349843484) (lf 6980075540)) (node (lf 1269911) (lf 12987084341976450695248) (lf 131953073193006) (lf 7785381924)) (node (lf 102266259726474) (lf 68727329235005) (lf 12818464816) (lf 936849885348102200)) (node (lf 9076653869361651925142) (lf 3490135) (lf 909801898767892488) (lf 9076653869361651925142)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 3342709) (lf 114354578292756)) (node (lf 97866870866067) (lf 794705) (lf 95668786282536) (lf 97859890708516)) (node (lf 1368103) (lf 13429788193594314407980) (lf 12214599734) (lf 936842187156095018)) (node (lf 131403384971407) (lf 1958111) (lf 801715503818244104) (lf 103361878523964))) (node (node (lf 9740061023700435124228) (lf 516151) (lf 756683905725431824) (lf 846777889042399252)) (node (lf 101165808402568) (lf 16107839632) (lf 138549740404776) (lf 101161244229668)) (node (lf 26940786663433) (lf 17181843664) (lf 16107110512) (lf 108857825738800)) (node (lf 11216124826914660876304) (lf 3178789) (lf 936823494652755976) (lf 111057654480970))) (node (node (lf 10537279627) (lf 7047012361) (lf 927820694518611984) (lf 108858631045140)) (node (lf 10478164998020239958042) (lf 6241869853) (lf 119858310889516) (lf 111056849027108)) (node (lf 11342758024) (lf 13872528070710259417144) (lf 12818186276) (lf 936846586813218866)) (node (lf 64325524332597) (lf 3391803) (lf 74774038839304) (lf 7248609362))) (node (node (lf 11745222795) (lf 131405666967755) (lf 113260167282716) (lf 7785480212)) (node (lf 1564815) (lf 12987084341976450596896) (lf 100062001020980) (lf 828753594659766310)) (node (lf 59926672416811) (lf 17181942010) (lf 12818743344) (lf 101162318364728)) (node (lf 31339772813353) (lf 3375457) (lf 936823496263729160) (lf 31339772813353)))) (node (node (node (lf 4764803079) (lf 68723570810925) (lf 3449251) (lf 7784923156)) (node (lf 1243022086335799300) (lf 6510223377) (lf 981877083783725096) (lf 6174408740)) (node (lf 100617059360903) (lf 16175194319) (lf 13825212494) (lf 93465736871978)) (node (lf 1071961176664260750) (lf 8658067577) (lf 936823494652624904) (lf 108858631143494))) (node (node (lf 11342585993) (lf 1564847) (lf 7600833256674315042832) (lf 101161244229652)) (node (lf 10537361555) (lf 1794139) (lf 1080956277599633448) (lf 891816085010481188)) (node (lf 57727112241161) (lf 68727597867061) (lf 860280996443275272) (lf 114356457701424)) (node (lf 12483739827) (lf 3309861) (lf 74774575611912) (lf 114355383976016))) (node (node (lf 10470162570) (lf 6107521035) (lf 8043537106642709839900) (lf 111058459639828)) (node (lf 103364831715482) (lf 68725987057693) (lf 138550008840236) (lf 114355383959588)) (node (lf 90068884478223274941366282) (lf 8389615675) (lf 105014500917286) (lf 846777891189915704)) (node (lf 33538661720085) (lf 3359055) (lf 828737106011947016) (lf 7785513052))) (node (node (lf 10035389081661512728584) (lf 113813078204559) (lf 10469965852) (lf 846767993437601828)) (node (lf 1319069) (lf 7047274535) (lf 786484) (lf 846767996390572070)) (node (lf 33538393350181) (lf 17181941948) (lf 108864469827654) (lf 909830484325384252)) (node (lf 12416630952) (lf 3490145) (lf 74774039117832) (lf 12416630952))))) (node (node (node (node (lf 155655) (lf 103916399583387) (lf 3285391) (lf 74774576201736)) (node (lf 14027071633) (lf 663631) (lf 774711500656181288) (lf 846770192460890148)) (node (lf 352291) (lf 8121032745) (lf 1080977167783411764) (lf 936842186350526506)) (node (lf 12617883818) (lf 2105591) (lf 122609506025552) (lf 936852084371357756))) (node (node (lf 13355786375) (lf 139100905906333) (lf 3416479) (lf 6979715092)) (node (lf 12282159251) (lf 62128917192721) (lf 102265856147496) (lf 891810587452260388)) (node (lf 100067236438150) (lf 62129722695729) (lf 16107044950) (lf 891813885987192880)) (node (lf 26941189333009) (lf 17249050865) (lf 747672307484622856) (lf 108859436662854))) (node (node (lf 1269899) (lf 6912860231) (lf 1080943082922737680) (lf 909830483788398612)) (node (lf 14698111123) (lf 122060489179290) (lf 94564442865708) (lf 103361341259812)) (node (lf 57728185999397) (lf 8121147479) (lf 105012488142856) (lf 7248609328)) (node (lf 33538661834773) (lf 3408175) (lf 765686706665242632) (lf 114356457799760))) (node (node (lf 3154255887) (lf 7315529803) (lf 10469408796) (lf 114356994572308)) (node (lf 1319063) (lf 778319) (lf 113261375242286) (lf 7248429092)) (node (lf 837765199746654346) (lf 2072701) (lf 105014769352746) (lf 936849883737489464)) (node (lf 93696104730989123407757334) (lf 3162451) (lf 891787500258377736) (lf 93696104730989123407757334)))) (node (node (node (lf 1204359) (lf 9224227824150620029082) (lf 3178869) (lf 103358119837716)) (node (lf 5570207763) (lf 5436465169) (lf 774711502937882664) (lf 93465468026916)) (node (lf 10773096719422698307588) (lf 8389533805) (lf 131948912312372) (lf 846770195682263082)) (node (lf 91277957943849737030778894) (lf 2056431) (lf 12818677864) (lf 103361341521980))) (node (node (lf 13355901063) (lf 1135011022429847708) (lf 11543085091) (lf 936846584397053972)) (node (lf 1319049) (lf 131955422773392) (lf 11275075624) (lf 846777889042399268)) (node (lf 22542605918217) (lf 111225898279995991730552880) (lf 16107044960) (lf 101162854842416)) (node (lf 62125695672361) (lf 3277077) (lf 828737101985251336) (lf 111056849092682))) (node (node (lf 11476885643) (lf 13826056326) (lf 9664462864) (lf 103361072824340)) (node (lf 8043618171440365453450) (lf 68725987057755) (lf 102266124582956) (lf 108859436351524)) (node (lf 57727649128457) (lf 66528306077753) (lf 12818645012) (lf 909824989048946738)) (node (lf 64324987412501) (lf 3424567) (lf 936823494652854280) (lf 114356994801744))) (node (node (lf 9731956871) (lf 100949364644900102929465358) (lf 1134992876326256668) (lf 7248510996)) (node (lf 1269903) (lf 12986944728738600452128) (lf 11677925422) (lf 7248609316)) (node (lf 1417261) (lf 68726792364093) (lf 12818546736) (lf 101161244442680)) (node (lf 9076653869361651826838) (lf 3359067) (lf 909801899304763400) (lf 9076653869361651826838)))) (node (node (node (lf 2483101701) (lf 33539064504349) (lf 3252619) (lf 6174310420)) (node (lf 1243022086335799314) (lf 925777) (lf 837761893560385576) (lf 101158828245028)) (node (lf 88859811084653856798556166) (lf 1957999) (lf 131953610063926) (lf 936842187961401386)) (node (lf 131403384938639) (lf 1958079) (lf 828737101985120264) (lf 909835983628353606))) (node (node (lf 9731907719) (lf 516143) (lf 92368640737296) (lf 891813885987192852)) (node (lf 1269787) (lf 12470512451469747699730) (lf 981877084186689576) (lf 101162049536036)) (node (lf 57727649128487) (lf 7852679251) (lf 138554572243056) (lf 111056177938480)) (node (lf 1466419) (lf 3195173) (lf 74772964999176) (lf 111058459787338))) (node (node (lf 11611021451) (lf 7047094281) (lf 8855364976076177129488) (lf 108859436351508)) (node (lf 10478164998020239958036) (lf 68725718605853) (lf 11543511084) (lf 111057654333476)) (node (lf 12349415560) (lf 13872528070710125199416) (lf 105015708942372) (lf 97864320254002)) (node (lf 31339638464533) (lf 3350935) (lf 801715508247674888) (lf 7785513042))) (node (node (lf 11745222791) (lf 114912858300559) (lf 10469687324) (lf 7785512980)) (node (lf 8191210140627507527822) (lf 942187) (lf 13825065012) (lf 91266444820518)) (node (lf 33538124898341) (lf 140754468946108) (lf 105015306584114) (lf 101162855235640)) (node (lf 66524279136309) (lf 3408225) (lf 936823496532164616) (lf 66524279136309)))) (node (node (node (lf 4765048839) (lf 68723570810909) (lf 3506553) (lf 97859890708500)) (node (lf 5838921751) (lf 7583965201) (lf 92365419610152) (lf 6979715108)) (node (lf 819750800968704134) (lf 16175194287) (lf 131955220676686) (lf 93465736970282)) (node (lf 1071961176664227982) (lf 8658067553) (lf 74772964868104) (lf 108858899578950))) (node (node (lf 92368641532038) (lf 581699) (lf 95667175669776) (lf 101162049536020)) (node (lf 10537361547) (lf 51133398278219) (lf 9298239969427482083368) (lf 909830483788398628)) (node (lf 31339370061861) (lf 1675405039932162100) (lf 105012487651336) (lf 114356994572336)) (node (lf 12215279762) (lf 3326245) (lf 747672308155727880) (lf 114356189282384))) (node (node (lf 11543904394) (lf 119860593516682) (lf 756690505747988508) (lf 114354712870932)) (node (lf 270359) (lf 8389369885) (lf 927836087681400876) (lf 114356189265956)) (node (lf 90068884532266470469812234) (lf 8255135803) (lf 860285396503117862) (lf 846777892263657528)) (node (lf 64325524299813) (lf 3408207) (lf 7453331357280361742344) (lf 7785513064))) (node (node (lf 9731956873) (lf 8191291231262545068174) (lf 138548935098396) (lf 91266444738596)) (node (lf 10805813393) (lf 6912794663) (lf 16107044916) (lf 91267250487334)) (node (lf 59926672416805) (lf 1007735) (lf 1004417079669555274) (lf 909830486607085628)) (node (lf 33539064487979) (lf 3514795) (lf 74773770764296) (lf 33539064487979))))) (node (node (node (node (lf 155659) (lf 138001394393259) (lf 3457393) (lf 3221520404)) (node (lf 936836693155233928) (lf 6510223439) (lf 8043555127638289121320) (lf 891806189405683748)) (node (lf 417827) (lf 7315742795) (lf 6443155508) (lf 93465468076074)) (node (lf 1433647) (lf 2105583) (lf 12818645074) (lf 103360267698236))) (node (node (lf 11208351879) (lf 103916332482716) (lf 3359103) (lf 7785021460)) (node (lf 12282159239) (lf 132505178595473) (lf 113260972589096) (lf 97863514603556)) (node (lf 1384489) (lf 62129722499121) (lf 983126) (lf 936849882931986480)) (node (lf 62125695688745) (lf 3162371) (lf 765686706262540296) (lf 936859778671050826))) (node (node (lf 1400971) (lf 56630687883271) (lf 100065222246416) (lf 936852081955274772)) (node (lf 12550627467) (lf 137453853434010) (lf 1080958476085526572) (lf 103361878130724)) (node (lf 57727112224777) (lf 8121147447) (lf 105012488208392) (lf 846774592655032370)) (node (lf 64325524299827) (lf 3178801) (lf 765686710423339016) (lf 114356994670672))) (node (node (lf 5301739535) (lf 7315628107) (lf 927827290380206108) (lf 6174687252)) (node (lf 1319055) (lf 1827035) (lf 11677646894) (lf 6980075556)) (node (lf 95669055742090) (lf 68727329366109) (lf 105014769811498) (lf 936849884542795832)) (node (lf 101717107957927) (lf 3342675) (lf 909801897023062024) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 9224227824150619963546) (lf 3277173) (lf 108856349065236)) (node (lf 12013723795) (lf 62128917192783) (lf 9297933724652820332584) (lf 93465736462372)) (node (lf 10773132748219717271556) (lf 7584194605) (lf 138546787385396) (lf 891806191956049962)) (node (lf 96218744414351) (lf 2056383) (lf 12818743400) (lf 103361878392892))) (node (node (lf 13356032135) (lf 138551150084252) (lf 11543273516) (lf 97863514603540)) (node (lf 1515681) (lf 131955422773392) (lf 131952670539816) (lf 909828284765110308)) (node (lf 57727112241189) (lf 17181843694) (lf 983136) (lf 103361072824368)) (node (lf 62125695672337) (lf 3293461) (lf 846751500763168776) (lf 111057654399050))) (node (node (lf 13624369291) (lf 1630342) (lf 131951059927056) (lf 103361341259796)) (node (lf 1286173) (lf 53332555816989) (lf 113261241024556) (lf 936859778536783908)) (node (lf 57728185999369) (lf 13872528070710259515496) (lf 12818743316) (lf 936846584531517490)) (node (lf 33538930286629) (lf 3522871) (lf 74772965097480) (lf 6980075602))) (node (node (lf 11745239183) (lf 100949364644900102929432590) (lf 100066027552796) (lf 7785381908)) (node (lf 1564827) (lf 12987084341976450695200) (lf 138550143057966) (lf 7785480228)) (node (lf 26941055131685) (lf 114852675792889672658288700) (lf 12818645040) (lf 101162318266424)) (node (lf 9076653868811560468630) (lf 3391835) (lf 936823494787334152) (lf 9076653868811560468630)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 3375481) (lf 6979616788)) (node (lf 1243022085866012676) (lf 663569) (lf 11274715176) (lf 103358119936036)) (node (lf 100617059377319) (lf 7584210991) (lf 12214796342) (lf 936842188229836842)) (node (lf 855780147877691534) (lf 9445859000902036996286) (lf 846751500763037704) (lf 936857580318883910))) (node (node (lf 92918464454791) (lf 1564859) (lf 8855193839290336739344) (lf 909828284765110292)) (node (lf 6107144219) (lf 12470512453668770955282) (lf 9298140890235679752232) (lf 101162317971492)) (node (lf 31338833174537) (lf 7852679219) (lf 16912449656) (lf 114354712870960)) (node (lf 32439284441139) (lf 3227941) (lf 74773770305544) (lf 111057923014730))) (node (node (lf 11611119761) (lf 6107553867) (lf 1080943082923098128) (lf 936859778536783892)) (node (lf 12684861595) (lf 8389402717) (lf 131952938975276) (lf 111058459639844)) (node (lf 1400875) (lf 8389615731) (lf 12818546724) (lf 97864320352306)) (node (lf 64325255864357) (lf 3547567) (lf 828737104401334280) (lf 7248609372))) (node (node (lf 13892968591) (lf 131405666967751) (lf 10469769244) (lf 91262686642212)) (node (lf 6509830173) (lf 13060808272824844697634) (lf 704564) (lf 801732000922091558)) (node (lf 59926403964965) (lf 140754468946108) (lf 909835989198389318) (lf 101162855268408)) (node (lf 66524279119913) (lf 3440993) (lf 936823497069035528) (lf 66524279119913)))) (node (node (node (lf 9597689991) (lf 103916399599773) (lf 3187075) (lf 101158828245012)) (node (lf 1237139) (lf 7584096337) (lf 1080956277062271016) (lf 7248150564)) (node (lf 100067236446375) (lf 16040714415) (lf 13825409102) (lf 97862709297200)) (node (lf 26941189365801) (lf 8658034801) (lf 74773770174472) (lf 108858631225414))) (node (node (lf 1138699) (lf 614467) (lf 9664102416) (lf 101162317971476)) (node (lf 12550643867) (lf 104576584825608357357895706) (lf 95669054717996) (lf 936852081955274788)) (node (lf 26940786647049) (lf 1675407238955417652) (lf 860285394489851912) (lf 6174687280)) (node (lf 12483715218) (lf 3162407) (lf 6936723444023752441864) (lf 114356457717840))) (node (node (lf 11544002698) (lf 13826089098) (lf 94568469331996) (lf 114355383959572)) (node (lf 221207) (lf 794719) (lf 11677368366) (lf 114356457701412)) (node (lf 102816082665643) (lf 16980599003) (lf 105014501376038) (lf 846777892800528440)) (node (lf 64325524299797) (lf 3440975) (lf 846751502910849032) (lf 64325524299797))) (node (node (lf 14026940559) (lf 8781650092566125265038) (lf 9298140883638609985564) (lf 91266713174052)) (node (lf 1319057) (lf 7584161895) (lf 983092) (lf 91266713714726)) (node (lf 59927477755949) (lf 974959) (lf 122609103241290) (lf 936852082089656380)) (node (lf 94905178124558541550665754) (lf 3162467) (lf 74774039199752) (lf 94905178124558541550665754))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102816351084699) (lf 3482023) (lf 97859890610196)) (node (lf 1204243) (lf 6510223439) (lf 774711501327269928) (lf 936842186350477348)) (node (lf 29140078370853) (lf 7315742763) (lf 119853210615860) (lf 93465736511530)) (node (lf 26941189349415) (lf 2105567) (lf 12818645084) (lf 103361341440060))) (node (node (lf 13355835527) (lf 138551150198956) (lf 3383707) (lf 846774590507466772)) (node (lf 1237129) (lf 16107839694) (lf 11274993704) (lf 97863783039012)) (node (lf 26940786663461) (lf 62129454063665) (lf 16912449622) (lf 101162049536048)) (node (lf 62125695688721) (lf 3211529) (lf 74770012209160) (lf 936859780147445834))) (node (node (lf 1663115) (lf 1687751) (lf 102264245534736) (lf 103359596429332)) (node (lf 14698111115) (lf 1126021967331803290) (lf 1135001672419278892) (lf 108858631045156)) (node (lf 31339370061833) (lf 7986667575) (lf 12818186260) (lf 846774594265645106)) (node (lf 29140480991253) (lf 3162419) (lf 765686710691774472) (lf 114356457898064))) (node (node (lf 5301985295) (lf 7315628113) (lf 981870486713958428) (lf 7248429076)) (node (lf 1564833) (lf 1827023) (lf 11677728814) (lf 7248511012)) (node (lf 102266125508746) (lf 68727329366077) (lf 105015708942384) (lf 936849884811231288)) (node (lf 101717107859607) (lf 3424599) (lf 909801898499457032) (lf 101717107859607)))) (node (node (node (lf 9799024774) (lf 9224227823600260169882) (lf 3309941) (lf 111055640756244)) (node (lf 12013756563) (lf 53331750412305) (lf 783718697629237288) (lf 93466273333284)) (node (lf 10773132750418740527108) (lf 8389500973) (lf 113261912113206) (lf 909820590197129258)) (node (lf 131403384971431) (lf 2023663) (lf 74769206771720) (lf 103361341620284))) (node (node (lf 1122313) (lf 516155) (lf 85771570872336) (lf 97864319909908)) (node (lf 1515657) (lf 131955422773392) (lf 11275272232) (lf 936849882931986468)) (node (lf 31339370061863) (lf 16175186128) (lf 16912449632) (lf 103361341259824)) (node (lf 62125695639569) (lf 3391773) (lf 909801896485879816) (lf 111058459705418))) (node (node (lf 13624500363) (lf 7047094343) (lf 9664659472) (lf 103361878130708)) (node (lf 51131384569877) (lf 8389369947) (lf 11543429164) (lf 111056177938468)) (node (lf 12349415590) (lf 13872528070710259515448) (lf 105014500835364) (lf 936846585202606130)) (node (lf 33538930286613) (lf 3359035) (lf 74773770403848) (lf 7785381970))) (node (node (lf 13892722831) (lf 114912858300615) (lf 102265050841116) (lf 7248609300)) (node (lf 1237135) (lf 106390194929471084095471648) (lf 12214255668) (lf 7785512996)) (node (lf 33538393350187) (lf 114852675792886373586534460) (lf 12818677808) (lf 101162855137336)) (node (lf 1515577) (lf 3318163) (lf 936823495458422792) (lf 1515577)))) (node (node (node (lf 1105927) (lf 68723570860061) (lf 3424633) (lf 7248052244)) (node (lf 10182836931262867980292) (lf 7584096337) (lf 927833887449972776) (lf 114354578391076)) (node (lf 96218610196615) (lf 7449731119) (lf 12483035194) (lf 93465468436522)) (node (lf 1071961176664260774) (lf 2105473) (lf 909801896485748744) (lf 936857581392625734))) (node (node (lf 11342520455) (lf 1564855) (lf 94567664025616) (lf 936849882931986452)) (node (lf 6107389979) (lf 12618104422856248573974) (lf 1134999473396383784) (lf 101162854842404)) (node (lf 57728185999399) (lf 7718199347) (lf 105012487553032) (lf 114356189265968)) (node (lf 92487031319405306755432466) (lf 3260709) (lf 74774038741000) (lf 111058459885642))) (node (node (lf 94568470151306) (lf 7181295691) (lf 92369446043676) (lf 111057654333460)) (node (lf 12684894365) (lf 6510321693) (lf 11543707692) (lf 114354712870948)) (node (lf 32438747504683) (lf 8389615707) (lf 12818645028) (lf 97864320385074)) (node (lf 64325255864341) (lf 3391821) (lf 828737105206640648) (lf 7785480284))) (node (node (lf 1187857) (lf 114912858267791) (lf 131951865233436) (lf 828753594659684388)) (node (lf 6509830161) (lf 7047274567) (lf 14630469684) (lf 828753597881057318)) (node (lf 59927477723179) (lf 16980590780) (lf 108864469696582) (lf 891816087560699964)) (node (lf 12416639145) (lf 3473761) (lf 74772965376008) (lf 12416639145)))) (node (node (node (lf 10134560903) (lf 139100906021037) (lf 3219847) (lf 114354578391060)) (node (lf 1237127) (lf 6510223377) (lf 1134999473396023336) (lf 7785021476)) (node (lf 95668787273862) (lf 131957436039342) (lf 138552290541646) (lf 97864319909936)) (node (lf 26941189365777) (lf 8658034785) (lf 74774038609928) (lf 108858899759174))) (node (node (lf 5033517067) (lf 680003) (lf 927820693310439440) (lf 101162854842388)) (node (lf 14698127515) (lf 138003407790235) (lf 11543150636) (lf 103360267517988)) (node (lf 57727649128485) (lf 1675407239156768820) (lf 891817738707189768) (lf 7248429104)) (node (lf 102266796662930) (lf 3162411) (lf 747672311913824264) (lf 114356994588752))) (node (node (lf 11544002704) (lf 14631395466) (lf 783712100559470620) (lf 114356189265940)) (node (lf 188431) (lf 778331) (lf 95663954493486) (lf 114356994572324)) (node (lf 96218878664843) (lf 16980598971) (lf 105014501408806) (lf 891813889074315320)) (node (lf 64324987297813) (lf 3457359) (lf 846751503716155400) (lf 64324987297813))) (node (node (lf 10805715081) (lf 8781650092016033906830) (lf 94569274638376) (lf 93461709930532)) (node (lf 303139) (lf 8121098345) (lf 16912449588) (lf 828755793683021866)) (node (lf 59927477723173) (lf 115457138689183988937637950) (lf 122609103372362) (lf 936852082760745020)) (node (lf 94905178124558541550600218) (lf 3244397) (lf 74774576070664) (lf 94905178124558541550600218))))))
set_option maxRecDepth 524288 in
private def p12608 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2004171458b83ba162a2c6c7eb021d14f60eb853c8b17033c1b4840e8b0b05140864579908a04321f7c0ff061205b41f7457783ca06e22bac34b09ad103e199840f012d108e4088350881f103c19e432b865606da1c3c391070e0cb212dc2e505ce096a195c4230655159e0ef810c86df0e6c1b74101805a093200dc01b020115962b281c90396163a2b2c59103be16a22a7c35d058102b6056854b815203ca137c1e502410416137824b00120972002c005020910061f184008a8b0aec15a400d801a01622a1c235044e01541144541824e04a42b3453f833e13a229ec34b09f914e602281688113005404441bf808e05a208ec54f109e08e411b811d024a048c0108235001205a400581bf0a7214f4128857910a215dc12f82650ae914f62ab858d0b1615940ba858505de152a29cc5450a8614fc2a085370a7214f4183823b05ee03fc0ba833503920fbe11783b10211022604481c707dd21461c680ed0589213e11b8239109b00b4091484b802a074c1f7484980120162419c18300b91586011824c8abf0ffc188455b854a02122acc2350472157219dc095081e0cea2a7c54f1066156c2b085588abb01140b145598ab215741c983890abe0cb419184fa908f00541f7c3ef021921161f183b68ac307242b04833846a08dc0dc47698c6e1da40ef86ae905b003c40d88328707019c416426b87060e3c196406581ee019413582f0874f0e9c086484381920d84162406980d201ac00740bb817602e4420c033001d0d7e10f835e853f03dc14f82f082270d1c04d8112907f0b6406845d78e86180409e86ea8b57050434d441988320dba201c4030b561acc09e87268b57052c0a28692880717242eb813f0b550df61fa83f7082e100c1a8837d065120f607a80b5059a109e21382ec88fb0b5416b82c908f920ee13f82a69073002402e4837846a02f40794835817a0832414c31d00ea09f21adc04502c9055e1ad815687bf093413f43cd80e604640cd4189863a06221e1c0f5052e20aa135c26b07be0fda1bfc3cd06fd07fe40d819a831301d40cd415782ae06241e181fe87bb20a41ee43d1818603ca1e1c3d1078520ce0af819883d704540cb8195071e03bc0f5441d80ea1072418c0eb01090fb605c80bb001d0f6e1f683da905f0954416c31704d50bae05283f705d520ae16c839b036d20a61f382b6904f0ecc174481d82ce065240bc0d1075e0fcc175480381de02c215ec35b04aa0af23ffc06704d91ff6029800e8fdb09041a3809b056d07a605081e88fd3008408f442980da066220fc06d083d109e1f983af01a11096023805c88470ecc204442180da057420fc31b0331107618e819888330ff41f9441382721a6a16fc35705bd103618d8196880f08e440e44058012104a1fdc23710050f86172881687ab06bc3fe42ef81fe1fa2171c3090ffd0b7e16f841e83c700543f6415b8206056a0acc10302b106de16e82ee822708c40f141018202044a0c5c2330315043607f810c821303fc084410f81fe043a082c105036d0ace11f82b2857b0b7c15e426b85c609aa1e6c3d507990f4e1fd83e087770f4c1dd4403880e10121efc40707bd0f9e20c83e687fb108c21043ed88460fb21ebc42307ad0f4621183d085eb109c17a43eb884e0faa1ecc42707b10f3e21383ce8793109c1e443e388061032117c41d045d001e20e8006874b10741f1437f88520dfa17ac42506fd08be1fe82f4800f0e9400341fd845e07f20ffc22f03fd0ade17082b684db0b8c13642b5847e0ad2176c2dd05d90ba616e82e885d70b74175433185ca0cc2412c02304951f9e11c87e6832f08e40cb427f85ce09fa160c2e5058109ee173827a84fb0b9c13e41eb846e07aa0f6c23703d9083e11a820e841308d410441e9846e07a2162c2e505890b0e17282c2858f0b9416343e987f60fa21e5c4190795208e01280f290430c6c196481f81fa0212207c3ad081d20761ca819301e5206e0398071001d20660d481ab0899205e063806901e5205607e80b085e30b7417848138172003a408c3f5082f106420b480f87460dca105c2350415203607080e90161202e403880981f203a406c4161837e003c0b080c50419201e07c80b0900b069c2754803814207aa106c23504190d7e11a835f04190db61cc833906d9066e11c819a8fd3022c00a81df0fda0fbe3f48094875b0fbc1d64189862a08cc0d3806303111fd600987f490030ef41d847ff807e05621e3c41d078d1ff60d2843a83c308c40f047e183ca1f8212dc04704b50f0621383c08ff70fcc1d7c423075d1fe603680848fef011c12e441f816a0af21fcc04704bd0ece1fd83f8874f0ecc20f83a68feb03fc0ed817f021d1fce1b2833c8827007c00e87f1040603ca1ffc41307fd1fc606b807f00ad1fbe0ed83670679025e04580968fdb077c08747eb812e1fa61db83ab88060eaa3f3c31b03350cc61ae82c4865f0cbc1c283308fcb013c12e419984720662344c2e7063a09fa1bcc1770d110dde1bb838106f10efe3f180f2877b10741df4195847206521d4c41d0779029620383a881470294051800e8fc7027c04e800e8fc300b40904035806a003a0f8c7e10a2a07c425747e183e607d42504771864e0c943b847df817602fc12f410b81fe042a3eec389070202f4105445185220a5414184508cff05dc0be817f0cfd) (ReplayFast.packedGroup 6 0x5b40bd817907260e4407d805103ce048406a880101e5048607d806d07160e4438583e1106e02f4105808d02c2007c43140d18aca16840e385d2816b02d401a847f032a135409e813f02761fa4269831d099a0a340d7828f0242117416b80d0824301b41c9839101f6014406a822101e6079c09041af827e0c9c14740d18ec602042ea40b5832a0b8c26a838b0fd2134c18e83a1099a0a341938211035e117407a87f705ae06dc1f983af01a202d405982c709a10c9e1c5838506e50b8e01a847f09aa04fc269828f89b21fa418e84cd051a0e84189830b05aa0ca441384088243048440e420f802a042a0d7c06d07260e4407d80d5035e1a2a0f3c3930722028c41b80f3103a02e408c800e835f0e2c1c88385071e079c20340d385b20b8c3fd80d2832b0c9c0d784d482c7140c221828f0a1500d601a84b90072083c22984b9006a068418e82ab0342053c0c7883500420c74429824b049e152a01ac035041e114c25c839307220c9c21a807b00fe058c3408489032a01141df412f829204bc33d4681909620d4342885f06961a3a0b1c39307221ad40b88681109601140b18195001e027407944b988a6054c35141a1897206b40d0843a8ecf1dc43b383230ec91b2e252828d0955048601481208d47083c193843500da00d41c9839101fa021442d81950d17215c0794685895e06ac298460d8d9618340e586a28a971a140b886c88977010c4344327864e20640d6843288a702bc2294435886a06840d5849088a7114c107854b0976054442e835b0d1521760a884bb10de063c2d244bb90ba12ea2a5c86508a6083c2a58034906b20d4375454b8a9610d621a84ac8b6b00b408f454b87260e4418e806d10ce065407e854a8b47168c09985b490cf212c34588530a37146c143852a83cf00a40f34865841e06840d58491063a0a9c4324453841e21d422988670971216e425868b90de16962d2885b02e21a2c128868490eb114c0d581a1035a10cc21d815110de063c42d8323106b05c4345468f82e21a3a038c071106916962db81710b4916e62b285b890a7214c343c6dd02e21a1a229c86509722174193428b85160a0c229428b8516146a42ec31d02a2045c0c7824b10b605c4345868704a616920cac0eb10ba0652439c02b049914fe10081bc897314fc2264435833a13a2193c4b9103210d2192c873064e0c9433748738cc20c8c32f486380da0c7407d82a7010921861cc8339069d083e10784d48907021413d80fb0849083e107848302a600e443188608907120c23f84bf03ea135a434c0d500ad219e18e82aa83cf079c090486590ce0c9443248678dd60c9c36e420f806a02bc434832506461b6c4338151041e0c7c13888718da60994372486f84ea21b6016824a90cf219c1c983910fd201b40fc80fd014203cc435c04301aa0172434c6eb064e1b74434886b04ea216a435c151041e0c7a434c7e9063a091c42d4867841a218e18e886290b71bac42d85b690c71144157886310cb0c8c36d486388a20abc36e48618072083242fc6eb06961bba241c6b506461aca240c48309012176101804b1039120e120848290b7094436448598616131a42bc0ef0fc620d602281948fd311fc0d284bc8917122c25dc31f00de207a245c06d103d083e1c58385022a0dc40c7838b07220e141c78227045a02f406b84070976083a106c4bd034e10da01ac035041a0e2c1c2837309161b022bac34506a1122e0be84d502fa122a25cc1a9095906be21b81af08fd122e18584d8891301b40ca420d8dd600d62448035041a05c40be83230d8a1aac3418045069605240b284b9031e053a244c489006a1b0c35a86ef02de05241a5868d095e14c40a7818f034213aa244c0350d6a15d4377420989120bfc2454035841200d4106817d02e21a0c0228165063a063c3f281510d761fa413186bc841b0c8c26a4035906a08241c583910d8605bc34683e1008a083402d805d02a201ec01a807f017a20dc046820a90ab011402d48358dde1b0c25f84cb83ba185a106c38b10a6083225dc08d037508361068835018a0172104c209064612ec09984d502fa05c433c884b0d0512ee1c5838506e612ea104c4cb0d8604cc0a5867d10961a340b7820889970e2c1c2847f06e6132c36147e98102016a25dc489061e12ea353c2710fed132e2588219092909be04781ba841316dc01087e904de063c10486a70d1a07ec2654853831e0d6a425c18f023e00240b2420987160824105818f0096059241fc0b9012120be0a6884a80cb0a3c03242cd81ea20fa05ac2cd016920ae033882e857b02dc15e42e381ea20aa081c10305c5078e07f81e28833089c11680bd041d1016201813b029216d20b1c045030200740108405103a058a0f0c34503c10666022804103310f0e1d0830b08320f0a162c0bf0589213e0158248908b009c079445585220a5414984548b57051c0a685aa8c5718ac0e381df0ea118ae33181c90c5518a631481c9038e194a314c62903be1d22316c8450eaa077c31648458392071c33845418a82047229dc11d0256049c29d484185ce01bc079483d8cba1b640ef87c4900301443f143e1808a059a1e8c38507160dc2172c0fd07c2210417283d08fd71f8c05840b5816a034607a80d0881f00540ef840e8a8b022c2a245a9802a1fac0864591873e20f22c7c0ff03c6)) (q (ReplayFast.packedGroup 6 0x6ac14581e7057a03d417883f507e20f9c1e583d9022600fa0d5c39f016607bc18c831304220f4411481e701920af407a8591035614a20c8c2e103210af6230847103ea11b2143c2870a59026e27385210a32019c04d42ab8a560aac29942b782a605440fb812283cf149c23981e709e90a2e1c5880e850f13ac292851d03ea145204dc5190136144201fc03f0a1d09d61c983910483010c02080f2804f009c125403f8686090401f82b684db01bc13a881e84d316940b6817b0e361c3412885c681a703d40694257863208c2121c16d02f205ec385423381c220c2118c291050614620d5c2d903560b3210cc1710d0506be0d78343084507d60338287013503be077808483cf0e640f340d1868a03420f3c0f504360b6419c828d05d9034617f8350816b02d40684147880a051c201419d84da1a1a00cc2eb03ea086401c819d09f214b400c83d10a5d006600c832f06320c3c19c86030fb609440f387a2843307d400c819d063609a20fac4d3033b0064118819d00320c640fa851d04320f4429a421983620c4c1f883d90ffe090429241f5863613aa0d8c39b0579067600c8231033a006418c831b09ba13cc0d883d109fd06c61cf831305aa0ba41f883d90ffe090427a419d80320c6418d81b103ea08640ce828709c5086614384cc83eb006418d81b103ea08cc0ce821907a213b2119c1b100320c6c18c830303ea12f4266823307a21362119c39f06260ce41a9841b07a61ffc12084ce836300640d8823185020cba0d8c3d105ee06c400c831905d608c401c832f046607bc0a94233873e086411982e907e20f6428f83130ffe0904293423387160b5c164847b0a5202fc35382c684330864155423185ee06c41cf801906320c6c189838f0516129419c821900ce0b5418f828f022207bc1fd81f08363006418c823107a20bac17b8019063201dc119839f05ba0c8418984cd036210ac21684d9078a0b5417483f107b20e0c3ff8257048608bc1aa834105e90c7e17483f107e60f041fe818b02e20dba17ec0f5085d0bde00c82eb05fa0f4417b4309814207dc05842fd863607bc24882fb8072054a17bc31b0632124427184ed00720ce417b84e103ee054a17bc39f068a0d3c20d83e90fda1392175c01905c706dc19742bd85aa0ba2155c2d5051f0e7c19c82e9051b0fd41f9841707fa0d3c1bd836c809301240b2428b89b213b40ce84b084df0af41ed882a84db05ec136411580ce026e04d811484db1c540b686dc84d3139c0ce84aa822b09041a38114847704fc09385be84630a4414184da841b022c2d441e790de20940a8419186ae064209ec14b026204f433d41b786320aa20d7c39f05e106a61758078833f067c0d48437033a10ea0d4c433033f067c0d481a30979067e23f819f0921034e10d80d280af068402b825101a101c6038881c83571fec17640b5829604f405a41a18c5a02d605a81a10dd9034606885b88343072c0ef86a4832308c41a3837f022504561ee826c821300e40d04107820e052c09f85b0820f1b6c09e85f08207090402b40df87420bc205ac62d0c29015e314860c807f037c13640358342083426a4019816a015c01c8035016a0064081803f02a100c61d38030807f05ec0b6818f007d040e01a801902da05ec05a815106b600fe2e3871b04a206ac386886f0e29006602b80b50072006201ec36b06ce1dba00cc4d500ae00d405a803d0502006201ec48b00ad00660928151007a061418f835b020e21bc3538109064600642f382650bf50066009810b076e0f8c08a8103047a004c08583b101fe00fc132879d0032001c0acc66901161f3208ac7b70cae1ec43d681df06661fca084c1090b8e178c30085e904760bdc301859f0bf2077c19983ee821303fc00981af021608f41d881090e361e7c01f8019000e19bc04587d0821308f417e82510e1a0c2411787a306661e6a083c151020201bc241403d82a2049408a886f0d4e04241ad803d020e171c2f486030b1e167a084c6a710de04440c78109007b0c8c0c8801302160ec41dc83bd075a00f4387810384ca1c5a01ec013060e040c0ac803d0f6e017432b80cd0f5a077c04b41918b8a179c08183bd0762042c00a859c82131a9c08381910bd2040c1de83b10c06167c0ef8108820f004c08583b1077a06bc0818106835f1ed41288792822b12f40a88125063a045c0c7824b022a1f1c2f982510f2d06b6057814e8357094c38d41918b8e063c2e041618abe0ed208ac3230be21c4c009810b07620ef408187f70f4d015e08a81a1063a0aac01a80b5022a06ac0b081a102f205ec0b6803700ae0c74145819082c305b40bd81a1063a0aac0d0831d051605820d5c11503420c7401a816d02f605e405a81ad08920a240d5803700ae0aac0c8c39307221e0438a804503221fc41df41ab863a112414482ab02c31c540c78150822b135408a8035041a0c7405782ab02c1015e021881300ad006e17d801a82c31d9c25f81d30649045626a820d063a0aac05a8153016a00d40a8820d063a06ac1c98391022a064c0b084bf015203cc137862a83570a84144843882c303e402f4121811e14fa083c70d04a21c6a05ac0b5086a00d409081610356041c27d41ab806a02d421a8121095a058618e817b03561b2c2558457074203d416b81b707e60f5c1344121832a02d421a806d006a) (q (ReplayFast.packedGroup 6 0x94079418f831e05a20f8c1f10929086e10d82f0815b086c056424184360902065c21b0195092e10d88368463086c1ca40f3843603ca0a3c1ef0b56051c1184071843601443f1805501f208e403680f305e20fb408b80708057086c015824a8437096c10d42578982130c16584c68393072412b426180b6002401d425b84b60e1c17382a704c2099c132857a84c315fc1308582826f150409b4005866a0d9c183833d08160ef41e3800484c7075c131432185aa0b3c283431f8c4a186c0e48604805700ac4224165809e059216ec0bd05b9072e36281cb0d410c66011803a8627022c15a4067862e019a10ac2150d2104a60578128851b0cc41144137823a155c09b8552825f0b3c09741c38422070a098c53b0261059e022816683cf0e64146415783ce1a5a05bc0b702ad0c2e05f80f901b1086610c86c2813f027404f87fc85fb00e40a042df80de156a16ec22101b10a660968088850b1cd439d861f05de1a5a0d3c7bf066e1d420d1c1a3034d07d618b81f482cf06040b3426f850a09ba0d4c6ff0d2605d4394412f84aa0b7a07bc29901ee06a2094c12f025109be164826e83830b740e042f7873e0ba20b9c17306f21b9a0b9c17302fe1c6217ac0750d110bc607c883683f704040c488248387070c0ed81c08387070c30c81c50c0d070e0e181dd0d5104ce152832e825f07ec097813285db062412e42898a160a6422141a387aa13a40d1844c826707ec33b81330d6507ee09f828882b701140c1400583f600140ad42eb80320cb2170c71f038e189216ec1c903b6077c31341c18382071c0ec87468383193c0e0862e80c7118c031846e84c70ccc045833a8187030c1614131823a14dc0988550842b072c34f4079842a01e208ac3170229086e1c3825b0afa0b9c2c48263054e16020f9c579043506d6045833305690376061809080f307cc0da834506b201e41e483cf01b90b6e07a8426818f031c16d420b81920d8410542db8186003a16cc36903b6086a12fc16b03c50136026825e859b011c02c427984f2009a163c1df04d90af6023800e856f0d9c18842ab809e097a151c2a500da21b43f34205815e015a0b3c20502cd08ee0c0805e834f069c2564129847604a40a181370ce906460c8843c834f12440d38432848f04040cd831d048d0a86007881b0042066a149c2ff09390a26093813b0ded058e0b182a1051210fa145c1e5012108ee393823b0d250a1e1c5838106590266045884681270264000809284e30e8407a832a842f115c2588217094506ce0d984aa84db004c2c241298de604a434d423b825a1bc210fc081065d04f609e821e827317440a2869c825704e437e86eb0256180209cc1390b6e04b42e04139828a04e20a6c0f508ad05063f18814827b04f411d85a2827319f409c86ea826b09b40a68135028219ea136c26d0cee04e4359426d828a04ac37b4257866a0cf210fc2570b9e087c2d3425784ae104c33a4257828a04ac37942318b9e050c2d3421f828a04b42dd421b86660cf2109c2130bbe16b409685bc8427084c36081390cf1084e09581450df107f62e885a702ea170a0f3c73902ea1c0a0f0c0f5102d06ce29581a509cd034e1fc80d28343063c0b2418b8342062a0d5c69b0e0a05d43a141a18cfe1c1c0b9869c83171c0439781750d29044e14982910a5503be057815081bb078406e81fc81b714e40c140638426085423d403f807e0b8c03140d185b614ba031c063007e03ba052c1d90cc501e620a886080c7018c01f82e280c7036c14c80db01a2062c07b8113073e0bc41fb80a502a600bc03c806309d1062e06d811303220bfc0f3818a81b7034401f811308aa1134158843d01b60bfc32f81d30db5037e3f1880681b70ac417f876481a3044c01f801903de07dc068819103420d1407b8385073e0e2c06d829905e20fd420b88610356088c1ba40db853203dc1cf82f107ea0fdc20b80a50aea0bfc274806300f200bc10f40d1807e086c089803f003208c422681f7088a10f40f7839f0716034420d841507660f2406f80db03c206cc0da8447017a087410540d183ee11140f780d08463044c01f82fd03ee11140f7839f05e211341fa841701a1087e42482b684370a5c226414f82a6053c01b8122822700fc08940cb8196208c091411385c6044a0f3c2a301ee0e7c1c5838506860bc41fa8417069a0ce41b881aa835f0e7c0d741a18342144a0d5c533034e13b20d0c1a709c1064627d81a709b903be077844a831713940d3852281df03bc2954113889e201429840ef834e139a01fc039007d019e033818a81c711d428b82170a5d034e037827a819700a4091409b81c603ba035c2930a3500fe07e803f050202140378230807f054c04d803f00d600641c5838506e613f402a85310a6a14b423c80d305aa0c2c10d83c303be1b0a035c06b04da02a41c980fd1082026c0fb801907160e141b981ef00a60c4c0c1815102d2044410380c900ae13fc27a84ef09ee0e640c8406b807e03f4153808500d60ada04dc019042202a40f7803f00a6015407e83930722054415b8101001601ac40f80f3054e09c404d822904020324065805709f9032e06582ab05fe0682065c4f909ee1644231409b8716087c16080ca807f095c00c832f00aa03f41c9839100fa054c0a881f70152044407981ef06320c4c143809b073e) (ReplayFast.packedGroup 6 0x23c13581ed10da04440f4823701e20a0402a806301b6032405d81c300cd02ee0f7817880c7011419782a50362060c3f281150142023c13581ed10da07a40f7823701e202cc14080550266108418d83cd105a02ec10b80e30386018c27e80f509ea0c0c0d740bb82de030c05d41b1831e06c205dc1e1017506c60228211022a08dc050832f054a0154047826b03d207b40f7822910da05e60bc816f840a13e2033c06709f105a62008310811f0cbc08a80a1046e01140b4832f022a028411b80f1011e06f20b4c0f10402081c0c14141827e1d92099c03901fa0c2408a412f811e03ca08ac21f008a014c08a814081a311f40684079895e128425184b100f2125208ac18f025e01140d881f9065e01f40b780ad043e04cc029818302a221b408a831b022e20b4047805709f1045608a8169040e015a0d8c133043e07e4022815110da060420f832f00fa05bc02a812f015a08a41008057022b1404141850109e2137c08a8504825f04bc0c7c3a307a20cb2097c1f903620cbc03e8281043e03f416f80a9008a01540f7818302aa05bc056812f084205e406482070386019c0888150825f07e40d8832f008a087c07e82df03061f94140805300aa0a1c0a8818f10da0cb41cb82c1037211f417483f1040a02ec1f5812e80cf11f427e82f707e20f041f58067025f04bc279406788be019c232412f89fe04bc27b41b1808a015410881ef0152150c114832f02f30a0407880b3019211f40f0847b08f20a3c23140c3818611f2025c04b02d1011602282fb0395011602281ef065e0a040e581f703620e8c4108179008a0cbc152847f03ee132425e84cd09a607d426741b189a6132426b84bf09b20d140d8881110c1072e0bc804508fd06a606785a882f3087c0a381cb0222047407e81a9014207c4036811905c205e20f8c1cb0352079409280450b6a081425f41cb843e04f20d4c12503f10686012811e818308d406080aa833f031c161419b8d7e17740a28788831b0b2416b8458809b031c026416d82da1d020bdc4b305a2116a0a3c147080505b62e682510e6104d624984970936123c1378498808b01141974031802600c2041c01104c501c6390869302fe1ca2022c081008a063420f800b031601f4041807102d604d4435825a826b002c0c5816b03f205ec0b6813503e101160b7807d01060204038800b02d601140cd825b0142067c05e8178833f05ac1f0419b83f2066c0a381f08337172439182510e4d063600581fc808b01f404182a5054601120bac00b0ac615bc0ba8550808b01142ae884f065501c601c815100e2002c0b5832f031601f4041804503420cb402e835b07c2045c12587dd011a003a038c0fd007201c40b5815302a207dc20f817b8222047443580ca82db002c0d4407182d60d3c18d807103f5034606884748213063417881d50cc5040e034881e81f7011c13f40bb88c611c40818472801705ac0058109033e042407d800b043e10d203fc07b00fe02ec028817a821303ec0b6816b0212066c0b784bb0156010402d419b807203ea084c0fb001604220bcc24100b903ee0b581cb01f60e8c17540fb839605bc07d800b02da05ac0cf8153033608b411380bd02f1066e00580fb02d6072c00c819f02a2054c196838102da09a419d841881f7002c0e5820301f605b406a832f02de03c416f816b109e066a101c16b02da072c00c81fb865a0e8c116411b804a046a0e5c00b086a05440a981f7001605ac426819b86b609a20bcc049015903c6041807d01e5002e0bc819b039603c420f831b001600ea0e5c17901e205ac0ca80190851066e0e580f102f205ac0ca819b0911072e078840d033703c40cd400b8012002a078c16b02da01140fd88210746072c078885483f705ac0bc819502da011402e80d501e1072e10180d5045505ee3f180f282f305ac00c817b007205e20cdc41d10da09a20bcc17902d600620bcc16d0852054c036823902d601c40bc822482fb0a5c2204179840602b2078c2390fc6072a073c0e701e202120b7c38907260cb2051c111023a03cc05180ca82db05ac0cd885502de05ac036817903f605b4121817d010216b4360825102021ae2121c0810b6e1bac12881010d91002e00582a083f7090c0b7834302da0d340be86c1049e07ec35c434d8dd6093c0fd86c8868705b435e817d0db9090e0b6824302fa0d0c36042438b6e1b7412986ea843303ac072c0e501b1066e0b6834d04310636178861082f7066402d416d82de05ac0b6824300da05e600c819a82db05e40bd878f02da1c2c022816f02d6063412183510102020c2f0805d04a20f843bb887304950d463c0824f04a61ddc2b085e0848705ec0bc816d0e1605ac42a41718eba077c31840c5818a1e0a0b7c24302e205bc0be868d069f05ac1ad4171848605ac361817106b61a0a091c123019602f441c434d82de05f434643478022162a1a1c6bd04a616b2121c16b06b6090a1a0c1f710990cee0f2884c866b075c36243318482016a055c0ab014e03ca195c24b00b90ca61d1832c85c30fb4079421585c2085218bc1d303ae1a7a032c31700c90c96067836b08d50c1e04e809085e3074c0eb86de85c3077c170419d802a159a0abc19d02ad03160ef864481830314060800e85cf0394401425b846e028407941cb81fa01b407940298382072c30540258052)))) (q (q (ReplayFast.packedGroup 6 0x5408683b9075a0ec41d2833303e60c4c04b82d30ad501ee19681a280f30da4335407382d20cf2008c0690c2200442d8406f8fee020413982cd0fbe02aa000c001021d01b60668092802f01640ad805e800f21c407f806f04ca0c1411e807302b219a43e687d7002a078c03683330762096411783a5000e0acc00b8245049a1e72039c00b0e8100c60ef8015012a211c1d58125076e097c1304003908e000c018406f8cae1b4c3db87b10f5a0d9403682d1081d01b60ef8333036a0f941d283bb081606c40f1406b813a20fa034c013002a1662032c06900ca16840358081056101ae331867304ce19b2032c0650ce101a633980450cda153413282670cb2198c02382cd0fee0fe413987e301e60c2a032c06900ca041432c867304ca19b2034c2530cc500f601e875d0eb20d943ad406584a2194a027c2c9059e12da010c14503e5006e00d87510eaa008412985d280430014010875500361d441278749035a0c6200dc71f00421bd4354800b024e006c1d8820f0c5d006e034874b009e1aa401086f5024e0ea400d81050e91013e01086f5030e1c240c280690e96013c0c0816480431d5c3aa81010e920084127875080431d54080874904a2174c010806b00ca1d2a035c081008e0af416687e3107d01a63ab806584ca1d4a02ec021006500ae06b802b01e501561d1819480a307642d4404d80ca126412a8496809703943fb4049908606e201fc1a5054d00ee0228432807301140db4033800a00ea00cc1d9108d001600c805500a2001407e80450fd6158403f82fd00f602041c981370ab205d413e81c480330064040807b008a00142b0803f01a601ac09d806300321584040807b007e034c01980390182012411c81348093006402280390066001401f80ab0ac2013403580630316012c3e0403f814e21441724019803203f4002809f0161006607e80050162026c21280e90586011443981e107a20064068816c804f210c1464005815e00fc07e804500aa0014400805300da01bc03e8027009201ac0ab8285020e07140fb8151024606e2029c21b00a60364076813280a7035412d81b8800b00fc02a80fd0152014c02e80d9061600a41bb80bd018a0f84044800502e60a44261405d81aa02440814053807e02a402a805103de03f4022828100fa0a9c10d83e1083a014c185802906ee02ec12b84fd098a130c17b82ff01860282029c0f301aa0e241c68851026205dc0ba80a306e205440a1404b83ce05c201fc0af007e039c11980fd0ff20214054804b024a04f408d828b00d1012e01f80af01ce03f40548233010a01bc12080450096097403582c3092a05ec41e404b815e07dc07e80e704661fe40658150807f00fc0928045015e02a407e81f9046e04f408081e5016a062c02e82a71082175c025837700a605e408c80c70385014e0c68623064a1cb2025c181083a05e427c84dd08c613ec18a82d702f900fe0e780a901fa011403e82a7007e08e4039841d02ba062418e81c3030204cc06e83770212057c03c403f80fa0a0405781ef01fa01140a6803f01b606cc07a81ae807f0114153807d00a602bc07e81f702a206fc01f83490222028c13f811d01660fe40d58843057e012c1188833072e084410281d108c60b6c27c414d83de05340fb8151037e044408e81ab02aa05b40e8c1e909f1073e05480fd00b90716104848103890536255814d035f129c25780e3035d0176212804500fa0174153883904ea0f7a0e2c7a10f32194417786c682ef04742aa85730a920a642c3408983361afc3a280890c9105c623482d10a0d050e242848705961232002c77f0f8a1f0c3a780050e21050616a8176818b05c4062413b828604ec0a041438e6e1a5c0a1872482ef0b24294417186420b24284400582ee0012091c2350245019e03381c502e20cd4305417183a2073c30c406782e2019c35b81dd0c110736156845100c507160e981cd03aa193a0afc15f038907c6128879483db192435f81df0f1907a616b846283cf0b2416b8466822f103c39a40eb804200ea026c0eb009a09ea03ac117105901ce123807300ea09220f0c07d1075039613e87df01c9072e155827e816b02d40aa41c5822e003a0a5c14b027e16ca0e1c41d05560bd20dfc34102a106ee08386970e6e05142e5418d8d321d040a285cc82f706340bd40c58642143205fc0bf0585029605280c4825f04bc14440a5814a1b7c0ee8610805709dc01541b1861e0cf2041c34b01050456171832c807b00f43ba83690ed903ee02080fa809f013c08a406589fa125c247849b08620e7c032416184820162085c161021506ae04681ba834b0114154417d853a09c20b8c1710d5504ce04681bc80e3002c038412f853605f2052c1db0149031606286bc8053070c01440f381ae0354079408d811a04ba071c0e3026505260a486930c3a077c395418b89fa0c0c149417989f6069426e4149862e18140ea86248277052409d86da82830504357416f8c3e077c39d4155842a0c7a071c30301c614c2099c0e309590456176811481b7036c23b41158556082c0df4109879a20b2071c30105fe12ba06dc457034a1182002c1c50009032600581aa81870c3442c40bb8016062a050c39d06f9023e19c81e680cf07640ed863e80c704243b44045808a06c4143880e808b011419782a50362060c0aa81150142) (ReplayFast.packedGroup 6 0x1b72001c001004621cc00181050042006c00487d900ca1e44067800a8013002400a80190026185c06786e68033167c06785fc802700240ed83770026009c0f9803d01160062013c12b028a00b43ea819f01a10086066802b00160054004c6c30f1e17840a28008802b00540ed84ca802b005433786170b3e00f40098020802b005437383470b6d005604580150b52162c3ea81450bf9002e30186ef0fb601943c8814501160142004c78b00ba01ba001c0010012002c03b87d30cce1b8c0ef87d10ac217e40a280028013000437187d1008a15842fc87d30cce0b1c1dc83ad03be01b4004824c8017115415887bc8003158403c800100161b7c37481050023099436a400b80f20004008807f060a184c372802706661a64005832300ce1afc0ee836700e5019e00080790db221cc03440118002009c439807900ce041413c8011016200141664067800201e403382650d99019e439806900e9006e00d806680eb000401382650b5e183c1a386ba80230044308858b0d79009e03c86e10dae041413286ce800301e44398027000201a6033802b0035019e439802b015a2124126401b81c20014042400180f221cc013810501fe019c03a80010382023404085ff0f661f5c00d826d060a0cdc04383b080cf01e44398027020a019c03487cd0cca1f3c29e876a80cf019c04080650bfe1f5c3b7808b105d019e033808d820a02441998365067a10441328007077609b42cb85db002a162a000c07910e6009c0828075011a0244049806f02fe0b6400084110b2e0eec3fa4093802a162c04b81250fc2084a048c10500ca022c13287b70bd61dec0a281d90351023604080650bfe1f5c3c6808b028a0062043c23f045e0be408086fa81030ccc040806f0336022c0f68846810305fc3f7841107761fd40f1859a80eb01a43e686650f9e17dc3d58785028a0054182817f06ce042c191807480d301a413287ae80d301a413285e480d301a413287ac80d3020413683b507fe01a2040c1df03b6191a034c14500260d9408683b707c60cf419f82f300d209943bc406982fe0bfc15b402780d2196c3df85ed0f721eec0ef8365058e05141dc83b7075a0f8c0e4874d004e02740678092804f1ee4090802704ca1e92034c0690102021c03287c90bea022c0a28091021a16a41d880cf074a1e0c04681a70a8a0c4c3d482b907f10246052862b011b048401382650f51021e040806906ca021c2cc865f028a07cc052862b0242099432a802784f20fe40588026810f06ec04b40818f8220f42f7865d028a026203fc6d9020a1b4203cc005013d01c63e587c30f7a025c330405d8d86025c3c3403d80de0d9c03c4031811a028c01e8081003a02d40538059001e00fc058808704e600c435886ad04ca1ad201ec08100e2019c1bb803d098e01fc020805d093d0236051876f0eea02343ae8377007a1cac3b986b700ce04fc1928041093d023605485d90eea1dbc13287610fee0fe40408047059a007415e8273018e1f8c07c808d012102a63b9876f015209443af40a9820a1d8413287748147028c31b80a90c75028e14080a2815318f40548593010202d402c863904ca18d43fb82730fbe02aa054c2510c66041431a82650c71028e31e863704ce18e2000c1db06660b6415d840b08220e941dd80010569007e16a84b2803b212400f801c813f0a54148844a813b1dfc3c1877d0d7a025e00a819d07720eb41d883a503be07cc0da82d3012d007600e80b080f7074c04f406b80d6003a02ac6210d321cf438e81c700a901d639f873d04ca1cca02ac08b013901064058809043201ea01ac0cb0082001402a83d1065200d40a48363019a04bc15880c280ab01540c780a280ab03e402a8223064e01d405c80d88147010400280a3083a0abc228815700c612fa051c3e101f20b72020c0a300820ddc111800500b5028e1bb80a90161015602a80a3074602dc07180c8816f0ddc065822107c1028e051805506ee088400280d701aa02dc0698025023e064c12d40d3800a01541bb80a3044202dc19683710016034c0b3818b0191034e0aa81e5029102de108809b07a20dc4196835d02ce065c21984a3095a12a405b849081470f4402a800b06ee08840dc832d0146026c0aa84948147032c1bb822100aa002c0aa800501ae03541f080a3083a058c156815680ab032c0698005032a015417540d38196034c23f814903f2036c0f2809a81b70554069c4bf0197088c1bb40c38d2e187c08b873a818305bc34b40bd81f600fa050c04100860282015c0d5005501b60368058817702d402d4023816a02043f18059004600fa05ac041008602aa02ec12500ba026a04ec0150b1901ee01b809c804709dc011809c805701ec01540b380f60682046c07b011902c603d80f2815b01ec07840ab80f602aa051c07b0235009603d8024814301ec056409f83aa019204ec07b01f20b8203ac07503fd026e094813c812b01ec198406f8c960254322864900de165432682650c8604141288640812b0254326406f80f6193404d864904ca01bc321409b8c9a191404ac2670c91022600386ea810b01ec0b0407f82b6016203ec7370e4a1cec29e861e807300e4158407b800a01f41c98389047201ec03f811d022203ba03fc00500fa0e4c1c4823900f608dc11c814e80fb15c42b4811d0aa215b4096854703be)) (q (ReplayFast.packedGroup 4 0x36309853d0dd1002e06284f901ee10f2004c0af0005001e0028003016a001c0578125017600d4066803700821154158800f07da0604031800900fa0c1c062819103d60122003c003006a00040758033013600740054003800a001c001800d101a0b0a006c04701be0b32001c001000e00140a98147001a0fe400b8003065e00e401f82e704fd000e22a82b10005003601a83d1059a016419481990a9e03ec0e6804c800f0014050805b00b2001c0a88001001a035406b821d004a15dc035400d806a04940c1821900160cbc1438039007e0b140e5400b819a0ac422a800b014a031400440078002001c009823b059a003402c805f1092010c0cf8015022a0cbc1c280bc802b0ac422a81bb002a0d7c0de80570929005600b85ef03e21f02009c0cd006a004c15884550376005400b883d0011005e027801f0969005605f804704ba20a424a81a30181004e06b80d5006a08440f78287022a0cbc1628397007e0fe417a80b30136125401d84af09560a7c2588141011d001e00b8219101203341bb830b01f2014c1fc8095005205ac24a80c500aa052c00387d480170b1405f838b0095002636c865d041a1ee2001c65d0ec61ee42f787c101061f12000c56100060004004800b0bae04fc09c400b8002000c004832f022601c2004c32f0226) (q (ReplayFast.packedGroup 1 0xc05a80588003000c0178001006a001c022832f050e0b141fc8009006200e401f827f00c2002c03d8089001a003c0eb860f04ca185a007c0110ddd) (ReplayFast.packedGroup 0 0x50002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12608 : (runProg 6 (evenMask 217) (s12608,get4 s12608 0) p12608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h70 h76 h88 h90 h96 h98 h100 h102 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have good : Claims4 f s12608 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1479,Z3814,(R (R Z6881 u116 116) u118 118)⟩,⟨(R u70 Z392 70),Z2030,Z5200,(R Z7190 u82 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u36 Z2666 36),(R (R Z5562 u90 90) u112 112),(R Z7400 u88 88)⟩,⟨(R u70 Z1110 70),(R u127 Z3248 127),(R Z6640 u110 110),(R Z7716 u118 118)⟩⟩,⟨⟨(R u65 Z117 65),Z1536,Z3874,(R (R (R Z7091 u74 74) u88 88) u110 110)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u36 Z2049 36),(R (R Z5236 u32 32) u96 96),(R Z7216 u82 82)⟩,⟨(R (R Z967 u81 81) u115 115),Z2859,(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),(R Z7501 u88 88)⟩,⟨Z1186,(R u63 Z3272 63),(R (R Z6747 u74 74) u122 122),(R (R Z7795 u116 116) u122 122)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u36 Z1770 36),(R (R Z4822 u90 90) u112 112),(R Z7119 u74 74)⟩,⟨(R u79 Z656 79),(R (R Z2342 u105 105) u110 110),(R Z5335 u90 90),(R (R Z7245 u82 82) u116 116)⟩,⟨Z984,(R u63 Z3019 63),(R Z6018 u116 116),(R (R (R Z7561 u88 88) u110 110) u116 116)⟩,⟨Z1293,Z3536,(R Z6777 u118 118),(R (R Z7827 u110 110) u116 116)⟩⟩,⟨⟨Z300,(R u38 Z1926 38),(R (R Z5091 u32 32) u96 96),(R (R Z7156 u74 74) u118 118)⟩,⟨(R u79 Z742 79),(R u63 (R u15 Z2420 15) 63),(R (R Z5432 u32 32) u96 96),(R (R (R Z7279 u82 82) u105 105) u110 110)⟩,⟨Z1063,(R u127 Z3166 127),(R Z6290 u122 122),(R Z7666 u122 122)⟩,⟨Z1364,Z3686,(R Z6837 u118 118),Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1495,Z3831,(R (R Z7041 u74 74) u82 82)⟩,⟨(R u1 Z414 1),(R u36 Z2036 36),Z5205,(R (R Z7198 u82 82) u110 110)⟩,⟨(R Z886 u50 50),(R u49 Z2719 49),(R Z5580 u90 90),(R Z7422 u122 122)⟩,⟨Z1153,(R u127 Z3252 127),(R (R Z6696 u110 110) u118 118),(R (R Z7727 u110 110) u116 116)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1549 u90 90) u96 96),Z3886,(R Z7098 u74 74)⟩,⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5263 u32 32) u96 96),(R (R Z7226 u82 82) u122 122)⟩,⟨Z972,Z2880,(R (R Z5746 u32 32) u96 96),(R (R Z7510 u88 88) u118 118)⟩,⟨Z1194,Z3395,(R Z6751 u82 82),(R Z7802 u122 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R Z4851 u32 32) u96 96),(R (R Z7124 u74 74) u110 110)⟩,⟨(R u79 Z660 79),(R u38 Z2350 38),(R (R Z5341 u32 32) u96 96),(R (R Z7263 u82 82) u118 118)⟩,⟨Z988,(R (R (R (R Z3068 u107 107) u115 115) u121 121) u124 124),(R (R Z6154 u74 74) u110 110),(R Z7604 u122 122)⟩,⟨Z1297,Z3572,(R Z6794 u88 88),(R (R Z7831 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R u38 (R (R Z1950 u6 6) u34 34) 38),(R (R Z5111 u90 90) u112 112),(R (R (R Z7167 u74 74) u110 110) u116 116)⟩,⟨(R u79 Z747 79),(R Z2475 u44 44),(R (R Z5461 u32 32) u96 96),(R (R (R Z7289 u82 82) u110 110) u122 122)⟩,⟨(R (R Z1075 u81 81) u117 117),Z3196,(R (R Z6378 u88 88) u105 105),(R Z7672 u122 122)⟩,⟨Z1390,Z3722,(R Z6861 u118 118),Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,Z3849,(R (R Z7046 u74 74) u82 82)⟩,⟨(R (R Z455 u74 74) u105 105),(R u38 (R u36 Z2041 36) 38),(R (R Z5211 u32 32) u96 96),(R (R Z7202 u82 82) u88 88)⟩,⟨Z917,(R Z2775 u50 50),(R (R (R Z5604 u32 32) u96 96) u112 112),(R Z7470 u110 110)⟩,⟨Z1171,(R u127 Z3260 127),(R Z6735 u74 74),(R (R Z7732 u118 118) u122 122)⟩⟩,⟨⟨(R Z162 u12 12),(R u63 (R u15 Z1572 15) 63),(R Z4770 u90 90),(R Z7107 u74 74)⟩,⟨(R u76 (R Z612 u74 74) 76),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z5267 u32 32) u96 96),(R (R Z7234 u82 82) u110 110)⟩,⟨Z976,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z5750 u32 32) u96 96) u124 124),(R (R Z7535 u88 88) u110 110)⟩,⟨(R Z1208 u32 32),Z3488,(R Z6757 u82 82),(R (R Z7812 u110 110) u116 116)⟩⟩,⟨⟨(R u70 Z275 70),(R u36 Z1828 36),(R Z4879 u112 112),(R (R Z7142 u74 74) u116 116)⟩,⟨(R Z695 u6 6),(R u38 Z2357 38),(R (R Z5368 u32 32) u96 96),(R (R Z7268 u82 82) u110 110)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z3096 u44 44),(R (R Z6178 u82 82) u88 88),(R Z7617 u122 122)⟩,⟨Z1301,Z3591,(R (R Z6804 u88 88) u118 118),(R (R (R Z7840 u105 105) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z2006,(R (R Z5140 u32 32) u96 96),(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨(R u79 Z754 79),(R Z2479 u44 44),(R (R Z5517 u90 90) u112 112),(R Z7308 u88 88)⟩,⟨Z1080,(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R Z6398 u88 88) u122 122),(R (R Z7685 u116 116) u118 118)⟩,⟨Z1396,Z3758,(R Z6866 u116 116),Z1396⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1518,Z3861,(R (R (R Z7052 u74 74) u82 82) u122 122)⟩,⟨(R (R Z485 u12 12) u42 42),(R u38 Z2045 38),(R Z5230 u90 90),(R (R (R Z7211 u82 82) u88 88) u110 110)⟩,⟨Z960,(R u127 Z2840 127),(R (R (R Z5728 u32 32) u96 96) u112 112),(R (R Z7484 u110 110) u118 118)⟩,⟨(R Z1179 u88 88),(R u63 Z3265 63),(R Z6741 u74 74),(R (R Z7784 u105 105) u116 116)⟩⟩,⟨⟨(R u76 Z184 76),(R u127 (R u79 Z1599 79) 127),Z4791,(R (R Z7114 u74 74) u110 110)⟩,⟨(R u79 Z645 79),Z2295,(R Z5310 u124 124),(R Z7239 u82 82)⟩,⟨Z980,Z2978,Z5970,(R (R Z7550 u88 88) u118 118)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z3495,(R (R Z6763 u82 82) u122 122),(R (R Z7819 u105 105) u110 110)⟩⟩,⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),(R u38 Z1880 38),Z5068,(R (R Z7151 u74 74) u122 122)⟩,⟨(R (R Z720 u74 74) u110 110),Z2364,(R (R Z5372 u32 32) u96 96),(R (R Z7274 u82 82) u110 110)⟩,⟨Z1046,(R u63 Z3128 63),(R Z6238 u88 88),(R Z7639 u110 110)⟩,⟨Z1305,Z3680,(R Z6828 u122 122),(R (R (R Z7851 u110 110) u118 118) u122 122)⟩⟩,⟨⟨(R Z375 u6 6),Z2016,(R (R (R Z5146 u32 32) u96 96) u124 124),(R Z7177 u82 82)⟩,⟨(R u79 (R u76 Z785 76) 79),(R u49 Z2598 49),(R (R (R (R Z5538 u32 32) u90 90) u96 96) u112 112),(R Z7350 u116 116)⟩,⟨Z1087,(R (R (R Z3229 u110 110) u118 118) u122 122),(R Z6594 u118 118),(R Z7706 u105 105)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z3762,(R (R Z6872 u105 105) u118 118),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1481,Z3823,(R (R Z6883 u118 118) u122 122)⟩,⟨(R u70 Z394 70),(R u38 (R u36 Z2031 36) 38),(R Z5202 u107 107),(R Z7191 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u36 Z2667 36),(R Z5563 u90 90),(R Z7404 u88 88)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R u127 Z3249 127),(R Z6648 u118 118),(R Z7717 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),Z1546,Z3875,(R (R (R Z7092 u74 74) u88 88) u116 116)⟩,⟨(R u79 Z550 79),Z2050,(R (R Z5247 u32 32) u96 96),(R Z7218 u82 82)⟩,⟨(R (R Z969 u81 81) u115 115),Z2872,(R (R (R Z5740 u32 32) u96 96) u107 107),(R Z7503 u88 88)⟩,⟨Z1188,(R u127 Z3292 127),(R Z6748 u82 82),(R (R Z7796 u118 118) u122 122)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R u36 Z1771 36),(R Z4823 u90 90),(R Z7120 u74 74)⟩,⟨(R u79 Z657 79),(R (R Z2343 u105 105) u110 110),(R (R Z5336 u90 90) u112 112),(R (R Z7246 u82 82) u118 118)⟩,⟨Z985,(R u63 Z3024 63),(R Z6022 u118 118),(R (R (R Z7564 u88 88) u116 116) u118 118)⟩,⟨Z1294,Z3538,(R Z6779 u88 88),(R (R Z7828 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R u38 Z1927 38),(R (R (R Z5104 u32 32) u90 90) u96 96),(R (R Z7157 u74 74) u122 122)⟩,⟨(R u79 Z743 79),(R u63 (R u15 Z2421 15) 63),(R (R Z5456 u32 32) u96 96),(R (R (R Z7281 u82 82) u105 105) u118 118)⟩,⟨(R Z1070 u81 81),Z3177,(R Z6294 u88 88),(R Z7669 u110 110)⟩,⟨Z1366,Z3697,(R Z6854 u118 118),Z1366⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1496,Z3842,(R (R Z7042 u74 74) u82 82)⟩,⟨(R u1 Z415 1),(R u36 Z2037 36),(R Z5206 u124 124),(R (R Z7199 u82 82) u116 116)⟩,⟨(R Z887 u50 50),(R u38 Z2767 38),(R (R Z5581 u90 90) u112 112),(R Z7442 u118 118)⟩,⟨Z1155,(R u127 Z3254 127),(R (R Z6702 u116 116) u118 118),(R (R Z7728 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1550 u96 96),(R (R Z4269 u32 32) u96 96),(R Z7100 u74 74)⟩,⟨(R u108 (R u76 Z609 76) 108),(R (R Z2079 u100 100) u102 102),(R (R (R Z5264 u32 32) u96 96) u112 112),(R Z7227 u82 82)⟩,⟨Z973,Z2884,(R (R (R Z5747 u32 32) u96 96) u112 112),(R (R Z7511 u88 88) u122 122)⟩,⟨Z1195,Z3417,(R Z6752 u82 82),(R (R Z7804 u105 105) u110 110)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z4855 u32 32) u96 96) u112 112),(R (R Z7125 u74 74) u116 116)⟩,⟨Z669,Z2351,(R (R Z5352 u32 32) u96 96),(R (R Z7264 u82 82) u122 122)⟩,⟨Z989,Z3086,(R (R Z6158 u74 74) u116 116),(R Z7611 u122 122)⟩,⟨Z1298,Z3575,(R Z6799 u88 88),(R (R Z7832 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),Z2001,(R Z5114 u90 90),(R (R (R Z7168 u74 74) u110 110) u118 118)⟩,⟨(R u79 Z748 79),(R Z2476 u44 44),(R (R (R Z5462 u32 32) u96 96) u124 124),(R (R (R Z7290 u82 82) u116 116) u118 118)⟩,⟨Z1076,Z3197,(R (R Z6386 u88 88) u110 110),(R (R Z7674 u105 105) u110 110)⟩,⟨Z1392,Z3733,(R Z6862 u122 122),Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1506,Z3854,(R (R (R Z7049 u74 74) u82 82) u110 110)⟩,⟨(R (R Z482 u12 12) u42 42),(R u38 (R u36 Z2042 36) 38),(R Z5223 u90 90),(R (R Z7203 u82 82) u88 88)⟩,⟨Z940,Z2806,(R (R Z5605 u32 32) u96 96),(R Z7471 u116 116)⟩,⟨Z1174,(R u127 Z3261 127),(R Z6736 u74 74),(R Z7774 u118 118)⟩⟩,⟨⟨(R u76 Z172 76),(R u63 (R u15 Z1573 15) 63),(R (R Z4773 u32 32) u96 96),(R Z7109 u74 74)⟩,⟨Z618,(R Z2107 u42 42),(R Z5303 u112 112),(R (R Z7235 u82 82) u116 116)⟩,⟨Z977,(R u49 Z2920 49),(R (R Z5751 u32 32) u96 96),(R (R Z7540 u88 88) u105 105)⟩,⟨Z1235,Z3489,(R (R Z6760 u82 82) u110 110),(R (R Z7814 u110 110) u122 122)⟩⟩,⟨⟨(R u70 Z276 70),(R u36 Z1837 36),Z4880,(R (R Z7144 u74 74) u122 122)⟩,⟨(R Z697 u6 6),Z2358,(R (R (R Z5369 u32 32) u96 96) u112 112),(R (R Z7269 u82 82) u116 116)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z3097 u44 44),(R Z6186 u82 82),(R (R Z7629 u110 110) u122 122)⟩,⟨Z1302,Z3613,(R Z6817 u122 122),(R (R (R Z7842 u105 105) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),Z2007,(R (R (R Z5142 u32 32) u96 96) u107 107),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨(R u79 Z757 79),(R u49 Z2518 49),(R (R (R Z5534 u32 32) u90 90) u96 96),(R (R Z7317 u88 88) u116 116)⟩,⟨Z1081,(R (R Z3225 u118 118) u122 122),(R Z6434 u110 110),(R (R Z7686 u116 116) u122 122)⟩,⟨Z1398,Z3759,(R Z6867 u118 118),Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1519,Z3863,(R (R Z7082 u74 74) u88 88)⟩,⟨(R u15 Z531 15),(R u38 Z2046 38),(R (R Z5231 u90 90) u112 112),(R (R (R Z7212 u82 82) u88 88) u116 116)⟩,⟨(R Z964 u81 81),(R u127 Z2841 127),(R (R Z5729 u32 32) u96 96),(R (R Z7486 u116 116) u118 118)⟩,⟨(R Z1180 u88 88),(R u63 Z3267 63),(R (R Z6744 u74 74) u110 110),(R (R Z7785 u105 105) u118 118)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u49 (R u1 Z1675 1) 49),(R (R Z4802 u32 32) u96 96),(R (R Z7115 u74 74) u116 116)⟩,⟨(R u79 Z646 79),Z2300,Z5311,(R Z7240 u82 82)⟩,⟨Z981,(R (R Z2989 u42 42) u50 50),(R Z5974 u88 88),(R (R Z7551 u88 88) u122 122)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z3496,(R Z6765 u88 88),(R (R Z7820 u105 105) u116 116)⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R Z1919 u97 97) u102 102),(R Z5069 u112 112),(R (R Z7152 u74 74) u105 105)⟩,⟨(R u15 Z727 15),(R u38 Z2368 38),(R Z5393 u112 112),(R (R Z7275 u82 82) u116 116)⟩,⟨Z1048,(R u63 Z3140 63),Z6242,(R Z7641 u118 118)⟩,⟨Z1306,Z3682,Z6831,(R (R (R Z7852 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u70 Z380 70),Z2025,(R (R Z5147 u32 32) u96 96),(R (R Z7185 u82 82) u116 116)⟩,⟨(R u79 Z786 79),(R u49 Z2610 49),(R (R (R Z5539 u32 32) u90 90) u96 96),(R (R Z7394 u110 110) u122 122)⟩,⟨Z1089,(R u63 Z3237 63),Z6604,(R Z7711 u122 122)⟩,⟨Z1452,Z3763,(R (R Z6878 u110 110) u116 116),Z1452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1482,Z3829,(R (R (R Z7039 u74 74) u82 82) u88 88)⟩,⟨(R Z404 u88 88),(R u38 Z2032 38),Z5203,(R Z7193 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2706 49),(R (R (R Z5573 u90 90) u107 107) u112 112),(R (R Z7408 u88 88) u116 116)⟩,⟨Z1129,(R u127 Z3250 127),(R (R Z6662 u105 105) u116 116),(R (R Z7719 u105 105) u110 110)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1547 u90 90) u96 96),Z3880,(R (R (R Z7094 u74 74) u88 88) u122 122)⟩,⟨(R u79 Z555 79),Z2066,(R (R Z5260 u32 32) u96 96),(R (R Z7224 u82 82) u116 116)⟩,⟨Z970,Z2875,(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124),(R Z7505 u88 88)⟩,⟨Z1189,Z3317,(R Z6749 u82 82),(R Z7797 u105 105)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z1785,(R (R Z4827 u32 32) u96 96),(R Z7121 u74 74)⟩,⟨(R u79 Z658 79),(R (R Z2344 u105 105) u110 110),(R Z5337 u90 90),(R (R Z7247 u82 82) u122 122)⟩,⟨Z986,(R u63 Z3025 63),(R Z6026 u122 122),(R Z7584 u110 110)⟩,⟨Z1295,Z3545,(R Z6790 u116 116),(R (R Z7829 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R u38 Z1932 38),(R Z5107 u90 90),(R (R (R Z7159 u74 74) u105 105) u110 110)⟩,⟨(R u79 Z744 79),(R u127 (R u79 Z2443 79) 127),(R (R (R Z5458 u32 32) u96 96) u107 107),(R (R (R Z7287 u82 82) u110 110) u116 116)⟩,⟨(R (R Z1072 u81 81) u117 117),Z3194,(R Z6338 u116 116),(R Z7670 u116 116)⟩,⟨Z1369,Z3706,(R Z6857 u105 105),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1497,Z3847,(R (R Z7044 u74 74) u82 82)⟩,⟨(R u65 Z446 65),Z2038,Z5207,(R (R Z7200 u82 82) u118 118)⟩,⟨(R Z888 u50 50),(R u38 Z2769 38),(R (R Z5583 u90 90) u112 112),(R Z7459 u118 118)⟩,⟨Z1167,(R u127 Z3256 127),(R (R Z6706 u116 116) u122 122),(R (R Z7729 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1552 u90 90) u96 96),(R (R Z4271 u32 32) u96 96),(R (R Z7104 u74 74) u116 116)⟩,⟨(R u108 (R u76 Z610 76) 108),(R (R Z2080 u102 102) u112 112),(R (R Z5265 u32 32) u96 96),(R Z7230 u82 82)⟩,⟨Z974,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R (R Z7519 u88 88) u116 116)⟩,⟨Z1198,Z3418,(R Z6753 u82 82),(R (R Z7805 u105 105) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),(R (R Z4856 u32 32) u96 96),(R (R Z7126 u74 74) u118 118)⟩,⟨Z671,Z2352,(R (R Z5365 u32 32) u96 96),(R Z7265 u82 82)⟩,⟨Z990,(R Z3092 u44 44),(R (R Z6166 u74 74) u122 122),(R Z7612 u105 105)⟩,⟨Z1299,Z3579,(R (R Z6802 u88 88) u110 110),(R (R (R Z7837 u105 105) u110 110) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z2002,(R (R Z5116 u32 32) u96 96),(R (R (R Z7169 u74 74) u110 110) u122 122)⟩,⟨(R u79 Z749 79),(R Z2477 u44 44),(R (R Z5463 u32 32) u96 96),(R (R (R Z7291 u82 82) u116 116) u122 122)⟩,⟨Z1077,Z3200,(R (R Z6390 u88 88) u116 116),(R (R Z7683 u110 110) u118 118)⟩,⟨Z1393,Z3735,(R Z6863 u105 105),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,Z3858,(R (R (R Z7050 u74 74) u82 82) u116 116)⟩,⟨(R (R Z483 u12 12) u42 42),(R u38 (R u36 Z2043 36) 38),(R (R (R Z5224 u32 32) u90 90) u96 96),(R (R Z7204 u82 82) u88 88)⟩,⟨Z948,(R u63 Z2815 63),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z7472 u118 118)⟩,⟨(R Z1176 u88 88),(R u127 Z3263 127),(R Z6737 u74 74),(R Z7778 u110 110)⟩⟩,⟨⟨Z173,(R u127 (R u79 Z1595 79) 127),Z4781,(R Z7110 u74 74)⟩,⟨(R u15 Z622 15),(R Z2108 u42 42),Z5306,(R (R Z7236 u82 82) u118 118)⟩,⟨Z978,(R u49 Z2921 49),(R (R (R Z5752 u32 32) u96 96) u124 124),(R (R Z7546 u88 88) u105 105)⟩,⟨Z1236,Z3491,(R (R Z6761 u82 82) u116 116),(R (R Z7815 u116 116) u118 118)⟩⟩,⟨⟨(R u70 Z287 70),(R u38 Z1873 38),(R Z4898 u112 112),(R Z7145 u74 74)⟩,⟨(R u70 Z705 70),(R u38 Z2362 38),(R (R Z5370 u32 32) u96 96),(R (R Z7271 u82 82) u122 122)⟩,⟨Z1023,(R u63 Z3125 63),(R (R Z6218 u82 82) u110 110),(R (R Z7631 u116 116) u122 122)⟩,⟨Z1303,Z3620,(R Z6825 u110 110),(R (R (R Z7849 u110 110) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z2009,(R (R (R Z5144 u32 32) u96 96) u112 112),(R (R Z7174 u82 82) u88 88)⟩,⟨(R u15 Z762 15),(R (R u49 Z2524 49) u50 50),(R (R (R (R Z5536 u32 32) u90 90) u96 96) u107 107),(R Z7331 u122 122)⟩,⟨Z1083,(R (R Z3226 u110 110) u122 122),Z6570,(R (R Z7687 u118 118) u122 122)⟩,⟨Z1409,Z3760,(R Z6868 u122 122),Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1534,Z3866,(R (R Z7083 u74 74) u88 88)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u36 Z2047 36),(R Z5232 u90 90),(R (R (R Z7213 u82 82) u88 88) u118 118)⟩,⟨(R (R Z965 u81 81) u115 115),(R u127 Z2852 127),(R (R (R Z5730 u32 32) u96 96) u124 124),(R (R Z7497 u88 88) u110 110)⟩,⟨Z1183,(R u63 Z3269 63),(R (R Z6745 u74 74) u116 116),(R (R Z7791 u110 110) u116 116)⟩⟩,⟨⟨Z194,(R u49 (R u1 Z1678 1) 49),(R (R (R Z4815 u32 32) u90 90) u96 96),(R (R Z7116 u74 74) u118 118)⟩,⟨(R u79 Z647 79),Z2319,(R (R Z5316 u32 32) u96 96),(R Z7241 u82 82)⟩,⟨Z982,(R (R Z2990 u42 42) u50 50),Z5978,(R (R (R Z7553 u88 88) u105 105) u110 110)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z3498,Z6768,(R (R Z7821 u105 105) u118 118)⟩⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u102 102),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z5077 u32 32) u96 96),(R (R Z7154 u74 74) u110 110)⟩,⟨(R u15 Z731 15),(R u63 (R u15 Z2411 15) 63),(R (R (R Z5420 u32 32) u90 90) u96 96),(R (R Z7276 u82 82) u118 118)⟩,⟨Z1051,(R u127 Z3153 127),(R Z6282 u116 116),(R Z7642 u122 122)⟩,⟨Z1307,Z3683,(R Z6835 u110 110),Z1307⟩⟩,⟨⟨(R u70 Z383 70),Z2028,Z5186,(R (R Z7186 u82 82) u118 118)⟩,⟨(R u79 (R u76 Z789 76) 79),(R u36 Z2653 36),(R (R (R (R Z5540 u32 32) u90 90) u96 96) u124 124),(R (R Z7395 u116 116) u118 118)⟩,⟨Z1091,(R u63 Z3241 63),(R Z6616 u110 110),(R Z7712 u105 105)⟩,⟨Z1470,Z3765,(R (R Z6879 u110 110) u118 118),Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1490,Z3830,(R (R Z7040 u74 74) u82 82)⟩,⟨Z406,(R u36 Z2035 36),(R Z5204 u112 112),(R Z7195 u82 82)⟩,⟨Z875,(R u49 Z2707 49),(R (R Z5577 u90 90) u112 112),(R (R Z7409 u88 88) u118 118)⟩,⟨Z1130,(R u127 Z3251 127),(R (R Z6690 u110 110) u116 116),(R (R Z7721 u105 105) u118 118)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1548 u90 90) u96 96),Z3881,(R Z7096 u74 74)⟩,⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z5262 u32 32) u96 96) u107 107),(R (R Z7225 u82 82) u118 118)⟩,⟨Z971,Z2878,(R (R (R Z5742 u32 32) u96 96) u107 107),(R (R Z7509 u88 88) u116 116)⟩,⟨Z1192,Z3352,(R (R Z6750 u82 82) u88 88),(R Z7800 u116 116)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),(R (R Z4838 u32 32) u96 96),(R (R Z7122 u74 74) u105 105)⟩,⟨(R u79 Z659 79),(R Z2345 u110 110),(R Z5339 u90 90),(R (R Z7262 u82 82) u116 116)⟩,⟨Z987,(R u63 Z3037 63),(R (R Z6114 u74 74) u88 88),(R Z7587 u122 122)⟩,⟨Z1296,Z3553,(R Z6791 u118 118),(R (R Z7830 u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R u38 Z1938 38),(R Z5110 u90 90),(R (R (R Z7161 u74 74) u105 105) u118 118)⟩,⟨(R u79 Z745 79),(R u127 (R u79 Z2447 79) 127),(R (R (R Z5460 u32 32) u96 96) u112 112),(R (R (R Z7288 u82 82) u110 110) u118 118)⟩,⟨(R (R Z1074 u81 81) u117 117),Z3195,(R Z6354 u88 88),(R Z7671 u118 118)⟩,⟨Z1375,Z3719,(R Z6860 u116 116),Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1499,Z3848,(R (R Z7045 u74 74) u82 82)⟩,⟨(R u65 Z449 65),Z2039,(R Z5208 u90 90),(R (R Z7201 u82 82) u122 122)⟩,⟨(R Z889 u50 50),(R u38 Z2773 38),(R (R Z5600 u32 32) u96 96),(R Z7465 u116 116)⟩,⟨Z1168,(R u127 Z3257 127),(R (R Z6731 u74 74) u82 82),(R (R Z7730 u116 116) u118 118)⟩⟩,⟨⟨Z141,(R u63 (R u15 Z1569 15) 63),(R (R Z4757 u32 32) u96 96),(R (R Z7106 u74 74) u122 122)⟩,⟨(R u108 (R u76 Z611 76) 108),(R (R Z2081 u100 100) u112 112),(R (R (R Z5266 u32 32) u96 96) u124 124),(R Z7231 u82 82)⟩,⟨Z975,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z5749 u32 32) u96 96) u112 112),(R (R Z7520 u88 88) u118 118)⟩,⟨Z1201,Z3452,(R Z6756 u82 82),(R (R Z7807 u105 105) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R u36 Z1824 36),(R (R (R Z4857 u32 32) u96 96) u124 124),(R (R Z7127 u74 74) u122 122)⟩,⟨Z690,(R u38 Z2356 38),(R (R (R Z5367 u32 32) u96 96) u107 107),(R (R Z7266 u82 82) u105 105)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z3094 u44 44),(R Z6170 u82 82),(R Z7614 u110 110)⟩,⟨Z1300,Z3589,(R (R Z6803 u88 88) u116 116),(R (R (R Z7839 u105 105) u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z2004,(R (R Z5127 u32 32) u96 96),(R (R (R Z7170 u74 74) u116 116) u118 118)⟩,⟨(R u79 Z751 79),Z2478,(R (R (R Z5510 u32 32) u90 90) u96 96),(R (R (R Z7292 u82 82) u118 118) u122 122)⟩,⟨Z1078,Z3203,(R (R Z6394 u88 88) u118 118),(R (R Z7684 u110 110) u122 122)⟩,⟨Z1394,Z3756,(R Z6865 u110 110),Z1394⟩⟩⟩,⟨⟨⟨Z88,Z1510,Z3860,(R (R (R Z7051 u74 74) u82 82) u118 118)⟩,⟨(R Z484 u42 42),(R u38 Z2044 38),(R Z5227 u90 90),(R (R Z7208 u82 82) u88 88)⟩,⟨Z949,(R u63 Z2826 63),(R (R (R Z5659 u32 32) u96 96) u112 112),(R (R Z7483 u110 110) u116 116)⟩,⟨(R Z1177 u88 88),Z3264,(R Z6740 u74 74),(R Z7780 u118 118)⟩⟩,⟨⟨(R u76 Z175 76),(R u127 (R u79 Z1598 79) 127),(R (R Z4788 u32 32) u96 96),(R Z7111 u74 74)⟩,⟨(R u15 Z634 15),(R Z2214 u44 44),(R Z5309 u112 112),(R (R Z7237 u82 82) u122 122)⟩,⟨Z979,(R u49 Z2932 49),(R Z5962 u82 82),(R (R Z7549 u88 88) u116 116)⟩,⟨Z1260,Z3493,(R (R Z6762 u82 82) u118 118),(R (R Z7816 u116 116) u122 122)⟩⟩,⟨⟨(R u70 (R Z294 u66 66) 70),(R u38 Z1874 38),(R (R Z5062 u32 32) u96 96),(R (R Z7149 u74 74) u116 116)⟩,⟨(R u70 Z711 70),(R u38 Z2363 38),(R (R (R Z5371 u32 32) u96 96) u124 124),(R (R Z7272 u82 82) u105 105)⟩,⟨Z1025,(R u63 Z3127 63),(R (R Z6222 u82 82) u116 116),(R (R Z7632 u118 118) u122 122)⟩,⟨Z1304,Z3672,(R Z6826 u116 116),(R (R (R Z7850 u110 110) u116 116) u122 122)⟩⟩,⟨⟨Z353,Z2010,(R (R Z5145 u32 32) u96 96),(R Z7176 u82 82)⟩,⟨(R u15 Z767 15),(R u49 Z2597 49),(R (R (R Z5537 u32 32) u90 90) u96 96),(R Z7340 u116 116)⟩,⟨Z1085,(R (R (R Z3228 u110 110) u118 118) u122 122),(R Z6586 u110 110),(R Z7703 u118 118)⟩,⟨(R u76 Z1428 76),Z3761,(R (R Z6870 u105 105) u110 110),(R u76 Z1428 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1535,Z3868,(R (R Z7088 u74 74) u88 88)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u36 Z2048 36),(R Z5234 u90 90),(R (R (R Z7214 u82 82) u88 88) u122 122)⟩,⟨(R (R Z966 u81 81) u115 115),(R (R Z2855 u115 115) u117 117),(R (R Z5731 u32 32) u96 96),(R (R Z7500 u88 88) u122 122)⟩,⟨Z1185,(R u63 Z3270 63),(R (R Z6746 u74 74) u118 118),(R (R Z7794 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R u49 (R u1 Z1679 1) 49),(R Z4818 u90 90),(R (R Z7117 u74 74) u122 122)⟩,⟨(R u79 Z648 79),Z2341,(R (R (R Z5329 u32 32) u90 90) u96 96),(R (R Z7244 u82 82) u110 110)⟩,⟨Z983,(R (R Z2991 u42 42) u50 50),Z5994,(R (R (R Z7555 u88 88) u105 105) u118 118)⟩,⟨(R (R Z1287 u81 81) u121 121),Z3517,(R Z6776 u116 116),(R (R Z7822 u105 105) u122 122)⟩⟩,⟨⟨(R (R u70 (R Z299 u66 66) 70) u102 102),(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z5088 u90 90),(R (R Z7155 u74 74) u116 116)⟩,⟨(R u15 Z735 15),(R u63 (R u15 Z2417 15) 63),(R (R Z5427 u90 90) u112 112),(R (R Z7277 u82 82) u122 122)⟩,⟨Z1052,(R u127 Z3154 127),(R Z6286 u118 118),(R Z7659 u122 122)⟩,⟨Z1308,Z3684,(R Z6836 u116 116),Z1308⟩⟩,⟨⟨(R u70 Z390 70),Z2029,(R (R Z5197 u32 32) u96 96),(R (R Z7188 u82 82) u88 88)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u36 Z2664 36),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z7399 u88 88)⟩,⟨Z1094,(R u63 Z3247 63),(R Z6624 u118 118),(R Z7714 u110 110)⟩,⟨Z1471,Z3813,(R (R Z6880 u110 110) u122 122),Z1471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12608 ok12608)
