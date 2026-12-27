import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 666607517010395144) (lf 57349)) (node (lf 88253503491431971867082756) (lf 918844286085726280) (lf 7969822193439333613606) (lf 88253503491431971867082756)) (node (lf 680003) (lf 8053424168) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 123159664590934) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 7453367386077380771848) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 810727102059282448) (lf 93464663031850) (lf 16040452267)) (node (lf 129206509478091) (lf 123156979630124) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091597) (lf 122605479264276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 878287698908119056) (lf 8707691946493453205524) (lf 10134659219)) (node (lf 134702591025317) (lf 837769590141796376) (lf 7969876248729490063420) (lf 134702591025317)) (node (lf 133605092909203) (lf 1008906383766503470) (lf 133605092909203) (lf 133605092909203)) (node (lf 134706416615604) (lf 105014769614890) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 51131384569877) (lf 10939269164) (lf 9002812838871671652388) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 963856087935975452) (lf 9002956974950468698186) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 981897974504865856) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 108858027245638) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3522857) (lf 738665111853760520) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 981897981551394894) (lf 8707745999584586399782) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1080963973643681832) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 105015977697340) (lf 1958119) (lf 1958119))) (node (node (lf 11476787339) (lf 3440987) (lf 1062924286098538504) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 1008923973939544080) (lf 882803388868755506) (lf 92484965266054652776169490)) (node (lf 59928551710789) (lf 1080963973643681836) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 860280998322323492) (lf 16040943823) (lf 16040943823))) (node (node (lf 83417800140907063963435012) (lf 100066497314840) (lf 9002893894868871446548) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 8053587992) (lf 9002956967253887303740) (lf 93696104730989123407757334)) (node (lf 7852417045) (lf 7600977391653600460852) (lf 7852417045) (lf 7852417045)) (node (lf 13872528070710259515448) (lf 1062947375842844722) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270359) (lf 918841538044854318) (lf 846766896073637924) (lf 270359)) (node (lf 1548349) (lf 7527109337371195686940) (lf 9002984000946279481426) (lf 1548349)) (node (lf 6241869853) (lf 7896134315027861192776) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 1098989367538212938) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1220741) (lf 3359031) (lf 7305676339897124077576) (lf 1220741)) (node (lf 1333096278779019272) (lf 15033983096) (lf 6789203553321033809962) (lf 1333096278779019272)) (node (lf 8486466154191170060422) (lf 131948912050216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16107995336) (lf 882780300131205128) (lf 16107995336) (lf 16107995336))) (node (node (lf 112160656146564) (lf 3441009) (lf 7748371182666264117268) (lf 112160656146564)) (node (lf 31339638579237) (lf 123155771523096) (lf 8707709980683172020280) (lf 31339638579237)) (node (lf 100949364644900102929432590) (lf 927851479636181036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952557) (lf 972882533879054372) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642887) (lf 138549404860440) (lf 8707836061681529323540) (lf 14429642887)) (node (lf 1515577) (lf 981897974504865816) (lf 945863679390908484) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9297996782744185028662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 105015977672764) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 927848737836482614) (lf 909817290856939556) (lf 1269903)) (node (lf 33538661785629) (lf 900805695434719260) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 1008919579919499340) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1004421478253002834) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 828737103596027912) (lf 11208351879)) (node (lf 1053944578863022218) (lf 7526974222785304559632) (lf 846770193803214890) (lf 1053944578863022218)) (node (lf 14564270279) (lf 123159664312360) (lf 14564270279) (lf 14564270279)) (node (lf 68726792478765) (lf 860280997248581652) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3441021) (lf 6936741465019331723284) (lf 1187857)) (node (lf 64325524299813) (lf 138546786926616) (lf 972878680488017976) (lf 64325524299813)) (node (lf 62127843434513) (lf 1080981565829988396) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 909832139229970470) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 6789167521225479897124) (lf 6107144219)) (node (lf 66524279119897) (lf 85764860084252) (lf 8707773038774536716358) (lf 66524279119897)) (node (lf 8120901719) (lf 1008918479199895610) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 1004418178778546244) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 102265521111098) (lf 6789167522324991524902) (lf 15100813469)) (node (lf 1564735) (lf 9298122869240100470812) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 8855401038958056620110) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 1098997064119607384) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 9002677715489687502856) (lf 90119)) (node (lf 88255274414894044026257412) (lf 1135017070347386952) (lf 7231970444888118886438) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 123156979630120) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 1135024762164019286) (lf 2007269) (lf 2007269))) (node (node (lf 900799099506311300) (lf 3244369) (lf 882780299929878536) (lf 900799099506311300)) (node (lf 131403384971407) (lf 9297996761853464100880) (lf 8707836073776157229098) (lf 131403384971407)) (node (lf 129207314800843) (lf 900818886352863276) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152652) (lf 972882532805312532) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 7453331363877431509012) (lf 12013723795)) (node (lf 134702859460757) (lf 927841584031383576) (lf 891816085681651772) (lf 134702859460757)) (node (lf 1089988771729391762) (lf 6863008549512073887796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 105014769713194) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164998020239958042) (lf 117658683621420) (lf 7453313358275015016484) (lf 10478164998020239958042)) (node (lf 138001394393267) (lf 1134992876326191132) (lf 1098989367538188362) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 981902372551442496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 1099000917913403462) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3375405) (lf 6936723444023752441864) (lf 1597587)) (node (lf 127005875364007) (lf 1135020368882270286) (lf 909818389563260966) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 918836583665713192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 14966030399) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3318163) (lf 9002956938666584981512) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 981863891657768976) (lf 9002920932959310135346) (lf 92487031319406406267060242)) (node (lf 59929625501773) (lf 918836583665713196) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040714415) (lf 860288694903832612) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771907383428) (lf 13086752792) (lf 909808494763917332) (lf 85771907383428)) (node (lf 101717107859607) (lf 981894675969933336) (lf 1098981670956793916) (lf 101717107859607)) (node (lf 7852466245) (lf 7896134304032744914996) (lf 7852466245) (lf 7852466245)) (node (lf 13872528070710125068344) (lf 972882535221231672) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 221199) (lf 1080959579020197934) (lf 7453367401470543560740) (lf 221199)) (node (lf 68723839311931) (lf 9297996768450533867548) (lf 1098997064119582808) (lf 68723839311931)) (node (lf 8389369933) (lf 9298086864632337252424) (lf 8389369933) (lf 8389369933)) (node (lf 9445859000902036996286) (lf 118760074313808) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 7969759126551875895304) (lf 13221666949)) (node (lf 58827026571307) (lf 1135039058432458864) (lf 9002812842170206535722) (lf 58827026571307)) (node (lf 48933166964805) (lf 927851479636181032) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 945860934235734024) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3277173) (lf 9002749779680795328532) (lf 5301739535)) (node (lf 33538661834773) (lf 2953117720) (lf 7748515317645549535288) (lf 33538661834773)) (node (lf 131405532717199) (lf 109959216431148) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 122606553104420) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 783715955829489692) (lf 6272640672762163413028) (lf 31337759285257)) (node (lf 66524279136309) (lf 1135020364117164056) (lf 1098986069003206724) (lf 66524279136309)) (node (lf 135804250415303) (lf 100063611715638) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889492573) (lf 1099000917242314812) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1564823) (lf 1135007172595253302) (lf 90166128148516) (lf 1564823)) (node (lf 95507501207548606221221916) (lf 8855355975473992138780) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140752589668512) (lf 1008923977966075980) (lf 140752589668512) (lf 140752589668512)) (node (lf 3252619) (lf 1062964973599031378) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8707691939896383438856) (lf 13356032135)) (node (lf 59927477723179) (lf 79167790317584) (lf 7305793452179133595690) (lf 59927477723179)) (node (lf 119310502109321) (lf 119854821228584) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792429613) (lf 860290892853379092) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10035389081661512728584) (lf 3383707) (lf 6789203541226405904404) (lf 10035389081661512728584)) (node (lf 103916265447603) (lf 109955994976280) (lf 945857082992246840) (lf 103916265447603)) (node (lf 62127843385361) (lf 1135026961187029036) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 972882534013272102) (lf 2007157) (lf 2007157))) (node (node (lf 10537361555) (lf 95668450738216) (lf 7453250307880231714852) (lf 10537361555)) (node (lf 66524279021593) (lf 963856087935942684) (lf 1098987168514834502) (lf 66524279021593)) (node (lf 66526426882073) (lf 1008923976758116410) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653501) (lf 107764958068804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 303139) (lf 112163272884288) (lf 7453250308979743342630) (lf 303139)) (node (lf 516143) (lf 1134992876326813724) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 981897976518230094) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 129757338239068) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 6789140484234552836104) (lf 1138821)) (node (lf 1026919682161262724) (lf 981896882039767116) (lf 7969840207837843128358) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 1080962874132037672) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1080983765390327898) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3342675) (lf 7969885227341442498568) (lf 1138699)) (node (lf 1966254) (lf 7527172381168909221904) (lf 828760193340211250) (lf 1966254)) (node (lf 8634004080183119200394) (lf 123157382332460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 81370236551188) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 1134996725959720976) (lf 846758099980615700) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 918836583665713176) (lf 909830484996472892) (lf 9002839869819446395028)) (node (lf 5973368901) (lf 837768494790950964) (lf 5973368901) (lf 5973368901)) (node (lf 16577880279) (lf 882810542271004722) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186389) (lf 131952334995500) (lf 828752497564123172) (lf 103914386186389)) (node (lf 102816351084699) (lf 810733699129049116) (lf 118753430536272) (lf 102816351084699)) (node (lf 138003407790235) (lf 131956428636224) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 972888576562495562) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 747672310303211528) (lf 4630585349)) (node (lf 1035923583015338118) (lf 117660831383638) (lf 1062940778772955174) (lf 1035923583015338118)) (node (lf 113812943986823) (lf 102262634922024) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 860277697908342792) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537279621) (lf 3178861) (lf 9003074032256896827400) (lf 10537279621)) (node (lf 133603213615283) (lf 1135030261064368144) (lf 9002983983354093436978) (lf 133603213615283)) (node (lf 15906480331) (lf 109955995140140) (lf 15906480331) (lf 15906480331)) (node (lf 1657395039200723052) (lf 882810541331480612) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 98966516703364) (lf 113260637044760) (lf 81370035126292) (lf 98966516703364)) (node (lf 135801968418983) (lf 927853678659469336) (lf 891820484533469252) (lf 135801968418983)) (node (lf 6241689621) (lf 963869284357554228) (lf 6241689621) (lf 6241689621)) (node (lf 8255135803) (lf 1062954527768805432) (lf 8255135803) (lf 8255135803))) (node (node (lf 778255) (lf 123157383241780) (lf 882795693092667428) (lf 778255)) (node (lf 68723570860077) (lf 963856087936139292) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788972978204) (lf 9298140907827865796680) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067521) (lf 14966030416) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 6936777487219280986120) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 79167790186512) (lf 828755795293700138) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 963882476215304232) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 74773166784520) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3449251) (lf 6936723450620822208532) (lf 11745239183)) (node (lf 64324987412501) (lf 109955994943512) (lf 9002893914660080746552) (lf 64324987412501)) (node (lf 1071978770998050958) (lf 112158239719468) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 1098968476817285156) (lf 8255332403) (lf 8255332403))) (node (node (lf 48932092846089) (lf 107212853215260) (lf 7231871364596804927524) (lf 48932092846089)) (node (lf 31339772715033) (lf 117655797940248) (lf 9002956971651933814852) (lf 31339772715033)) (node (lf 118211661586583) (lf 123157517107254) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 909834889686761540) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1318945) (lf 918836589504331834) (lf 8707809048879858073636) (lf 1318945)) (node (lf 139100906021045) (lf 8043708243428550230044) (lf 139100906021045) (lf 139100906021045)) (node (lf 942181) (lf 981896877006602316) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 1098993765584724050) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 7453331357280361742344) (lf 22541666230281)) (node (lf 1351139265865949220) (lf 810727101253910544) (lf 8707746001783609655338) (lf 1351139265865949220)) (node (lf 1663051) (lf 138553498501160) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 882786897200971796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187977) (lf 3506559) (lf 9002812830075578630164) (lf 1187977)) (node (lf 103915996995733) (lf 8053424152) (lf 8707836081472738623544) (lf 103915996995733)) (node (lf 12396716465226540220432) (lf 131949449314348) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121131061) (lf 1062954526560845862) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 15033720872) (lf 8707628904894762926116) (lf 12550627475)) (node (lf 12416630964) (lf 1134992876326158364) (lf 1062958370959097926) (lf 12416630964)) (node (lf 66526426767385) (lf 1135017065582231616) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153060609606975676) (lf 1062957271447494724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1351843) (lf 119859854393408) (lf 9002776811174164250662) (lf 1351843)) (node (lf 11806208975238779568160) (lf 102258474057768) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 1135030265225117774) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1099008064269221996) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 7453223270889304653832) (lf 1138823)) (node (lf 56628003282983) (lf 112161125761100) (lf 7453367402570055188518) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 100059853537320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 138553498501240) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171595) (lf 3424599) (lf 8707773004689676255240) (lf 1171595)) (node (lf 1966224) (lf 918813496874467344) (lf 9002839868166017318962) (lf 1966224)) (node (lf 44535388921925) (lf 837769590141796396) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 1098983322371915796) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004497941) (lf 10939072536) (lf 7748515297854340235284) (lf 29139004497941)) (node (lf 31339772796967) (lf 113254932676632) (lf 1062952873400860732) (lf 31339772796967)) (node (lf 7852499027) (lf 98964100087860) (lf 7852499027) (lf 7852499027)) (node (lf 16577650871) (lf 972882534818578482) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894365) (lf 837765199141748782) (lf 7305757420083579682852) (lf 12684894365)) (node (lf 9224227824150620029098) (lf 7527091322972686172188) (lf 134148203970640) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 1135039055815114816) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056431) (lf 1062960575552520266) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122437) (lf 3277107) (lf 6567806576947399835656) (lf 1122437)) (node (lf 22542605918217) (lf 1135026965952036954) (lf 972868785151868966) (lf 22542605918217)) (node (lf 118211393151111) (lf 113254932676648) (lf 118211393151111) (lf 118211393151111)) (node (lf 16108011748) (lf 860280996443275272) (lf 16108011748) (lf 16108011748))) (node (node (lf 85771571773572) (lf 3342701) (lf 6789140490831622602772) (lf 85771571773572)) (node (lf 8929061900174174208146) (lf 85766202163224) (lf 7453331383668640809016) (lf 8929061900174174208146)) (node (lf 44535523139655) (lf 15032909868) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200706640) (lf 105014366961700) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5838921751) (lf 119857706909720) (lf 945837291782946836) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1080976068271767576) (lf 7748542345840383574084) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1080962874669400116) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1004413780195098684) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 837769597188259894) (lf 7969885242734605287460) (lf 1319055)) (node (lf 68723839311925) (lf 7527172387765978988572) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 1080973869785677896) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 134148203995216) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 6936804508817045258248) (lf 9597689991)) (node (lf 129205167022219) (lf 123154966183952) (lf 8707691958588081111082) (lf 129205167022219)) (node (lf 48933703852041) (lf 1135019264605519912) (lf 48933703852041) (lf 48933703852041)) (node (lf 16846250155) (lf 1098953083654496264) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3219847) (lf 7969741118750436147220) (lf 11745222791)) (node (lf 31339638464533) (lf 119852807553048) (lf 909828285167910968) (lf 31339638464533)) (node (lf 62127843434573) (lf 113257751363628) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662547) (lf 860290894061338662) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 963877533110681628) (lf 7969741127546529169444) (lf 84628054252200188107210760)) (node (lf 35737953542169) (lf 15033368600) (lf 1062957271447470148) (lf 35737953542169)) (node (lf 9076798002144061571222) (lf 963872580610555962) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 107758515519556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214797329) (lf 981891933633462330) (lf 1062939679261425700) (lf 2214797329)) (node (lf 138551150198964) (lf 8043744272225569259548) (lf 138551150198964) (lf 138551150198964)) (node (lf 106994141370981130044981282) (lf 1135030265090900044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 122610042765400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 846751502910849032) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 981863889644126224) (lf 8707755008982864412714) (lf 11142328850567594852366)) (node (lf 99740291179273090748661770) (lf 819750793317302316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 909832138022010900) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 102265520676922) (lf 828743700665794580) (lf 5570207763)) (node (lf 134702322573461) (lf 98960341893144) (lf 9003074058645175894072) (lf 134702322573461)) (node (lf 5839151123) (lf 6862999539014284247086) (lf 5839151123) (lf 5839151123)) (node (lf 139104664461493) (lf 882810541734133802) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14698373275) (lf 98966985670700) (lf 7231925407792333471780) (lf 14698373275)) (node (lf 1531963) (lf 85766202294300) (lf 111056849076298) (lf 1531963)) (node (lf 15034163414) (lf 1080976068271767616) (lf 15034163414) (lf 15034163414)) (node (lf 1056891) (lf 108858027147334) (lf 1056891) (lf 1056891))) (node (node (lf 1351717) (lf 131954482479168) (lf 7231952430489609371686) (lf 1351717)) (node (lf 11806492703664705568800) (lf 113254932512808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 8855419057754612645974) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 6272559592575707807752) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 7748299118475156291592) (lf 90117)) (node (lf 88255274414894044227608610) (lf 981894680869027912) (lf 828753597075750950) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 138546786959400) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1135030265761988694) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869320014209028) (lf 3490127) (lf 882780299124572168) (lf 79791760605869320014209028)) (node (lf 11745419407) (lf 1008905282241593360) (lf 1062942977796210730) (lf 11745419407)) (node (lf 113813212455051) (lf 819754091852234796) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127590605) (lf 945860935041040404) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 9002839851673342902292) (lf 10403094675)) (node (lf 134702591025301) (lf 100059853537304) (lf 882808887232200764) (lf 134702591025301)) (node (lf 133605361344659) (lf 1008918478394589230) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135041812513980596) (lf 1004418177033715754) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478020867438799962132) (lf 13086752812) (lf 6936804524210208047140) (lf 10478020867438799962132)) (node (lf 94905178124558541550600218) (lf 123155771654172) (lf 972888576361168970) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 123159127375936) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007727) (lf 122608834805830) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8707601867903835865096) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 123159128072270) (lf 9002893904764476096550) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 100063611633704) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2023655) (lf 107764958093380) (lf 2023655) (lf 2023655))) (node (node (lf 13624270987) (lf 3490139) (lf 1098953083654373384) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 963849493148254224) (lf 8707746006181656166450) (lf 92487031319406406334308386)) (node (lf 59929625469003) (lf 100063611633708) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 765702102982148132) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 107214597963800) (lf 7748524305053594992660) (lf 99516339626131)) (node (lf 101717107957927) (lf 138546787123224) (lf 8707836083671761879100) (lf 101717107957927)) (node (lf 6241853509) (lf 1008918478797242420) (lf 6241853509) (lf 6241853509)) (node (lf 113643749955258445950812216) (lf 1098983324385181746) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270351) (lf 981880387217866798) (lf 8707709969688055742500) (lf 270351)) (node (lf 35738222026805) (lf 7896044218846057807900) (lf 1062964968028864594) (lf 35738222026805)) (node (lf 68725718605901) (lf 8043708267617806041160) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 1099000918181838922) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1351813) (lf 3424567) (lf 7453250292487068925960) (lf 1351813)) (node (lf 1400875) (lf 138553498820732) (lf 6936777505910978658346) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8053588008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 891787499385962504) (lf 1925227) (lf 1925227))) (node (node (lf 112160656195716) (lf 3457393) (lf 7969732111551181389844) (lf 112160656195716)) (node (lf 31339638579221) (lf 1080949679992307736) (lf 9002857885863061717048) (lf 31339638579221)) (node (lf 100949364644899552838074382) (lf 981894675969933356) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974509) (lf 972867685841567780) (lf 1974509) (lf 1974509))) (node (node (lf 14429905047) (lf 138551552344088) (lf 9002983966861419020308) (lf 14429905047)) (node (lf 35737953558581) (lf 123159127375896) (lf 972885277557784644) (lf 35737953558581)) (node (lf 119311441748167) (lf 900819985864589366) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 103360469106748) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 981884785264377910) (lf 8707773020082839044132) (lf 1564827)) (node (lf 68723570810925) (lf 7600977378459460927516) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345441441) (lf 927853681478058060) (lf 141302345441441) (lf 141302345441441)) (node (lf 3187075) (lf 115461539463250) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 7748461248061741924360) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 7600761199080276983824) (lf 7969840210036866383914) (lf 8633913991695749628042)) (node (lf 119310502125705) (lf 117655797940264) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 765693306889125908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224996691971784712) (lf 3473789) (lf 7231889370199221420052) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 98959536521240) (lf 101161244426296) (lf 64325524299797)) (node (lf 62127843418185) (lf 117655797940268) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315699) (lf 105014501179430) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644171) (lf 107212853674012) (lf 6936741473815424745508) (lf 3959644171)) (node (lf 35737953443865) (lf 810733698323644444) (lf 972886377069412422) (lf 35737953443865)) (node (lf 5973401625) (lf 918836586618650682) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180221) (lf 972885284470063172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100813457) (lf 1135009371618508858) (lf 6936741474914936373286) (lf 15100813457)) (node (lf 532543) (lf 1008926173768138780) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 963883578008715342) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 1099000919121363032) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 6125057697579801018376) (lf 155659)) (node (lf 125356406513826) (lf 927853686511222860) (lf 7305757421183091310630) (lf 125356406513826)) (node (lf 1613893) (lf 837768490630152232) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 1080987070501879898) (lf 1876165) (lf 1876165))) (node (node (lf 109960357789828) (lf 3293521) (lf 8707745983091911983112) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 918813493921579024) (lf 1062942977796309034) (lf 8781505959233624260750)) (node (lf 120410416439435) (lf 918833285130780716) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416012) (lf 972858889748545556) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14161207443) (lf 123156242235408) (lf 846758099175309332) (lf 14161207443)) (node (lf 134702322458773) (lf 123157516566552) (lf 7969885255928744820796) (lf 134702322458773)) (node (lf 1089990970752647314) (lf 819754092523339828) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 93464864456746) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020038606868) (lf 119857706909740) (lf 828752496758816804) (lf 10478164998020038606868)) (node (lf 103916399583387) (lf 6641611578635998052380) (lf 972892974139195472) (lf 103916399583387)) (node (lf 138003407855819) (lf 123159664312384) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 111057050402890) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 7231871349203642138632) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 981902379597906006) (lf 8707773021182350671910) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 981886979388424232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 12818571356) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537279627) (lf 3514795) (lf 8707836055084459556872) (lf 10537279627)) (node (lf 102816619602099) (lf 9298140877041540218896) (lf 972875381953134642) (lf 102816619602099)) (node (lf 59929625468997) (lf 123157785034796) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 860290893927120932) (lf 1974385) (lf 1974385))) (node (node (lf 98966516703378) (lf 109962102112280) (lf 9002920916466635718676) (lf 98966516703378)) (node (lf 135802102669479) (lf 123158724673560) (lf 9003074060844199149628) (lf 135802102669479)) (node (lf 5973254165) (lf 8043708256622689763380) (lf 5973254165) (lf 5973254165)) (node (lf 2056315) (lf 1004421476508172344) (lf 2056315) (lf 2056315))) (node (node (lf 778267) (lf 1135002774548742190) (lf 882795692287361060) (lf 778267)) (node (lf 33539064504365) (lf 900805692213428252) (lf 1099008059235991644) (lf 33539064504365)) (node (lf 6241755165) (lf 1008923977697640520) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 118753631862864) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 765686709618032648) (lf 13221798021)) (node (lf 58827831894059) (lf 1135039060579942512) (lf 6936804527508742930474) (lf 58827831894059)) (node (lf 40136939708425) (lf 123158724673576) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 945830694914506760) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3252619) (lf 6272640663966070390804) (lf 5301985295)) (node (lf 64325524299827) (lf 98959536488472) (lf 7969876246530466807864) (lf 64325524299827)) (node (lf 131405532684431) (lf 1135017065582231596) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 1062954526426628132) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945329673) (lf 819744752848519196) (lf 6567788577942053109796) (lf 48929945329673)) (node (lf 35737953558569) (lf 981902372551442456) (lf 7969939303522319876164) (lf 35737953558569)) (node (lf 119311441649815) (lf 1008918478931460150) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889492541) (lf 891820491177246788) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1826967) (lf 1135014320695902262) (lf 1062939679261327396) (lf 1826967)) (node (lf 95509714830349899919687724) (lf 918820093944234012) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1153045214564909216) (lf 963882478497087564) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260675) (lf 1062964968028889170) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 9002839845076273135624) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 918813493921382416) (lf 882798990822244394) (lf 59927477723173)) (node (lf 13490495625) (lf 1135026961187029032) (lf 13490495625) (lf 13490495625)) (node (lf 68726792233005) (lf 846758100181942292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023081257508872) (lf 3408255) (lf 6936777493816350752788) (lf 1225023081257508872)) (node (lf 101716973740197) (lf 112155286667288) (lf 8707809059874974351416) (lf 101716973740197)) (node (lf 12396716465226540220488) (lf 131956428636204) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 68727597867123) (lf 972868785353195558) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537361547) (lf 102265520603176) (lf 765702101975515172) (lf 10537361547)) (node (lf 94300641405253634983526424) (lf 123155771621404) (lf 9002956972751445442630) (lf 94300641405253634983526424)) (node (lf 8120901705) (lf 1135030263882940474) (lf 8120901705) (lf 8120901705)) (node (lf 139104664527037) (lf 107758515617860) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 319523) (lf 113262784528448) (lf 765703201487142950) (lf 319523)) (node (lf 1564859) (lf 95660598984744) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 9298140911126400680014) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 134153237332060) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 6936714436824497684488) (lf 1204357)) (node (lf 1368103) (lf 123158993854540) (lf 846767995585265702) (lf 1368103)) (node (lf 112713432342661) (lf 98964099989544) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9298239996915272777818) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3539285) (lf 8707754990291166740488) (lf 2885804043)) (node (lf 16107552912) (lf 1008916277358034960) (lf 7969822200036403380274) (lf 16107552912)) (node (lf 8634058123378647646346) (lf 1080962874132037676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 122605479362580) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 8707709960891962720276) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1135009369000722456) (lf 8707773033276978577468) (lf 9002857884217955877012)) (node (lf 7852466259) (lf 9297996781644673400884) (lf 7852466259) (lf 7852466259)) (node (lf 16577880247) (lf 882803389875388466) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684861595) (lf 10939727916) (lf 8707691955289546227748) (lf 12684861595)) (node (lf 138001260109995) (lf 8855247889082935050268) (lf 1062968266563715152) (lf 138001260109995)) (node (lf 1126021967331868874) (lf 15033368640) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105567) (lf 1004421477716131914) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 7969741112153366380552) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1135024766928781398) (lf 1098969576328790054) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 1135009369000722472) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175128777) (lf 738665112055087112) (lf 16175128777) (lf 16175128777))) (node (node (lf 13758505093) (lf 3195245) (lf 6125057704176870785044) (lf 13758505093)) (node (lf 6863008549520194945170) (lf 85764591550488) (lf 1098976173398655026) (lf 6863008549520194945170)) (node (lf 15906480325) (lf 112155286831148) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171728) (lf 882795693293994020) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237015) (lf 113262784528408) (lf 1062930883168305172) (lf 1237015)) (node (lf 135801968418967) (lf 963882476215304216) (lf 8707755023276515573828) (lf 135801968418967)) (node (lf 7852498965) (lf 981883682867068980) (lf 7852498965) (lf 7852498965)) (node (lf 16980599027) (lf 882810542942093372) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 123158390014004) (lf 8707745998485074772004) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 123155771818012) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1080987069293920328) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 129755190755408) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 801715505831755784) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 918813493921251344) (lf 7748461266753439596586) (lf 90068884532266470469812234)) (node (lf 48933703852101) (lf 123158993141800) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 122604674056200) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3506553) (lf 7231871355800711905300) (lf 13892722831)) (node (lf 33538930286629) (lf 112155286634520) (lf 891813886658396216) (lf 33538930286629)) (node (lf 1071978770998018190) (lf 1135019264605519916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 860280998456541222) (lf 7718199347) (lf 7718199347))) (node (node (lf 84628054144109948558278664) (lf 900827138327379996) (lf 7305658340891777351716) (lf 84628054144109948558278664)) (node (lf 66524279136297) (lf 1135024762163740696) (lf 972885277826285636) (lf 66524279136297)) (node (lf 135804116066455) (lf 900822184887844922) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 909834883244310596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830105) (lf 927843788759089210) (lf 9002956954059747770404) (lf 2214830105)) (node (lf 139100906021021) (lf 1008919576698273820) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 9298140910026889052236) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 1099000918718709842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 846751502105542664) (lf 40133852274697)) (node (lf 1433647) (lf 837748699420786704) (lf 9002893906963499352106) (lf 1433647)) (node (lf 50033081294923) (lf 131949449314344) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630434348) (lf 1004410478975811604) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1319057) (lf 3539327) (lf 6936804515414115024916) (lf 1319057)) (node (lf 134702859460787) (lf 138546786959384) (lf 9002983986652628320312) (lf 134702859460787)) (node (lf 12396716465226405969936) (lf 1135039055815114796) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566517) (lf 1098983323579875366) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 10939727912) (lf 9002776810074652622884) (lf 14698111123)) (node (lf 12416630964) (lf 810733698323677212) (lf 1098987168514932806) (lf 12416630964)) (node (lf 123709622509769) (lf 927853678659469376) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609606910140) (lf 1098986074036666436) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1368227) (lf 15033720896) (lf 8707664934791293583398) (lf 1368227)) (node (lf 11806492703664705601592) (lf 4295327784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 9298239990318203011150) (lf 1990851) (lf 1990851)) (node (lf 3277083) (lf 1099008059235991647) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 738665111048454152) (lf 1204359)) (node (lf 30239724199943) (lf 112163273244748) (lf 882796791798988838) (lf 30239724199943)) (node (lf 1026930679425286276) (lf 900819985864507432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 105013293342740) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3490135) (lf 945830694042075144) (lf 1269899)) (node (lf 1466419) (lf 7896134284241535614992) (lf 846774591849726002) (lf 1466419)) (node (lf 51132727140427) (lf 100059853537324) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194343) (lf 1098959680724262932) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946361877) (lf 10939105304) (lf 7969876226739257507860) (lf 1946361877)) (node (lf 30239992635415) (lf 117653516058648) (lf 1098981670956695612) (lf 30239992635415)) (node (lf 6241804309) (lf 1135006070465888308) (lf 6241804309) (lf 6241804309)) (node (lf 1112522164304265398) (lf 972875382422962226) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12684861589) (lf 95668450885678) (lf 7453331372673524531236) (lf 12684861589)) (node (lf 9224227824150620029082) (lf 7896026204447548293148) (lf 1099008059235991632) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 138546787582016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 1062960569982378058) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 6789167505832317108232) (lf 10000343173)) (node (lf 31338833174537) (lf 131956429054064) (lf 8707836071577133973542) (lf 31338833174537)) (node (lf 8486466157489772093634) (lf 117653516058664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131956832239816) (lf 860288693024784392) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 918820095555354756) (lf 3285391) (lf 6936714443421567451156) (lf 918820095555354756)) (node (lf 8929061901273685835922) (lf 918820090991050776) (lf 846777890384609336) (lf 8929061901273685835922)) (node (lf 61028331806795) (lf 131948912050220) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194349) (lf 945860936114782244) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 15033720856) (lf 8707809040083765051412) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 112158239719448) (lf 909834883042984004) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 1135006070466347060) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 122608163618876) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 100066497396790) (lf 8707755005684329529380) (lf 1564833)) (node (lf 35738221912093) (lf 7600959364060951412764) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 1135017065582624840) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 134155384815696) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 7231952413996934955016) (lf 10134560903)) (node (lf 837765199679471754) (lf 702640709660016656) (lf 7231970447087142141994) (lf 837765199679471754)) (node (lf 119310502125765) (lf 963883575726948392) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 860277698713649172) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3375485) (lf 8707610881700160389140) (lf 13892706439)) (node (lf 64325255864357) (lf 15032713240) (lf 7969903268128231079992) (lf 64325255864357)) (node (lf 44535523155985) (lf 1135020364117164076) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 882810541465698342) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107194376) (lf 981891931620196380) (lf 8707610890496253411364) (lf 84628054252200188107194376)) (node (lf 66524816023605) (lf 138553498501144) (lf 1098986069003305028) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 123157785083962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 122608700489796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346521) (lf 123157785894970) (lf 1098968476817260580) (lf 4362346521)) (node (lf 1135011022429913244) (lf 1008923974744850460) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892581) (lf 1135019264605880396) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1062968272133914712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 8707709954294892953608) (lf 79791760533807327459983364)) (node (lf 11142328850567594819598) (lf 123154966347792) (lf 7969903260431649685546) (lf 11142328850567594819598)) (node (lf 99740291233316286277107722) (lf 837765192095219756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507057873101) (lf 1004413777510744084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422740499) (lf 10939293760) (lf 7748461254658811691028) (lf 3422740499)) (node (lf 103916265447589) (lf 123157382332440) (lf 7305793462074738245692) (lf 103916265447589)) (node (lf 102158438020456222074355730) (lf 810743598491795502) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754148) (lf 882798991828877354) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 8043618171440365453450) (lf 100066497314860) (lf 801730898994544676) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 900805692213264412) (lf 1062960569982255178) (lf 33539064487979)) (node (lf 14564376776) (lf 112158239719488) (lf 14564376776) (lf 14564376776)) (node (lf 1056887) (lf 1004418178912763974) (lf 1056887) (lf 1056887))) (node (node (lf 29140078370853) (lf 13087211584) (lf 7305739406784581795878) (lf 29140078370853)) (node (lf 565315) (lf 117653515894824) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 981902374564741206) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 6789068426640514777096) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 666607517815701512) (lf 155653)) (node (lf 88255274378863047984037892) (lf 123158725419080) (lf 8707691956389057855526) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 95661806960680) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1080981566367072342) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174032212100) (lf 3178833) (lf 7748515291257270468616) (lf 79174032212100)) (node (lf 16040452263) (lf 810727105817378832) (lf 1098971775352045610) (lf 16040452263)) (node (lf 129207314784459) (lf 837768490630152236) (lf 129207314784459) (lf 129207314784459)) (node (lf 9298240007368016167116) (lf 945837291984273428) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013707411) (lf 107212047908880) (lf 7231970434992514236436) (lf 12013707411)) (node (lf 103915996881045) (lf 900819985864507416) (lf 8707746011679214305340) (lf 103915996881045)) (node (lf 1089990970954113218) (lf 1008919577906233390) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908639412) (lf 972882534281707562) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10478164982626875818004) (lf 112163272884268) (lf 7231952429390097743908) (lf 10478164982626875818004)) (node (lf 103916399648939) (lf 1080949679992438812) (lf 8707836091368343273546) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 113257751363648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007711) (lf 1062958370959122502) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597579) (lf 3244331) (lf 9002749773083725561864) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 123159128334414) (lf 891803991053746214) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 102258876825640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892551) (lf 115461539487826) (lf 1892551) (lf 1892551))) (node (node (lf 11476885643) (lf 3539291) (lf 945830694713180168) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 9298122862643030704144) (lf 9002893911361545863218) (lf 92487031301390908245950482)) (node (lf 51132727140421) (lf 102258876825644) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 860285396368900132) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339626117) (lf 102265520603160) (lf 9002902902068126203924) (lf 99516339626117)) (node (lf 101717107957911) (lf 918844280247222296) (lf 9002983988851651575868) (lf 101717107957911)) (node (lf 7852499033) (lf 918833288083767348) (lf 7852499033) (lf 7852499033)) (node (lf 13872496543863466033208) (lf 882810542673657912) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 778273) (lf 123156980588590) (lf 9002857874867945439268) (lf 778273)) (node (lf 35738222026797) (lf 1008908581581832220) (lf 1098993765584699474) (lf 35738222026797)) (node (lf 51133398229021) (lf 1008919579651063880) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 115455096930384) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1613957) (lf 3277113) (lf 765686708812726280) (lf 1613957)) (node (lf 32438747504683) (lf 138553499082876) (lf 7231925411090868355114) (lf 32438747504683)) (node (lf 1646665) (lf 138546787123240) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 105012487913480) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3482023) (lf 738671708923527188) (lf 1171471)) (node (lf 64325255864371) (lf 85769960259608) (lf 7453367412465659838520) (lf 64325255864371)) (node (lf 131405532717255) (lf 123158724673580) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 105014367060004) (lf 17248952557) (lf 17248952557))) (node (node (lf 963870385950048390) (lf 89620666974236) (lf 1098959680724238356) (lf 963870385950048390)) (node (lf 31339772813353) (lf 1080977167783411736) (lf 107758314192964) (lf 31339772813353)) (node (lf 135804250415315) (lf 927841584031465526) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 122608163717180) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 123157517459510) (lf 945846087204864036) (lf 1826971)) (node (lf 68723570810909) (lf 7896125283639350624284) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589668568) (lf 9298086866831360507980) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195139) (lf 115455097012306) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 7969822176946659196936) (lf 11208417415)) (node (lf 33538124898341) (lf 7895909104260166680592) (lf 846770194608521258) (lf 33538124898341)) (node (lf 13490512009) (lf 1135024762163740712) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 860285395295158292) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250851336) (lf 3539325) (lf 765693305882492948) (lf 1225023080250851336)) (node (lf 64324987297813) (lf 100059182366744) (lf 1062950674377605176) (lf 64324987297813)) (node (lf 44535388905489) (lf 123159932780588) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 91265841102886) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 1134996726765027356) (lf 7231889378995314442276) (lf 6107389979)) (node (lf 66524816023593) (lf 85766202261532) (lf 108857825820742) (lf 66524816023593)) (node (lf 66526426882121) (lf 9298077849736501100602) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719085) (lf 972885278027612228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123156108116112) (lf 1135014320964337722) (lf 7231889380094826070054) (lf 123156108116112)) (node (lf 516155) (lf 1080987066341130268) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 9298122896727891165262) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 129755190755420) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 6272631650169745866760) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 963882483530252364) (lf 7453331373773036159014) (lf 125355399856260)) (node (lf 5167980613) (lf 98960341893160) (lf 5167980613) (lf 5167980613)) (node (lf 1876133) (lf 123159933026394) (lf 1876133) (lf 1876133))) (node (node (lf 109960827576454) (lf 3342673) (lf 9002893888271801679880) (lf 109960827576454)) (node (lf 16174669969) (lf 123154966511632) (lf 6936804531906789441586) (lf 16174669969)) (node (lf 8634058124478226456770) (lf 927840484519739436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135037413930598604) (lf 1004421474092253204) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013756563) (lf 123158389719056) (lf 7748479269057321205780) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 100063611633688) (lf 8707755018878469062716) (lf 6936804533563976614036)) (node (lf 8929206034056095482002) (lf 9297978767246163886132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 122606955757610) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020239958036) (lf 15033720876) (lf 7748461263454904713252) (lf 10478164998020239958036)) (node (lf 138001394393259) (lf 6715425576528734748700) (lf 1062964968028782672) (lf 138001394393259)) (node (lf 120410684874907) (lf 1135024762163740736) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 122609103142986) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 7305658325498614562824) (lf 1409359877)) (node (lf 819750800901554310) (lf 123159664943190) (lf 945847186716491814) (lf 819750800901554310)) (node (lf 118211393167559) (lf 123157785034792) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 129755190755423) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758505099) (lf 3162467) (lf 9002983960264349253640) (lf 13758505099)) (node (lf 100617462112403) (lf 1080987065535823888) (lf 1062947375842721842) (lf 100617462112403)) (node (lf 130305886871749) (lf 1080966172666970156) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 846766896274964516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966046916740) (lf 112161125400600) (lf 945837291111841812) (lf 98966046916740)) (node (lf 135802102669463) (lf 109959216431128) (lf 891820483728162884) (lf 135802102669463)) (node (lf 7852466197) (lf 1008919578308886580) (lf 7852466197) (lf 7852466197)) (node (lf 8389615707) (lf 105015709237304) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 1135014320159031342) (lf 7748515306650433257508) (lf 188431)) (node (lf 33539064504349) (lf 918820090991345692) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369885) (lf 1008926176720928840) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 122610042732624) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3178813) (lf 8707628889501600137224) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 138551552344184) (lf 7231952432688632627242) (lf 90067113590792198824411146)) (node (lf 48933703852103) (lf 109959216431144) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846266603) (lf 972882532000006152) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3375481) (lf 6567788569145960087572) (lf 9731956875)) (node (lf 29140480991253) (lf 100059182333976) (lf 882806688208945208) (lf 29140480991253)) (node (lf 1071978770998051014) (lf 963882476215304236) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1062939679261450276) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846101) (lf 837759151358033948) (lf 6789149506826970382372) (lf 48932092846101)) (node (lf 35737953558553) (lf 123159664312344) (lf 945863680062013508) (lf 35737953558553)) (node (lf 135804250415255) (lf 1008919578443104310) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366109) (lf 891820484734795844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564815) (lf 102265520652346) (lf 1098968476817162276) (lf 1564815)) (node (lf 95509714816837451367415836) (lf 9298077833243826683932) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1062972121699680338) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3162439) (lf 7231970428395444469768) (lf 1122313)) (node (lf 1351112876580225060) (lf 123154966315024) (lf 7969876238833885413418) (lf 1351112876580225060)) (node (lf 14564270217) (lf 131956428636200) (lf 14564270217) (lf 14564270217)) (node (lf 110016824881924623630630988) (lf 1004406080929234964) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1187983) (lf 3441023) (lf 7231925398996240449556) (lf 1187983)) (node (lf 101716973740181) (lf 15032746008) (lf 9002956965054864048184) (lf 101716973740181)) (node (lf 12396576851988690042896) (lf 15033368620) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389599349) (lf 105014501277734) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550643867) (lf 13086752808) (lf 7969759141945038684196) (lf 12550643867)) (node (lf 12416630964) (lf 1080949679992406044) (lf 972886377337913414) (lf 12416630964)) (node (lf 5973286937) (lf 981894675969933376) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606975724) (lf 122608700588100) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 352291) (lf 117658683621440) (lf 7969759143044550311974) (lf 352291)) (node (lf 1564855) (lf 98959536521256) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 1080987069696573518) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 134148203995228) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 7231862342004387381256) (lf 1335429)) (node (lf 30239724216359) (lf 123158994116684) (lf 8707709970787567370278) (lf 30239724216359)) (node (lf 1026932878649893058) (lf 1135006070465789992) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547845) (lf 131956428701808) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3359063) (lf 9002902895471056437256) (lf 2885902347)) (node (lf 16107552912) (lf 7896125277042280857616) (lf 828760194145517618) (lf 16107552912)) (node (lf 8634058124478159274122) (lf 98964099989548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1062954525352886292) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 89620666875928) (lf 9002857866071852417044) (lf 1220629)) (node (lf 9002857885867424645268) (lf 109955995140120) (lf 972880879511273532) (lf 9002857885867424645268)) (node (lf 5973368853) (lf 927840484519837748) (lf 5973368853) (lf 5973368853)) (node (lf 16577781975) (lf 1004413779524010034) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805813397) (lf 138549404860460) (lf 9002839860469435924516) (lf 10805813397)) (node (lf 138001260044443) (lf 810733702887145500) (lf 1098997064119550032) (lf 138001260044443)) (node (lf 999919527894007962) (lf 138553498501184) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105535) (lf 111057050501194) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 8707610875103090622472) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 123159933378650) (lf 8707809049979369701414) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 109955995140136) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175112393) (lf 1004392885984198664) (lf 16175112393) (lf 16175112393))) (node (node (lf 13758603409) (lf 3244397) (lf 6272631656766815633428) (lf 13758603409)) (node (lf 8929061901273753084066) (lf 85764859985944) (lf 9003074055346641010738) (lf 8929061901273753084066)) (node (lf 129756131049668) (lf 113254932676652) (lf 129756131049668) (lf 129756131049668)) (node (lf 13577380161132323242064) (lf 891802892548751396) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3691192343) (lf 117658683621400) (lf 1098959680724140052) (lf 3691192343)) (node (lf 135801968320663) (lf 981896874993221656) (lf 9002902928456405270596) (lf 135801968320663)) (node (lf 7852302357) (lf 123157382889524) (lf 7852302357) (lf 7852302357)) (node (lf 16980599019) (lf 882808887433527356) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 107214464286772) (lf 9002893903664964468772) (lf 1319067)) (node (lf 35738221977645) (lf 85769960554524) (lf 35738221977645) (lf 35738221977645)) (node (lf 778331) (lf 123158725066824) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 129749620613200) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 8707664918298619166728) (lf 4764803079)) (node (lf 102816082649227) (lf 927820693310210064) (lf 7969822195638356869162) (lf 102816082649227)) (node (lf 44535120437257) (lf 1080976068271767592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1062954524547579912) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3539321) (lf 747678907372978196) (lf 11745222795)) (node (lf 33538930286613) (lf 113254932480024) (lf 7969885253729721565240) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 123159127375916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 860285396503117862) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210772) (lf 927831143905607708) (lf 7453232293481722200100) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 123159932780568) (lf 8707836088069808390212) (lf 66524279136281)) (node (lf 9076798002144061571270) (lf 918836583665762362) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 1004413780731969604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830097) (lf 927848738104918074) (lf 972867685640241188) (lf 2214830097)) (node (lf 139100905971869) (lf 8855364982673246896156) (lf 139100905971869) (lf 139100905971869)) (node (lf 942183) (lf 1080987069562355788) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 118760074346584) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 7748479262460251439112) (lf 40134926016521)) (node (lf 25841409253391) (lf 79169132527632) (lf 891806190077001770) (lf 25841409253391)) (node (lf 99740291233317385855918146) (lf 1135039055815114792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824868412175078228012) (lf 891794096455729172) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 89620667195420) (lf 7231952420594004721684) (lf 1204243)) (node (lf 99517816152213) (lf 95661806960664) (lf 1062950674377703480) (lf 99517816152213)) (node (lf 1728595) (lf 138546787581996) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 1098969576328912934) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12550627467) (lf 138549404860456) (lf 6789203550022498926628) (lf 12550627467)) (node (lf 1515702) (lf 819740897712635932) (lf 945866977925791818) (lf 1515702)) (node (lf 123159866687688) (lf 963882476215304256) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548161054703804) (lf 1098986069003329604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400995) (lf 15033983040) (lf 9002812839971183280166) (lf 1400995)) (node (lf 96718788228421268288241696) (lf 109955994976296) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 1135020364117508174) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 1099008066416705644) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 7748371176069194350600) (lf 1335431)) (node (lf 56628540203047) (lf 1135019269370642508) (lf 7748515307749944885286) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 918834384642424872) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 105015306608690) (lf 7449927719) (lf 7449927719))) (node (node (lf 1400971) (lf 3359067) (lf 972852292208951304) (lf 1400971)) (node (lf 32439284441139) (lf 8043708236831480463376) (lf 9002857882564526833714) (lf 32439284441139)) (node (lf 59928820162635) (lf 918834384642424876) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194319) (lf 1099000914557960212) (lf 16175194319) (lf 16175194319))) (node (node (lf 3556974613) (lf 13086588952) (lf 882786896999645204) (lf 3556974613)) (node (lf 65424633258023) (lf 15032909848) (lf 7969939299124273365052) (lf 65424633258023)) (node (lf 7852417093) (lf 1008916279773954100) (lf 7852417093) (lf 7852417093)) (node (lf 66528305946681) (lf 105015306584114) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 846764701413228692) (lf 107214061174830) (lf 846766895268331556) (lf 846764701413228692)) (node (lf 9224227824150619963546) (lf 837755296893321244) (lf 972892974407680082) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 1008918480139419720) (lf 6241869901) (lf 6241869901)) (node (lf 2056383) (lf 1062972121162809418) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 6936741458422261956616) (lf 11074084997)) (node (lf 31338833158153) (lf 131956429316208) (lf 1062940778773053478) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 119852807749672) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15436906696) (lf 860290892048072712) (lf 15436906696) (lf 15436906696))) (node (node (lf 112159850840196) (lf 3375473) (lf 7231862348601457147924) (lf 112159850840196)) (node (lf 1482805) (lf 927827290380009496) (lf 7969840217733447778360) (lf 1482805)) (node (lf 61028197556295) (lf 8053588012) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 945846088077295652) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 15033983000) (lf 9002956945263654748180) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1135019264605519896) (lf 8707773037675025088580) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 837769590544482358) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 1004418178241675324) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826977) (lf 107214598045750) (lf 909817290051633188) (lf 1826977)) (node (lf 68723839311917) (lf 8043681221830785957916) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 7896134317226884448332) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 972892981051457618) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 7305739390291907379208) (lf 11208302727)) (node (lf 1053944579064422562) (lf 6862891436130552741904) (lf 7305757423382114566186) (lf 1053944579064422562)) (node (lf 13490512069) (lf 123159127375912) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 738671709124853780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 3391869) (lf 9002758786880050085908) (lf 13892968591)) (node (lf 64325255864341) (lf 131948911853592) (lf 8707773031077955321912) (lf 64325255864341)) (node (lf 62127843434569) (lf 981902372551442476) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880275) (lf 882796792805621798) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 123156242333724) (lf 9002758795676143108132) (lf 1269787)) (node (lf 31339638497305) (lf 131949449314328) (lf 9003074065242245660740) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 1135009369000771642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 945863686705791044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346513) (lf 123158390063162) (lf 9003074047650059616292) (lf 4362346513)) (node (lf 138551150198940) (lf 8855401011470265925660) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 8043744299713359953998) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1062968266563772504) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 9002857859474782650376) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 1080943082922672144) (lf 8707773023381373927466) (lf 11745452199)) (node (lf 99740291233317385788735498) (lf 900815587817930796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127639757) (lf 105013293219860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422773267) (lf 119857706909763) (lf 7969822183543728963604) (lf 3422773267)) (node (lf 103916265447573) (lf 1080962874132037656) (lf 7453367414664683094076) (lf 103916265447573)) (node (lf 133605361377491) (lf 9297969756748374245422) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 891817740988891178) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 102265520603180) (lf 801730899799851044) (lf 1286173)) (node (lf 67624059232299) (lf 918820090991181852) (lf 1098989367538090058) (lf 67624059232299)) (node (lf 123159866687688) (lf 1135019264605519936) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056879) (lf 972886377539240006) (lf 1056879) (lf 1056879))) (node (node (lf 24741763391493) (lf 138549404860480) (lf 7453313359374526644262) (lf 24741763391493)) (node (lf 581699) (lf 15032746024) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9298140915524447191126) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 6936642379230459625480) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 8707529810309797806088) (lf 548869)) (node (lf 88255274414891845003001860) (lf 109962102505544) (lf 9002839861568947552294) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 900815587817930792) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 9298239994716249522262) (lf 1941733) (lf 1941733))) (node (node (lf 900799099506311300) (lf 3211601) (lf 7969876220142187741192) (lf 900799099506311300)) (node (lf 131403384971431) (lf 837748699823554576) (lf 972870984175124522) (lf 131403384971431)) (node (lf 120410282221707) (lf 98960341893164) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399416036) (lf 1004418175557320724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 918823943845543952) (lf 7305757411287486660628) (lf 14161191059)) (node (lf 134702859460773) (lf 918834384642424856) (lf 9002893916859104002108) (lf 134702859460773)) (node (lf 981902380672499858) (lf 1008926174976098350) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 972870984376451114) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 113260637044780) (lf 7305739405685070168100) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 85769960390684) (lf 1062960569982353482) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 1135020364117164096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 1098987168514957382) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3309867) (lf 6272640657369000624136) (lf 1335443)) (node (lf 100617059360903) (lf 113260637388878) (lf 8707755006783841157158) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 900822184887795752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892519) (lf 118760074371160) (lf 1892519) (lf 1892519))) (node (node (lf 13624369291) (lf 3277149) (lf 8707809033486695284744) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 1008926172962832400) (lf 9002902918560800620594) (lf 92487031319405306755432466)) (node (lf 59928820162629) (lf 900822184887795756) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 1004400584444756004) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 10939269144) (lf 7748542319452104507412) (lf 810733704834072708)) (node (lf 135802102669491) (lf 927851479636181016) (lf 1062952873400959036) (lf 135802102669491)) (node (lf 6241853461) (lf 9298077846437966217268) (lf 6241853461) (lf 6241853461)) (node (lf 13872528070710259286072) (lf 945860937456959544) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 221207) (lf 123158389964846) (lf 7305793448880598712356) (lf 221207)) (node (lf 35738222026781) (lf 8855274910680699322396) (lf 1062968266563747928) (lf 35738222026781)) (node (lf 68725718605853) (lf 927851482454802504) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 122609640030288) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 7748398197666958622728) (lf 11074183301)) (node (lf 25841543503883) (lf 131954482544752) (lf 801734197529428010) (lf 25841543503883)) (node (lf 44535120453701) (lf 918844280247222312) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 74773166686216) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3539313) (lf 8707601874500905631764) (lf 3154255887)) (node (lf 33538661834789) (lf 1134992876326060056) (lf 882806687403638840) (lf 33538661834789)) (node (lf 113813078204559) (lf 1080973869248479276) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105585) (lf 90166329573412) (lf 2105585) (lf 2105585))) (node (node (lf 31337759301641) (lf 89620667007004) (lf 9003074038853966594068) (lf 31337759301641)) (node (lf 31339772813337) (lf 113257751363608) (lf 1062957271447371844) (lf 31339772813337)) (node (lf 119311441748119) (lf 123157516648502) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732019261) (lf 1098981670956818492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1237135) (lf 123158390030390) (lf 972867685371740196) (lf 1237135)) (node (lf 68723570745373) (lf 1008918477186629660) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709958062240) (lf 8043744298613848326220) (lf 123709958062240) (lf 123709958062240)) (node (lf 3219847) (lf 122609640112210) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 828737104401334280) (lf 13355901063)) (node (lf 59926403964965) (lf 9297861653864642740240) (lf 8707709972986590625834) (lf 59926403964965)) (node (lf 14564270277) (lf 123159932780584) (lf 14564270277) (lf 14564270277)) (node (lf 62129722466349) (lf 860288693830090772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023081257508878) (lf 3359103) (lf 9002776801278559600660) (lf 1225023081257508878)) (node (lf 93091568025198314593222676) (lf 4295327768) (lf 1098979471933440056) (lf 93091568025198314593222676)) (node (lf 62127843418129) (lf 1080983764853276716) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056519836713138) (lf 945860936248999974) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85232590957988797898440714) (lf 1135014318951071772) (lf 7305676355290286866468) (lf 85232590957988797898440714)) (node (lf 66524816023577) (lf 918820090991149084) (lf 1062958370958999622) (lf 66524816023577)) (node (lf 48934106505241) (lf 1008919578711539770) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719037) (lf 1004421477313478724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1335331) (lf 109964249595968) (lf 7305676356389798494246) (lf 1335331)) (node (lf 516151) (lf 1135030261869674524) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1008926177123582030) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 129749620613212) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 6567779555349635563528) (lf 1106053)) (node (lf 1026919682161262724) (lf 981896879892283468) (lf 846767994779959334) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 123157382332456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1135030266030424154) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960827576452) (lf 3227987) (lf 891787498379329544) (lf 109960827576452)) (node (lf 1425552) (lf 1134986279256588304) (lf 7231952437086679138354) (lf 1425552)) (node (lf 8043708269824413548682) (lf 963869282075574316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399366860) (lf 105013293318164) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14161240211) (lf 1080953530431176720) (lf 7969840197942238478356) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 102258876825624) (lf 7969903270327254335548) (lf 9002857885867424759972)) (node (lf 6241853523) (lf 837768491032854580) (lf 6241853523) (lf 6241853523)) (node (lf 7986667575) (lf 1062954526829281322) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361557) (lf 15033983020) (lf 7969822192339821985828) (lf 10537361557)) (node (lf 138001394393243) (lf 6862999529118679597084) (lf 1098993765584617552) (lf 138001394393243)) (node (lf 138003407855771) (lf 123159932780608) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 1004418179181199434) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 7453232278088559411208) (lf 2483101701)) (node (lf 1035927981531652258) (lf 123159665205334) (lf 91265639776294) (lf 1035927981531652258)) (node (lf 127007486189767) (lf 1080966172666970152) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 666607518017028104) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758603403) (lf 3342691) (lf 1062924286098636808) (lf 13758603403)) (node (lf 133602945179827) (lf 123154966970384) (lf 1098976173398556722) (lf 133602945179827)) (node (lf 13758980293) (lf 1135009369000722476) (lf 13758980293) (lf 13758980293)) (node (lf 70926084186193) (lf 882795691482013732) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 810733704834072708) (lf 112163272884248) (lf 972858889278717972) (lf 810733704834072708)) (node (lf 100617327796375) (lf 1135017065582231576) (lf 7969885260326791331908) (lf 100617327796375)) (node (lf 7852499013) (lf 927840487338524724) (lf 7852499013) (lf 7852499013)) (node (lf 8389615675) (lf 122607895281720) (lf 8389615675) (lf 8389615675))) (node (node (lf 778263) (lf 819754099167117364) (lf 7969876235535350530084) (lf 778263)) (node (lf 33539064438813) (lf 927827290380304412) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718491165) (lf 981894677983346760) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 6376095824) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 9002776794681489833992) (lf 1006706695)) (node (lf 90068884532267570048622626) (lf 702640708586242064) (lf 7305739408983605051434) (lf 90068884532267570048622626)) (node (lf 44535120453641) (lf 1135017065582231592) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 972852292678778888) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3424633) (lf 6789149498030877360148) (lf 9731956871)) (node (lf 64324987412517) (lf 4295295000) (lf 8707746009480191049784) (lf 64324987412517)) (node (lf 999912930287337614) (lf 123158993141804) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 1098983323445657636) (lf 7986896947) (lf 7986896947))) (node (node (lf 31338296188937) (lf 89620667170844) (lf 6936723459416915230756) (lf 31338296188937)) (node (lf 66524816023607) (lf 1080981565829988376) (lf 8707809066472044118084) (lf 66524816023607)) (node (lf 135804116164807) (lf 1008926175512969270) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 1004411581708681284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627507527822) (lf 107214866481210) (lf 945846087875969060) (lf 8191210140627507527822)) (node (lf 103916399665309) (lf 7896134290838605381660) (lf 103916399665309) (lf 103916399665309)) (node (lf 876645) (lf 1008926176989364300) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1098993770618060882) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666164743) (lf 3211591) (lf 7305757404690416893960) (lf 22541666164743)) (node (lf 1351139265865949226) (lf 79172890591248) (lf 882798991627550762) (lf 1351139265865949226)) (node (lf 972888033719779464) (lf 15033368616) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630956) (lf 882810540257738772) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805715081) (lf 3473791) (lf 801722102901522452) (lf 10805715081)) (node (lf 134702591025331) (lf 131948911886360) (lf 972878680756518968) (lf 134702591025331)) (node (lf 101553901283135817486237712) (lf 138553498501164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727597867061) (lf 122606687322150) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698127515) (lf 112161125400616) (lf 765702102780821540) (lf 14698127515)) (node (lf 12416630964) (lf 85769960357916) (lf 8707836089169320017990) (lf 12416630964)) (node (lf 8120901657) (lf 109959216431168) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131196) (lf 1062957277017636932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 117660831105088) (lf 8707628905994274553894) (lf 417827)) (node (lf 1564847) (lf 100059182366760) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 123159127720014) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 134155384815708) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7305649318299359805448) (lf 1597573)) (node (lf 25841275035655) (lf 1080976071694614604) (lf 7305793449980110340134) (lf 25841275035655)) (node (lf 918844288368394372) (lf 837769590141796392) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547813) (lf 1135039062526099568) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3408215) (lf 909801896888844296) (lf 5033517067)) (node (lf 16107552912) (lf 1008918476381323280) (lf 8707691962986127622194) (lf 16107552912)) (node (lf 1679437) (lf 1135006070465789996) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1062930883168428052) (lf 7449731119) (lf 7449731119))) (node (node (lf 29138736029715) (lf 107212852920344) (lf 882786896194338836) (lf 29138736029715)) (node (lf 1499191) (lf 112155286831128) (lf 103360267681852) (lf 1499191)) (node (lf 6241804357) (lf 123157382430772) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 1004418177570586674) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638229) (lf 810743601377476654) (lf 7231970443788607258660) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 9297969746852769595420) (lf 129749620588624) (lf 7010609527555859234970)) (node (lf 1126021967331868826) (lf 131949449314368) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056439) (lf 122609103241290) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 9002758780282980319240) (lf 4630814725)) (node (lf 31338833174565) (lf 123159933640794) (lf 9002956955159259398182) (lf 31338833174565)) (node (lf 127008023109831) (lf 112155286831144) (lf 127008023109831) (lf 127008023109831)) (node (lf 131956832239816) (lf 860278797419986952) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 13758603397) (lf 3309933) (lf 6567779561946705330196) (lf 13758603397)) (node (lf 8929043885775664726162) (lf 837755296490422296) (lf 7231970454783723536440) (lf 8929043885775664726162)) (node (lf 1695823) (lf 117653516058668) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723024) (lf 1004413778584485924) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5838675991) (lf 117660831105048) (lf 7969939277134040809492) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 123158993141784) (lf 909834882237677636) (lf 7010591510958326464662)) (node (lf 12544308438262711205908) (lf 1135030263480287284) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16980599003) (lf 1004410481660166204) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 1135006070465912884) (lf 891802891542118436) (lf 1319063)) (node (lf 35738221977629) (lf 1134992876326354972) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 1135030264822464584) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 129757338239056) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 9002812823478508863496) (lf 4765048839)) (node (lf 129205167055019) (lf 963849490866044944) (lf 828755796099006506) (lf 129205167055019)) (node (lf 48933166948361) (lf 112158239719464) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 1062924286098661384) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3187075) (lf 7748380189865518874644) (lf 13892706443)) (node (lf 64325524332597) (lf 117653515862040) (lf 8707755016679445807160) (lf 64325524332597)) (node (lf 44535523156041) (lf 1080977167783411756) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 860288695038050342) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252196339615170568) (lf 927848736091652124) (lf 747687703466000420) (lf 84628054252196339615170568)) (node (lf 35737953542185) (lf 131956428636184) (lf 9002983993249698086980) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 927843783054721082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 107757508788287) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346525) (lf 963872585778118714) (lf 8707836070477622345764) (lf 4362346525)) (node (lf 103916332548252) (lf 927827293198991388) (lf 103916332548252) (lf 103916332548252)) (node (lf 942187) (lf 123158993502284) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 118753631895640) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 7969840191345168711688) (lf 40134926082057)) (node (lf 61026049810471) (lf 900799095143497744) (lf 7969885246033140170794) (lf 61026049810471)) (node (lf 99739700883462732043010058) (lf 138546787581992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623227781164) (lf 1004411578487455764) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3422724115) (lf 100066497421366) (lf 7305739396888977145876) (lf 3422724115)) (node (lf 134702322573477) (lf 819754091852234776) (lf 1098979471933538360) (lf 134702322573477)) (node (lf 6107619411) (lf 6715425586424339398702) (lf 6107619411) (lf 6107619411)) (node (lf 139104664576181) (lf 846770194809847850) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14698111115) (lf 95668450738220) (lf 6936777502612443775012) (lf 14698111115)) (node (lf 1515700) (lf 837755296490553372) (lf 972888576092667978) (lf 1515700)) (node (lf 123159866687688) (lf 123158993141824) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609204256956) (lf 1099000917779185732) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1466531) (lf 131952334995520) (lf 6936804525309719674918) (lf 1466531)) (node (lf 11806492703664705601568) (lf 112155286667304) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1008926177660452950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 6051198663690790535176) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3506473) (lf 7969732104954111623176) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 963883583041880142) (lf 7969876236634862157862) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 123157516566568) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 105015709261880) (lf 6912794663) (lf 6912794663))) (node (node (lf 1663115) (lf 3391835) (lf 74772965359624) (lf 1663115)) (node (lf 63225610018867) (lf 1008919575892967440) (lf 7305793456577180106802) (lf 63225610018867)) (node (lf 51132458688581) (lf 123157516566572) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 860278799299035172) (lf 16175194287) (lf 16175194287))) (node (node (lf 3557007381) (lf 95668450738200) (lf 8707745989688981749780) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 131948912050200) (lf 945859282015502396) (lf 93696104730989123407855638)) (node (lf 5570600981) (lf 900818889574252596) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070710259515480) (lf 122607492628530) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 270363) (lf 918829992434565166) (lf 7969840206738331500580) (lf 270363)) (node (lf 9224227823600260169882) (lf 7379535384781250838556) (lf 8707836095766389784658) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 918844283200045128) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 1098989372571549770) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7231889363602151653384) (lf 13221568645)) (node (lf 1333096278779019300) (lf 15033720952) (lf 9003074048749571244070) (lf 1333096278779019300)) (node (lf 8486430125394151096454) (lf 15032909864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16108011720) (lf 882810539452432392) (lf 16108011720) (lf 16108011720))) (node (node (lf 112160656195722) (lf 3408241) (lf 738671708118220820) (lf 112160656195722)) (node (lf 33538930286643) (lf 963856087935844376) (lf 846777891189915704) (lf 33538930286643)) (node (lf 100949364644900102929465358) (lf 138546787123244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974511) (lf 1004418176631062564) (lf 1974511) (lf 1974511))) (node (node (lf 12282159239) (lf 13087211544) (lf 972858889547218964) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 963883575726948376) (lf 9002920942854914785348) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 837769594302578742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 972882535489667132) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 918841538581725238) (lf 7969903257133114802212) (lf 1269911)) (node (lf 68723839311901) (lf 1008916278163341340) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 8043708269816829296716) (lf 1827031) (lf 1827031)) (node (lf 141304157569248) (lf 972892974609006674) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 7453313342881852227592) (lf 13355786375)) (node (lf 1053937981793255562) (lf 702640711002193936) (lf 7453331375972059414570) (lf 1053937981793255562)) (node (lf 110514274869385) (lf 113257751363624) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 860278798225293332) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 6789167512429386874900) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 8053391384) (lf 945857082321141816) (lf 33538661720085)) (node (lf 44535523123217) (lf 123159664312364) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 891817740720455718) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959660571) (lf 123158389817372) (lf 6567806592340562624548) (lf 3959660571)) (node (lf 66524279119913) (lf 1135039055815114776) (lf 909835981749305414) (lf 66524279119913)) (node (lf 1777753) (lf 9298059835337991585850) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 945863680263340100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805813393) (lf 1080966176089964602) (lf 6567806593440074252326) (lf 10805813393)) (node (lf 138551150149788) (lf 963856090218020892) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990885) (lf 1008923978100293710) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 1098997069152944216) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 7305793433487435923464) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 1134986279256424464) (lf 972870983906623530) (lf 11745452175)) (node (lf 120410416455883) (lf 918829986595848236) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 81370236452884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570453523) (lf 15033720899) (lf 828743701471100948) (lf 5570453523)) (node (lf 134702859493557) (lf 98964099989528) (lf 882808886426894396) (lf 134702859493557)) (node (lf 120410953375891) (lf 819750793988456494) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754100) (lf 909832139498405930) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 33537319477269) (lf 102259078152236) (lf 8707664933691781955620) (lf 33537319477269)) (node (lf 32439015923739) (lf 927827290380140572) (lf 945866978596896842) (lf 32439015923739)) (node (lf 15034163400) (lf 963883575726948416) (lf 15034163400) (lf 15034163400)) (node (lf 1056863) (lf 1004421477447696454) (lf 1056863) (lf 1056863))) (node (node (lf 55528357437477) (lf 138551552344128) (lf 828753596270444582) (lf 55528357437477)) (node (lf 614467) (lf 131948911886376) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1080987070233444438) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 7231790284410349322248) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p37079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b441a68c1a960b0d8c58250d98e6e1dc26a1cb151a860d4461a450988121422869d0d3243e14d486c50d38a5a14a486950d7a982435c29a921ca983148428e90d2a97f075c1d3815f030d52f6290934c912f057c2db94b909ee227444f88e911be1fd444b8187034214faa5dc6070c791fee42f87faa973059439884f70b0d52de39c8398883743148d690bd0a3646c201fc03f083552d6313863c8d3715bc2b08b4c8d331a6c34c85f6983305a401548cf91a2233a566d4b518322b3c1a78acc98330d9c1aa8c18a96b0da41a98365160552ce3138638a96300ec0424619850a1afc148420d8c320832a57c83510c152b689093570a2a4d42a55d14526b6147c9d254a98f1e1e5c3b64c23874e30c2284c6e50a112c366118b0ca46f16fc38a84330ab5488e86e92370a3e488a990d1152642147c983450982221422a53c4070cb617daa52c04127f535265ac8c6f00e22aba1cdc3eb0735308e6a48363069a308a6a4cc4306a23522586cb0d15be0d2c59054a3820e142aa50c017003e0212a4fc01b010952762df85bb0af1526e2de85bf0a0918be317862b0f510a960f782a4a93310240838508a92f1ce41cd50c5a92e430428b90c4a92f14c428f91cea92b35ec5e583a71ac550c63dc9430a92710242844b05960a0d2c58a47db91521f6a045c03b0115524699a933f09724d22a47c1f30c4e08ba1cec3eb073952361f587390739522e32d80a904c1172e3de85caa91315c46d545678ad2159c6da5487a076437c0a59254a90b1ebc3ac486983da025c129404383e2010a107c8a910d1012e30c804b041d1fa645487e884231b1c35f87a88087010c108420d80960832a41c1e129031e6c3c685c8a79718c49e5547f823e061aa3ec6070c4e030a115c79d0f3208ac14544d18b76034c268547b918a230c35b54798d2a0fa40638278917f1ebc39686630b461d6c35a88dd11be22faa3bc7b107e9519e0f8830b28cd51d61fd84a70bfa103aa39c5fb0e9e19d2a38c823100d51be3068607236551b620285c10b7e110aa35c09704a120d646b8834a8d351a433286671bb151a6667866319dd519e023820ea3f347e411e823b22a147e68fc823923095196a3286030bfe4d72a32d1b30bf646d2a31c1110a190c7e1f3831ea8c300c4207807b28bf1f5c431545d8062103aa2dc40500c60374221423183e601a41428230a8b3027c247545782de05ac24754558b7e1a3c0158169039d514e429882d91d220b23fbc8df0fed030e39a87330bed02fe05f8011018551460f98230a89f027c24853cb83e64f2aa26c65709221234011873b0bed512e11c91caa893420c85084a1212d511e3048638a88b06a407354438e6e1dcaa20c1610b1145be2e080dd22dd50fe04f8492a87b181c3278688a8771834a1cc043041950de1f382150d2a09ec0d68320a86b01049f4802aa8670fac3a094318d321ea2a17c5bd07d61d0c3d4542d8c3e015c214542b847250a6102942780fa509640487d791b21f5aa11c0f101094bbe30492f30c164bbc9655421820a01040cd8126a83f1ce43d4541d8f721db245ad40d10151f263e488b50ce1506e3e18860a83319143385417807203c405e541583d20b841328208a82702e40c78195039d50462078675281f2194a06c8cb116903be0cc80ef0171502e38c814306754bbe29792ee90ef21dc46b8860a81300640088088a80f1b0435d87a8a80b180c1728208a8071c640a18558a80305649ffc72711a71fc445588d2a7fb11b4046420b8e6e165a098c60d041504ae098801302554fee04e80b8811f07c40fa900c811b023c007808ca7f316ec2e553f7813e193c24885c109a61e443cc86bb0ee21a129f8c40727e119de313832900ca08ca339c6770b9e19ca9fad3e9024d4fce32284a30ce94fc632d80a909214fbe201846708354fb604e827d04bd4fae093802127d203cc05c53e9820604040e753e78aa61c6a8b7c6a909a11dde134916e882f100c20b47758eea1e343bb53df80ce00aa9e2c1f705f24f12003c00700064f7a40cc5c109a11f4e3e9881890e722a443953e584fa0a4a9f1c78b0d6e239c47488bc90db235c43b441d880610723e1c7c310d94f6620193d8a7c3191c32291689047235c411486f85fa0dda41cc7c710f11f363e688388f8f1f1c43753df8c8a11e29eec4030835205646c8814a7b7182430591b4a7b3185420e412f820a04ba9ebd0bd230a0bf48cb420d83e20832409c8d7102520de0f8860d0419209641b88cb10494f560f88210a7a307c49e853d3820e04ba9e8c60d04211f8e46287e28d1f04f40a0802a8d171a3c2ee868aa79f04fc09d802aa79b1cdc0b78596a79701a411947058b7a11fc26843f787c60fda37fc7050bbe1bfa9e4d3c927960d841a48b02a7974f246a4834716414f261ad834306b22c329e3c4ab213d4f1608286db056d4f0e0b5816f09254f0697b82e123214efe297851725d94ef61918370840b07a4102528da7764ef494653b3a7664efc15f82d322f54efe94d82c123394ef69de91a505824a729ddd3bb05ae0afc1699180a77b0b1416d9176a51b4a349ddd3bb05960b848ba53bba32a0b1c94c528da3064a3416792c2a77313746e053b789ca135c54f53b589c613646d253b3a522462c16392baa763018403281cea75b01149d653af808204ba9d6c4af0839) (ReplayFast.packedGroup 6 0x157c0e88d1915fe0d8ca61807110ae1fbc08d815a82a71fb40a954e98c26010aa70c16f0b31231e4638d34a9bb01d407448c7a9ba34e41d087bb1a763464a7088c729d153b63188440a9d353a435954e1a9c253eca6e8d190f7634ec69c8c13074253f468f84e929d953f60f085c70abe15cc57f8d3106c6076c09b88d110ae1fbc0ac807129d953eea6e87bb07bd53e63968588a9ef2e5468c8c1315fe0ddc0958363023616b487f54e1a9c234d2463c8c710ba537c0ed8afea9c3304c69c94dd1a4a1eec69d86631a322bfc1bb83630b521a2c97a54dda9c25374a7ac0b505315376a6e8d34a9e711fc2cc54f1916a19d2a6ed4b9150a304c69c8d19172a075c1d094e310ae1fbca78885b0fca5372a78c5c90b8a078c2af8aff150a0d8c03884e902b2347c09b85731a6153be3c186b0a9db02d454254eb88fe45baa74c6651929539e23f94e582f21d0c2cc46b98236061a359c6b90efa1acaa71c1d729bd538669a8d251a72304ca70945d172953861d094b9150a075427394dd0fc6216468c94df8f6e0fdaa6ec0eb00e22bfaa6dc7e510b553664158858a9af034c38254d58c1218f2a69c09f0181534639b8598a99f217446347ed8fee1fb2a66c1d302360632a61c36307e152e60f185c88fe31fc442d54ada8820222a3ec1610e5a13dc2c354778d2e09eaa35c6250c7951863968586a8bb07842e4544d83c24fe29e8c04727a1510602c805b039d50c63038638a85706cc45647e781ce1ad43f388c6a82b1a742695413807202e4a08c0190109501630394b2a7ef10b42ad53ed819203a29f5c1110dca0ae2586c60727ed2b3602093ea912f168444b48f38082504a478c3fb282123be0f994c291db0feca3048eb805e50aa474cc1b2959237e2da94b891bb1cd4a1848d9959a2c3246bc1f328f923461f1947691970feca2e48c58c9251aa455c5b5288122a601994049147180ca0a40ef807203ba42fc407289911f60fa93ec854307bc150420183d208021fcc3e307f109e61f48278849f07b4127425383da094a128c1ed04a110a61ff847c88470ff421143e787fa10a2190c3e70641088e0f58222844307ac110421f83d6087a112c1eb044909ee1f4827a88f30ffc23c420783d2081a101c1e9040509360f6824c841307a410442a983de0aa2153c1ef054d0a8e0f782a287eb0f8c1fa43f387c60fca1f8c3e307e1103e1fd840e884b0ff4212442787fa109a215c3fd085513ee20084fa8b1316d42c444bf8b7212fa2c2c5b50b091ff642f87fc90bb217c42e482190be20823f3c85f0fcd06ce45581b28ff322ac3fc48839156220a428c8ab11451f9645587e48fe322ac3f8400d90a20032408c85110211f7642887dc907b214441e47cf91521f3a445c8a91115230e46288c290632314418482b918a20aa41fc8d1107d226646888989177237c46e489f91be227a424c8df1091200e47488028fa323a43e8489d91d2227244ac8e9112922064748880908f23a4423484191d221020b3c8bb02cd232645d88c8914f22ec453484f9176213a422c8bb10892226465888890f7232c43d488791b2221a2ecc8d70bb11f0646b87c08f1723bc3c548e791e61e2a457c8eb0f1522b6478878a900b23b43c5480391ce1e2a2ecc8ad0bb1200645785d88367200c0d947fd900a06ca3f9c80103651f463fe81b282cf1fcc0b3400d8fa200323e7c7cf00191f2e3e5800c8f8b1f1400647c18f820032a65c04908390e061f2838087070f941c145878b6a161a29fc5b70a7d15062db8540898716e426144c18b7213029dcc4e3277111de1ff847688f70ffc23d447587fe11d2a5bc3eb296d00fe201803e841716f410545cb8b76172aa53c1f5294d525e1f59496a9471024a51546f8c1651ba434c64910d108ae06c822aa8af101ca2b5459880e5162a31c6e528c550fe203943e826307c4098544f880e513aa16c3fd2859532630593eea7b718349ed428b87de0a2a26ac5c109a9096e0fa825a84bf07d412f425d83ea09729d6c4072759106620184188b2716f42c944158806105224ac4070929123e203848e891b101c24644cf8b82133a266c5c10999134e2e084d286730fb419c433d87da0cf219fc3ed067d14162048504873f0fac1cf439987d60e621cbc3eb072d08ce0f98232845f07cc117423583e608d2130c1f504c10ace0fb82b2856f07dc15b450d88121432283c4090a0d08b60f9822c88831014220455d8b7e15722adc5bf0ab515662df8558866f0fb419b433b87da0cea15dc1f705750ad60fb82b4857307dc15c426383ea098a221c405088510fe202843e8877101421d443d880a10f2248c4070921124e20384928a17102428545558b7e15522abc5bf0aad1c1634e87048b3716f42cd45978b7a165a2cac5bd0b2916662de8598a787101c9e145c78b76171a2e2c5bb0b8917262dd85c89a8710146a154c78c2650e2a4dc4092935522e0fa948aa8cf185ca33404b83e2012aa01c5bf2805502e1f6940a8cef07cc33b54c580924f623f7c8d10fdd530e3138232846318c411847ff8ffe06caa60c6090c724d2e2f386fc903b234440e489b9156226a421c8d11085488e1de8c94a1af435c911521d8cf219fc2fb4d4380d218c422140d581b203540154c1b9836144c29685292231306e60d85210a3a446a60dd1370a6a4d2a582cd43160a)) (q (ReplayFast.packedGroup 6 0x503433a55b78c8e56dc76955c7a81a19baae2c4b308310016001800504a6209415355bda8763a7c13582652b79570e078828eab830fac1f795b0ab7f011c41b55bd9de23b4ca96c3eb07de54b2addc19b07ad56e636d82b4ab6f0fac1f786430c8a098c0548ee0ab6b1b64aac55b38a865262ad7c54308c233de312844088d3041c09642c58c2a0b0e234803e85670b1476a82b305850b16ad78e9f07da0b14161c3ed07de0b0c67b83eb1a12320c1228ed32b63027412d55afaabe012c76d8ef327a214d472f55ab88d656ba161c3ed06da0b0cad58ed6ab5f182c01f55ad8db2528aad5d5ab06960d4457c55ab95960d34606546787da0db2161c2b31daa0fb41618e9f058b0b04ad542c385663b541f682c31de60b14ad542c385663b541f694671cbe0b0cad5c36d1dad0ace1f583ed056a0acc69d85df0db6004c72f93d51de60b9474f55878ad2561aad4c84110a554360ee950cab4f36cc6d284e115255696a8d82048a0314042ae46df8dc61b7a3adc72f0eb5568e87c92e705ca462aad0c0330401567e0f185caab3b06e440c553f819654faa81c81909a61224a81559b805e08f430182db2b3301fcacbd425040d4f7e0e7810b27bd56569ff8154ab2705e43a18596819b0334067802aab231eec2e4558fa9b60fe2ac6c15f0e5e0e02ac5c717067d56260f193f88e1f1c3c09c8320aa670f1c1229532ab0f04dc385853ea9134f3c01582ad067550d604e81f5286951a6834814b2201159e2b3946919d5385e1aa81350e1a0c822b3d4691c2e19ac6ea45658ace2d6459585651699159e2b394891c0156166768cc50ae22bb2ac1c1430ab9560638587228217043c08581ceaaff2bcc3318aee96bf199c5af4aaf955e136c6f7557d87d605b40e7555b81b61a74aad557b82da0e72abcc16f090a1662abbc0732a9955d635480dd09a554161d282452a0955ce4248854aae30274ab854d9a9b209baab8c65104bd09e6a298278a91b0f4ca46556f848a0e941378829105620b442c82790efa0fdaab6c16d292d55ae36d8700aa13214c1fc547f82c21684a3f46419a6205e4a84839c8c7f18fc2ed8640a88b07543f287f9288955a601c80b8aabb014c111551f80e60562a41c65904c14c7e396875a9097212c0c3522382760cda69dc105056534e60a1855a9a6b102420385949a6705b40ce4d31890e05dc2cc4d2f88fe347a3f6c7ed030534960b981ce9a3f1e343c88d198b3234460e08818992b541c0c4484b8ff2212a3f9c7ef0fe53066a838758950b010405c458782c2161a4dac1c10b31209e3e788268f571b242ec47338e661eacaaa8d34918f170426981cf086230623d5c7ab24461cca3d5cd390e66231c3d58a851a6a02d469289b52a9e34ea4dac7450d16198c2d493268f571ccc64a88c7136a139c27484e11a4a34d468f8d2f03c2553ca4185c90b8e34ec3d585731a3234c40ee83f710b62144a8f8d330e5a13dc2cf931f0b0e237ca31815d07363442911d2232aba34eaab3c0d30d3a10b42695519aa320fe2ab2d3e90259488e9118d18aaa300eca20802aa6034c948878535260153de01d94eba8820212399c7331a6a078c2e487bb29d5484e83c9213047246825cac7ef10ae0fe257fc62d08811ccea7580bf150a34644638aff1a721ee43994aff972a325446389b509d2138469a8d1f1a5e1eec2e485c5036a15cc57f812b1a62046ca798d330b4213dc8889139074e518ca4b8d10a9e71cdca7954eba9ee34ea67dd07b242a08e48d14c95a9d6557467d94eb016a349468c8c95118e34ec1de9550aac705e41cd55618bba17b4380555f8c2e010aa75ccfb29d6547469a550984be096c32d9508a9d753ac69d55518cd6555c98c54eb972a231c64a83c72aa133eea758cfb2abb553c69a555b8862134aa88c26724c133eea758c95150a231c69d8d1903ba1ec41de95112a1a33ec0648d2f22de34d40f085c90f7a34e4332931909621a2aaabc6c30d1553ae46394eb1a76555c69c87b9017e1cce34087730eea1cccaacc6090e01555e64a8a85172a07543558d19052a0eec3db950d017e06a406495531a5e45bc23f85a11a6553ae5ca94eb1a3155560f0952eaaa70fdc0c495378ff2216aa75ca8503aa304c42d87f90fca0efca9b80e7288a33ec06485af0b4e34bc69294eb1a6555462d693168fcf198c3f3554f8f765172a2ac0b128a954c60af953082d705a40b5802aaa630ecca98554d826a0562aa5c6d9293155260e7832f051552360b6948caa8f1e3c3cb8772aa8b1eec39c8772aa87220425f55418e221ea2a9fc697097d1b7e36f87a8aa7b1a5c13c553b808e4f523f3c0c70d2a1f9aa9cc15f074e0622609c3bf182554de06380e6aa6b1e7c145553382be54c63978382aa5f1ef42e4552d8ca20972a95c40d266d54a630a93dcaa4f1ec4a92c3f70eb6548e45d8854aa4309141c1551f82de53ca20bc045082d54763dd94b8aa37204443545898e6211cc2c455198fe20562a8bd3cf067954563a1859aaa27046c0aa5511818e5432a87c041017554361fb950ba9b6039aa84c1790b31541e3fd88e4918f231c69a550582ca1cc41c155018c4e5402a81c42f0bed540602e9450a88b51140c454ff833e0e0aa7ec7bd297153ee3139450a98704dc0ac4c138f620fda463c8c70f7a304c1d0945d172a52e42e285c9150a) (q (ReplayFast.packedGroup 6 0x386c0f583e10c8e094c40080950da20f2433783cb079a1edc0eb942a9d8b183c258864f0d190f263a98e8e82cf0dec42783c903b61ec41fc885b10a606cc40180fd012a1cb40b34e49806e181415e8e39100e20d441180f71d8a09941bd82a1054e175c767824e82430af41f58e4902413b3e159821507d62fc2762d5c11d7714c47844e3987de081c1048e39051d34266848e659cca14c478e4d09858e342472d851f0a6a14c47678605006e0fac7628ebb04d6191425082091016503433a8c850752321a767d52d1e113aee7f88fc91e1e1b6475d95f09d8b3c2476a95f12ac23e7a75dc5dd0e01396eae08e609a130b1c15983eb07da0fbc6054cf990ba2352605c37b19f2302c6844af584963ac457a8e5b28ce3aa2605c2151815396e7788e5b1d520c0c7674ea5854e20f44004ea18f6a350639188d510ba0fe269fc7b507f134f664c8caf98f608545f84c83877e32ba1edc30907b52bd66418af52bf60fac0cd83dc99072bd475282b306320fac1f68eab2b823a841bd8d3d1a820ef464c4af595ea3a94159831906823aec7558c831a7e57e2641c2bf05660c641f583ed1a12342c1d28c829a7f3aac75283eb07da0c341878d3f2bfa0deca968ea09d773b6c75d8ec507aa580418495faac030d04188804127a7041c0944ec59db63aec76285311cb601049e94af5abf62bd475282b306323b3cafe95f8abff17742f686fa971b0fac1f68d091a160e9c5c655fd80823b2c3ce87950386041c36c850b1d8a166476a8ea12bfa1dcc18493d383364f4aafec3eb07da1bfc1848eab0ea60dec6a04b018c121bea57acea515ea2c02afdcef11cb52c067528b011d9f3b3c2978ec496030acc18c8b012bf33aec76dc5171d892c06307952d1d420fac1f686d90df61dac755837b16012bd6a968ea105660c641f583ed06ce2bd469e824519351f4e3e9886a84975764125943b1d623aecafc95fb1d9e0be476d55fb84965764a1d8eb10a3a3aeaafcd5d907d60fb469d8ebb1db63ac2afbc3eb07da1b6c17b82b49dd3204c1104edb8a3e396a125d5d90536092c30286031eba3b6c7b982f91cde146c7b4424b84963ba2afac0132bdf008405e53c58c8e19c2793c019017939261df8c2484974f141258e492bb23a0c28b8e8e9c930acc793823701c24f1401b95d905b2081c40787db2b32147c0788e489e4f4f1412595ef2bb2568428f8f26abdf57647418e672bde147474c55ef87d60fb436d82ef056938e6ae082b304720fbc07882911c721b0c1338e54a78b092caec8f5d1cde3ba429080e105364f1401982b31db63dcc1778f25046e081c40787db2b3203c471f559980a6052403c53c5857a0b9476d4fcf87de301636182948497576415983eb07da4f14acc8d3b0d9217b415e82ed05e23f3c7ae8f731e4a3cccaf88401046e3be41328203100e203c406880b0fb62324a0695ef1c7e00bc1258f3304ca3dcc1f782950d561b0cafa8f6e84970acc029881307d60fb40708079180a092c1a6836719320ea437a424b856607ac1f583ed1936329410e824b0bb1301615983ef043e0d3460255f58e9e191c3374fcf87da4f14aec8fceabe7177c2f3863cabe30fac1f7825c9f9f3f3c28e852f1f853f3e7e785171fd5117e258845eabdf0fbcae148b5916a19c241cc83908f157b600793dca7df18249f755eb8ea64fcaadec2072a36103aadcc19b018156de30786fb0bda1a12accc3eb07da041415d542591a60552798c64f289d3bc62988ec49ddb015403f4ee78066052411e95989dc717b437e4ee18ed61c0a76fc20f11953b6e1f583ed1ee656e47884ed986e23cc276ac3eb07de196c05482629d3f3a7c6e442b388f60aca769c64908f13a7e6eb8569166d397ea1282049c6f4edc6d284db152511ee1f683ef291d117e327943e85673b5472f8ed91db60acc024841d1db2182c76d42b39db23b6ca1d8e9f092e12cc77885ff2b6e56f4159886d11623b4c33a42b39db23b6ca1d8e9f056612cc77895b703861e7425785991dc200bc71b8003092e3b8c7768ed51cbe11e423d84b90b023b7c773845f2946177c01f42b39db23b6c15984b31de157a622f803e85673b6476d8eed28763a7c15982bd095e3b84ade93f31da757041338ed2a7e717fc10488b527e556f67768ed51cbe0acc3a687532bd13bce00c80ba9dd30fbc1474ed99dda3b642528ee29db350ec74f80370c0a3bb476a8e5f05660af429185170a5e3ba47738ef306121b6476c95b32b7a3b7c104880f041e103c2238ee2abd33b641848ef2aaaf54dc0c34ed782a201fa76aced51de614cc7764ed59daa50ec74f803305660af43ce87950376070c76b8eed0a62149c76d8ee90c2a0b0caab880f0fd204842d093ad0b3217245aa55e780be1102af1c0970c9211ea76bced72b430fb41ba4ed79dae05240a68e371dd20b1476d85311dd9555e71b943b1d3e00cc15982bd07da578caab95a1047a0dd476b55e588ce18faaabd43b1d3e17fc77895bd1db21dac2599556abc750ec74f82b3057a082410395bd047a3b6417f8ed699ff0ecc6524af587da0fbc67f835515e95786259841cabbf182423395dd808a4f72aedc6d90df53b5607c80f71dce3b54aecc3eb07da575e08886e5057557563278684aba7182cae8c4670829573e30595cd808a1072ae5c6c30521532602494c8ab93) (ReplayFast.packedGroup 6 0x519e18194669827075c60948c583da2312454c1e9115100f601e8836accf034ca0a53cd8b7a4f32b32c037081d534e02284af29a5598e2fa85f30d1e00ac21a855aacc3120c06b84ceacbf017c231808a9a731c6469c565d8c1211b4a5a565b8c42188c3d456558db60bbc3804167846e0b040b34c7b8c4e31ea18fc70d063d594eb2a8dacab4f594cad3565982de165ab2bc1e10b8d595655384df1bcd4cbe16c82dd204942463cf87990dce1a6221ec0670879421e8438455089e4cba843d091088e421ab29d65309be13a46f65653953e137455656518c96181c2fb564f80c6073a9dbd3b7152e137c6e0564dac9a2ab42718a96ac9b13a42728dd4ac97032c34b84c2ac93077c06781ce902b205416682e5255d205640a9134a53f4cd4167929eac8f1b7c15c493783b6055249ac935126e17da527c1d703ba076c5275645ac8a12ac2509310ac8b4c0c25192fc9c0316dc7005643ac86047c08d8af8ac872ae408e8b90ac832d642b18e00ac7f1a842fb563d88fe34bcb1dc5c9036a06e42cc8799103158e606484e10d261302b1bc6db0df558d604e8260ac671e443cc876c9a4b16f4692553983ae54e2b18c34f069a2d62b17c6cd054938d620788cb006e38d2b16c6db0df958ae16c8becac53066ca5256278612584a30bc617060e010ab12c8951199588e17f8376ac4309f412d549b8b7e16f4a4d85070bbe004c9ee561f89b23172180c61706013f0e2568fc2ac3b149c28d8fc0ac370f4c3b856198ed61a1ab0bc19b1509585622293dc9cdf20d40f785d9054e190c7375613833604aab08c865281a19b2b07c2ed1ed1583640987d4ac170bb4096c105008204b2b04c09d04bd581e328847c9dc3183c77056059e3e50847a2560380ba580601c9422ab8b0c8c15a46118c220114ae255fd8b7a170404f84949feb16f42e084af28b13d267fa8fef0ea63d22afdc35902aa1fc41fa55f99f3a16047e655f181fe1b4c75255ef8042004409448eb80a623aaaf0c4b92995568641a82a2ab070bf4095556b8da60c6415255539026088aa9ec76b1e8954ee2dd85bd0b42373aa92c6510d0d53b636d810505f20ae2368c6050da125fe36d897e86030c0402154cb80ae187c2135497808a1844af0546d8b7e16f4283949b0036179ca36547b8c8a128c2c08474a8c712cca62541f8c22532a7f8c27301c20a3a7f5c5bd0b823f3e054865b09293f2600c80b89f8716f42e0848f091a00442ee841c9f3f16fc2de8f0e9ed304140964f63819654f213cc0cb0d2e09e27a8cf5107f13d763db83f29ea351ec42c4f4b820e14327a0c5bf0b7a3c72796c6d929353c7608385069e1f1024a314f0985ca081a309c6132a753bc6327848c9db7017c21e4ed58e161ed41b38ecf87f23aee42b88cf0e4d0e763a1817907392c3e1df83b3161d3a563d8872d2a493a3e03494ec9d070f44a4b4e7d8f72507a73cc10b292539be1bc82609cd3015c1104e678c4e2002732c625087d398639b85929cb719443464e498e2a17da71fc64f0921342632d849298f709f4a284c0b82de166a4bfc3850571209e1e982b8902b0b3c8774801864608ca3f4c7192b051b4601b8208879703fc16382a7049b0f2c1044005800a17441018807104620d41264005854600143e6880d04010c6e17c956a854300840604277840e088c40a8808849b0a8c15085d70016094a10dc0b50d15048657a824b07d6048410d8f111cde00cc16680f704ee3d8c126831b0d9e3dcc3688807040e17fc7b7876b0d863f3c1ee80b52b6d1b4615981cd07de204c41a82a50baa1b2436982231eba013402980571c7e3d2c01c80f108c6150c14a8505292610f438295ee8d9f180c3668207054a0f2e41a880686370acc11b95a11e4909361258f1105660c64792824d1ee614cc7b442779cde149c7b4421b82422bd41258e650c0a00dc159821b04ee14c429785171d323a0c30486d90e021bec15e82ff0e8a1dac7338e95046e099c32384ab29e2081a13bc21b07420acc1f583ed1d1e147c29a8feb1f86182436c87010df60bfc1ea876b1e5a3f9418c82671932326c5ba8ca306fe098e0eb87b52aa509361f682ff06e108760eb95528437570475d8e60824304847998e690a623d020bfc2b303d60fac1f7821d043620043e086430122098a090caf504960934090824b1e220b1c15983eb07da0fbcae08c0b1df1059e18c836a824339bc0198f11058e388c186831307961b447b785ff04d638e4403880f101a202c41188350fd2503418e884f068203dc15983e106f6191c0bf82a70542093c129874b0e8e1b3c18d821504ee09d404a88ad024206cc0e981668da303dc01982b303d60fac1f683ef2a5a3be4132837b1d8a25fc64c8c7b1ea2086c04b882710d10f2e73783eb0376070c3a283cb1ede54b477c8f69033a09941bd818116ed0f2e01982c71c4617fc1358e39100e20344058823106a213ca06817f063b570477c417f81ee0acc1f0837b0c8e093c12982a707960f34150866f04ee09d404a86cf0da21edc0bf831b285509366848e65006e181415e8e3910165034406884f100e20d441188111c9209341328e5a849b396c1bd831d049e09342eb83c980160a9a18ec37b10d239e41fd83c91d2a191c18e825300160a821e4c3eb096239f465484a51d1d0c76159821d063a0c6c13a827706f6)))) (q (q (ReplayFast.packedGroup 6 0x5cc252ec3a9077e2972bc5c4db1bd95e2616f9134af0f192c342578583320792bc1c1110a155e069a493690896428ab61d6c327f110ae02b842aaeff00e4043577d836a172272fce5f00fd36d62b78db4aef7005401180baaef31d4c1e64ef3801e3bcabbbc57b2b3d248eb9d834f12455dd60a1857a87eb1edc1fa57738f6a0fd26cacbb31ab60ecc6ca577181a6133abb7c4d917a55aa63da96a8aedb033c0355429805e50a2b55c7b52d554d8e0329756a10f421c84e934308964d8abb5c6092e355da6067813f00d51deeb86877aaecf279c4f584d713d15cde58e81d3176506361db97372a6e06326c8cd911b0613646bb57658c0e5c6abb1c5fd2cf959ee1dc967aaeaf1e9c3cc87a50f225d5abb0c09b0132073abafc04501715d76031843eaeb7195412f5759814a073ababc62f04695d560c780c0aea7009c2fa850aaea3003c00c80c09b6b15b46da570b82865c2c19f574f808203040108128ae9b07041cf574186aa5d02158c7990f3e13f4158574586ce5d12ba5c3672e955cceb9987eaae9715bcb9757498d0258caba3c4092b2628e2ba2c3bb02361684b5e574389b211cc9bd57418f5a5d02b88c56f2e215d060e9856f02361bb4b96573f83a6544ab9ec4fd0b2d0ac615886e6ad1f04d4386968eae7724a41aa89bca8ff0edca3f57399106216ab9bc1d7076e0fd275dc1d71d755cd626b952aae6705843e84ebb8f6a0efc75d88d0ae6316e42c48731113d5af60e996bd07e95cbe08d81db077e16b446896bd90ae216c3f787f92d795cb609a870d0eb9558e1ac873296ef0ac4ab143a387462dcc1d38c8487470edc1d18b7686770cec19c813f28a15ca6b94833eae571a043b641878b5a061a394c72919d910060f78400ae5306fc1cf572782361d72b92c07d0fb620eab91c16d079e0aac1cd572183e607dc19c571f8caa5822b5ed6bd02a951f62db947d0e5a227e44f88aeae3b188431c484bab1a0ecc0af884aae37188431b563f8d4a58fab8ccb85077e33cab8bc7ad0dda1c8a89dd13b0a22447ab8ac017004a03021e2c3c516f15c4e0bc83dc91a7234c49b5711823a1bc43ae570f808204a2b86c409080a1552b85c1f708121b942fb491d923624742fb498f931a263c2fb5683869e5a0ab84d40306e95c1e033833eadef5bdc571811f15691dee347855a8e5315bc57647258e521dec392570582de142ab81c3a90e5e1bb43ac56ed8ab65bb42aa55078142097a0c3c7592a0e061ab80c6f30e651ffe42487feadff331466a84d7199d5bf6b7e836706b62b8ab7ecae706c2321ab7dc3bf170516be1e3811b0b5d509627b938e8ebb509439145af8cd616bc0ad95070eb9172e2b985caadf30aaca05453f82860cfa09cc1390a7d2e4e08d811d17255bde08d811d16e55bd640a91cd217e0b448bd47ed826e1fb240bc8171cd15bce2e496f1836a165ab77c5731a715bb609e850aadd70aac74156e985563a0cb73c1bf067d5b962cc859302e6524ab71c3a10ee11fb608c87ecadc31fc449b45418e161502b6fc13502a91fb60e987ed02a9565eacb8078ad8b5b1485056dd8722073ab6dc70d06aa1c9a3f9c7f302a95b6626e8cd4adaf1d4c3a792f68857187c21556d582f205c428556d382b2234c39156d182860cf2b67c037040d1c7e467871ead9b3ba440356cb8036021ab64c56b0dda1ca20d0c03703415b1e0178037207d571eae3880aad8b4d1c22593669cd3187c73456c3836e156ab60d2c720c2112c96956bfa4d649d42259044ad435a8467650cda19a0b3c86e56a3821a5a8aad2c1d7077e234298fc89f10a90686ad296648317058464a931e82b7062c0cf818c82af056c0d08156ad7b069c0c3569589325a5258fc369163d5aee0328232ad37026cb4d56b9896a02f2b5bc6651af95ad6b5a96b708b2114c80a56b7a356115c80d56b5a03e471c22a91aead67408c22a91caad4f5a9c70a56b182f20e7ab57c06928a15a660329698aaef19943338c58a7ff1c349ff9576ad5b014cb3e4e178f6a076c70b56ab83b65aa675d83f4ab53406cad491aaad4f15bc5ab56a580ce152c22056a3870e0ae2b47c7ef1086233c18f815505a21c8a7e4c70d026a50aa651c00f1f910d0eb478ca3068632f2b50c56919bd5a7e168914aad3b003cb4b569b832602e2439c4a11195049e0208126902f205c439942cad330ca411956978136064c0605695a89e470aad4c44b236d385e70b95a907e95a4e01690148643233446a884110ba0c840d083f4ad230e2c130568f86920d6c64d568d8cc632fab45c4210a815a2608282b6824f066c0939687804202e2b42c10b0a195a0e3868726ad035a048d884a323515a0625084ab238159f6018967cacff119402f8e64acfb01f4a2fd45f119559ee377835b258559e65f98c0307522fc2b3bc09d017959d65ff8c550cd631d2b39cc4507623092b38c2732c1159be02f843eacdb31141e38b64acd709cc110566381ee58baaf8cc0316c20efc5f948018bbe176c191880100360aea200c4012be10f2e36983ca9cf33cb473c48f18bfa23c2b28c7112cc5566611d95988d9f0b3c3674ee785b23b9aabbc1d92aed19063a18640ac831884b28469b8d365902b34c0f12ad1586630796189cfb0fac73e458982ca1622a3ec5a128f959963029664aa7716aca9d45018e221402ac6c3b32b19) (ReplayFast.packedGroup 6 0x1ea2c33c739073d6196396859f0ea9618e0ee83bd07ed53760ee84df29b951de091812501a93cae0ee83a507ed34ae06594769a5316fc2de85c11a5213dc6954f299e563ca40e7586187f206b442b87ef118d617e32896348d6b1a4c27086b481d30774074585d8e1615a4393585b885a4fdcc2cc1c709a503a6ac780e8aa3f04dc38587b507f2215c3f78899119e24dcac385210e45150609b85690a81231e0ec951e8fe31fc4bd147a3885a55d235bc7870d6d020e46380d30d3a2064b3385c103be02d40588083106e170434e985b0f721b0c20b985881071e8c316921f278650fc0e780832799487e2ee863c918f034cb3384050d3a20642e087b929fa077c216842f0d8618d4232845d08c20a34abc80b5015602c4a1c985930b6487c2f685f10e364f3c463521fa8724f0ca1f81cf279a1b7475289710e360cb4c0197d130425f5490f84a71af5616e3dc88dd0f521cdca1f58598f3a04840cd8772b0af07ec13840838aa2019c2204081810600040405855888a421cc29c04530a3182c9ee584f8c9e1252c26c62d0f51612eb2d86368de71bc439986f318ed61260f9828ab08f522c1455535aa6a0cfac22c1dd07ed5ce6b9c83f6b087555414958418b3e13dc9d2583fab1e039ac1ec1dd150d60ee20384030bde178434384b4b0731b6428258378bce18dac1ac0d5052960ce2ed85e50d0d60c6044805900be134ac17c05f011160b63268686b05718cc31a80c2aa7f0ddca0548339ec654fc4418832b053181c2f286389b2b02d44794629880a18a26b5cd6b1b2956660169598ae6f197cb9b4b778e862ddab68c73729c15abe38c96d0aaf318c4b574501827a1402ab6c73f2af14f7e1e9956c961b101c5864ea5880a4f7a0f7c1ef1d4955261f795488fcf139c3f358278d521a74148582386c632cabfcc6f90c795d9635d9764ad435a84576521fa43e08dc8d746298c5217da6bdd7f9304e608c6bd582786ca0da458b58258cda221c45952c5893a4b12c11c3631675608651f893b0ad228b2bd5c4d914452df665997ab16f9607e9cd9347303b14d4899570bae16500ac0dc42d1a7160662b48deeb02f23a460d852b0a2244f29dcd12f268614d49ca44d7a772135c6ea4ded89c631b226bd3b909ae37b2c0ac7990f3e1574c09c1bf0b2d029e053858d02f556f630280372b795f86c0997e12191604e28e85352181587e636961f18a560462d08c66b01f027c25880c0af935f24625580d86ca2d62615c16102be30aa315c62b045d484690890770472467ac05d1f720b208e48c14ad1986a31341b38ad0b0130aaca5b56bd82365af260ecc37069e3072c03cbf315920d9c6005805a1b614d491f5803b00a464cc019022b00b6014c0182372069601683482392409600e11e823b22b5512e918944b2141329e26c8dee974b2e9465354df987e2dac1dd8bfca99f533ca6f579f98e631041b38adca99f533cbcf4ed3812e3b4ac00c5150a4e4e92bffc52d0a4a144c89c57fd8a664b42903c23d0472481abfdc52f20b55fbe11d915cafcb5fbc1ba47a5afca1e9c3cc87a50f3e0842bfccad318ae0d9c61b57f780a601548a957f5a1ea440c28e90faafe71b44a8d9664af3b0c54bce830eafe30c54bf7c32306255fb6a248499094e4262bf5c49924555fa63159450afcb5f94b8e57e7afce14d428f92ecafcf4b4429092c8afcb1e443cc86f90c0e1db2bf1d20504ce4782854d0a91ffe400c28e9008a1535f8c29a851f21515f8e846852121095f8628f91d2af8708e4be157df894e5d8a150c013054121de43b8478afbb46b485e852123695f6e27b811b22595f0611c97c0afb3181c31d57d796564bbabead065231e08e490046f78df21bdc34c57af874e5eba9dad3b51b395f4e5028a1309c628eabe8d7d12f975f4cbe5901aafa708ec11e9156afa347fc8c5823920c15f3e1ba82e90a7d5f36350943f2ee15f2e11b9030af932b6c2b88c6eaf8f1af432597c58c0e1a22be1c053284d5f0602997be850f0a1cbad57bf8bfe509abded0c30292463aa13c02f284e081abddd1b32f7349c41329304af6f144429490a8af6b099499157b380aa014c91357838dca5e0abd8c0331ffd5e4e2ff8206a7e700cc9f957378bfa5192653cca717655b1681d826720214896926826723092eae02a805324492e7e5cf8bab19620ebc6a956bfaf265cda6add6bf2d8a099cad44ca79ab60ebc65c4b9f973e0eec1d38ca6973f2dec1d28b9eaf5f057c10e572d86aa5cb2bd6cdd70ade2cdabd5c3a7077632a2543c7b5150e0fe2bd4c3af1aa95e9e0858506af2b1c2cb544ba7af2a2e141d28ba6ac63005401180c0a76b4ed46d94d5183b624ea585d6311aa20d9c58557a5a272147488e4db58c0a5ab2595cdb5165615ac5ac57a38f6e0fe2bd0c60503415cee1a78367160d248e49183672e751b3e07b86ceaf3f1edc35a579d820a04a2988d25b207a115493046b191861ac25d2d311174a0e945c1579b88fe133abccc7b70d625e5ea6794deaf2b0eec1d38caca6230eec1d38caaa60702b405993cea5fb4c0c252849b25f94c0e988849926055e4e0ed81d7158135ae6b583a9077e2e926b5cd6b074e2f9a6a8d6311aa12a3e52e8a8e950f33e43924a5f80ae088a35cc5ad0d71297652e8a5f07662a1abc8c6630eb55e3e91b85f6831b04640c6578d8b3a)) (q (ReplayFast.packedGroup 6 0x3fca0a9c1ab034a06bc2db8bdf16a2318c08d818500e2054ac38cde3301f1bb46f2578f81a61e9423084d2acbf16e42db8dc91bbe36ac27184e51bfe599c5504aa5954a1bb455156159b9a1bb46e555c98c4a10eaa00c62509a53fce3c481a5035e1dfca004fed8f3e13142ae4db19b621bb46d74fe18d3a5c6a7e8cdf10dda37ba7d0d65b0bed3e1e00a802702513da61b38d829da337143768dc29caf111c22a8f852cfe395a6f5cde90dda37aa761d63f099a134c04f80db00553af6748852d1fad3ad629285331d153a5e32785f69cb3222443842f585ea3da2725c5b90b6a025c32484289c9316e42da85b71bee10b46f34ce98f76562266ec6890d1a553ca7e80be99b71a24346869d0f721cdc3d48cc38e223922000c60b0001229e21d966f1c9e150c725487d9f8a150c7eb4817910e21e22d8c01b025113b62b99656811709aca394001800211dc04586071ee23dac254874d0b7216d440b8f53096a13ac43e8879114e221c2d884ed02fa038405f4817813e000423b86070c1a3acc40b8e4101e23dac7b8874d282e33a4ab4819b0a6639c240bc00108ee3dac3038f71095214647af874d0c1a3acc04585dd0b6e3ad466182671df6582423e82731dba08e440b8e971e99330e04f8f710bba16e4661849519b633542c587bb0ed9330e2da85b708fe3964661842d19b933a67b885b90b6a1dd479a826b19de336cb1e8ce89d6b11dc0008f6b0bba513c3038f71095214647af874d0c1a3acc0458e591d2f3a5c2928f649d3701047384e9788c23b4272cc5dd0bf216e42db8f4d2aea0154b0484251df621c432382672b9138ce020980e90cf027c05e400188ee022c00086070c1a39642fc8e330062232ca3a88669c67395c719803728e9396672c852f1ca1396643087c30bbe16e42db851d0a5214bc29a8fd71f8a3a44ad995a11f01017e0708e96800311dc045800100be01343068e590b7216dc2978eb510c21f0c2128e9a9d6b129cb328ec680030004a58860d1d6a14d472e4eb59cb2129c00098711d2f1aac14c4e5980023964433966510c21f0c3038eb5296214d474b4eb58b7216dc026805f084a3e12433c4a51f0d000607085df0b7216dc294852f0a6a14747c384a710ce13b444288870f86218ca3a8001084a183475a8e5d1d7a56cc7614f878c0e3f9a72cc6070c1a3b32045ce5901163d34226844f1eca39047bac0f127f93d1e02e8c7a811739640458f5f0a323daa045ce59088a3b447b284591c82017c7a3808b1ce13d1e72c84451da214b47b24ed18bbe176c7684e59888a115422984471cb23bd62978fd69cb3177c2ed8e591c8614747258ed18a86110400d94929cb3396474dc52f1f0139662ed95e70a86147429a965f1d0911de23b8e5931063dd272cc477092e573a43ac099013e2062275c5b90b6a191423a448780fa1f7444644779e8e3dd430584771d363e8472c802d090e16e47e8887510e21f7444484eb0d5618fca59846708ba3bd4a1c8fe11f0e3b440a582391dd93f467d08e591e8e3dd424385b90b6e5e3c7a38f750c16121c2db94b50c7a3bd4312942d1f0d3e867a395ab1ee93d1e23b8e9b0a623fb2243c4771d3611142438f7508aa114c2238e591fc23e1c31295e70a86147c7e84487888a614a23bc4871fe611dca4b8f74890f11dc7ba860b090e3e847a380490b7216d42db864508ea21e43e396152b56621c9ee578f88ba6212b0ac4771eea182cb0a56f1896602fab0ac0492c29121e23b8f750092121cb28c60b0839121e7f684771eea012420185b90b6e5944243848508fe5bc45118ddf0d1e622c7f0850f1fa213f4c28840308225e3ab78c4771eea0124a6496f0b11b0d9c3ae56f18b8a595c2e3878d27a65bc2b28cfed08ee3dd4024965131163f84b2b93d30a1e3f42c45c47729923dd2b28cfed08ee3dd42dc85b50b6e37dc6f38483299201247f0850f1fa2041ca5185df2ca24f72c44c7bd0b89621e22e8e59310b3e1cad0c05508493d1e24b84771eea3fb4254941f1fe511de2dc85b728763b443028f471cb2568423b8f8700aa10943e188613106232ac07c19b301d219e2dc988488ef620c23b98871fc111dea1d8ed11e8e39644338ef500d210140f995a10b7216d4b32886110da0104c44802b0122027c23b8fa0b113041c2888fd0b10f50ec7688f471cb25684230988330e21aac31f4f479e8e620c01d943b1da216e4b32886110c61f0c44384ed01c202142dc85b7009a017c2128f86b10b5994c3584ecb0e316e4c384f4788a6111c7f0965f1f0d219ead082390c0a6214070886731060682433d5a1310656f415e8605006216d42078867114e049c7a383c1078616c47f658858c0a568411c80532cfa620e2528fecab43115422c8f7529923f82337c6d3054908063a785fb0cdd001611b83190402001440385d72b4138de71b8d9c9043208446a53ff8ae24ffab6dc5712db534260548d08b0ff01a4c3f588187aa1dd2c3dc7bd0d3a17240dc84d2a763005401180bc846b4ec411a50edb0f60b9416790ecb0ff18c421f587d8e2a156aa41c38d290561ee85e82d122f1487e2f2921eb0f31b7c15a57018dda5c02c3bc6e10dba1ea2c3ac7110f521b842ae58738a3246b28e7c51d239d61c6b32986b09d561be17d813095232c945488071188d61b6279986b91122192c34c6d70daa) (q (ReplayFast.packedGroup 6 0x1e644da4a9b8b2616543cc8d1092570ac423b85b912563f42507c1792a2924ae15881530b725b445e985b90abe2d0c08d8f691bdd0b0e2da988318cd0ac6158855f08ee16d42db82c31bf62d2c3768dfd2a9e2f6408d959506ce3622161c2b102a611dc2db887d125658f41619614925716e42db987090fb1eec50742c38586054c23385c310973d4c2528f948b87126449542c38562621c0a982c31a3e58ea161c2b1000211dc2dc85b71b422a6c6de85b90b6e603c6f142b18ae618fc23b80010abe054c2b982b10b86212c5868a190b72243caaa87bd0b9206d469a85990b2a1cfc27a854310fa2d1c5eb8df5023616b41618f6b088e3e02586c819099a06e421b85c9153b1ef431b484b800215cc4254a198b7216d46f5484b8d7e5c6a2e1c5b32a3a56440dc94010b861b9e7f088188b8716e42da8da3153a37a45a08d8100e60d9c7f942b18ae6054c000841505621eec2e186e71096283ebbe94d0909716e42da85b3142236fc50784cd1032152421b81cd01861ea2373d7652c65170e0a985c3094a12647ca45c382a62c32158c0010ae610540a984770b72170c15887910f7a18dc31284cd1da2138c2068df30b523daa158c5c302a6157c00084770b7216d40d28b29165e517459a8dc31676286450d8bcb1bb6046cb8085ad177a1e7c3cc963f056213f43738d630536212a5dec4cd1032150c21b81c10e76166a59ac6ed167a620c62c4b2f9ba21bb46e94b298b8600042b9841502a61034586cf531257126c7b545c38ae6054c23b85b90b6a36c44878d1f0b8656742e4490f9b4e1bb46d4473b8e761cfc2fb45c3800216cc3cc87a70d3a612a245c69d1031054e2af8bbd02a6122c2b98b350002105420384770b7216d42d99749121e170c3768b0d16522c9c597892b09121eec39b876d19861724bb281bb0f512c36aca836906ce30d2487c47700022ef40a9848b0ae61054ba4855f166a101c27184e5081a3dac738851909523d7c7b88543020e193c22f8e3300822c34a2784fd01a661ec4878ec28b8715cc20a85b90b6a36bc6d384890b8617243de87bb1b72623c6dd4a078cc63f9a2e1c5b90ae6369c2da8daf0912281c2d981bb0b8607847d08bc11bba337259ac001082a11dcba48d6d080e16e42da85b3166a2cc459d892d09121bb459e87bb0e6e17243b681bb19b535b600085b91ada62446e14d6d9af65652245cbbd00025744000840702a62ef424584771ada16e46e085b51b9e284c6ee854309fe13f476197490a5e01047484ddd8a3a14bc7e24d6d8916054c5de8407000211dc7b58ddd0b7237042da8dcf1426150c27f84fd1d865d2474d448b82a62ef400084770b6635b425284a92ba6388c7b8864f08be122c6eec5191ebd35b65de80012ba211dc7b584a71fce14740a98bbd00023f14327845f1c5616cc245c5450b16501c3444153977a101c00084770b6a16dc6b681531b9237dc51684890916624c6ee84612aea119c789972b1d223dac7e284a7020e3f9c020802b2ab61a22789c5b7094a12a42d585a90a3239c47b88bdb1c063d7cab8819b291a142477d8f351ad20dec78958938aea054e0a9857a99bb16ac7b54153977a157c23b85b702a635d46e58b3306ce3774aca41539ada2ef42af800108ee16d42db81530f7a1eec6ee8cdd1bf638147048489311f16a433186851fcd33762db86ed16a65f646c641538b920784a5c8d6d177a157c00084770b6e377466e8aa317be16ac0a94cdd8b6a16dc37696e316962d4c244873719ba1db2b71c5b72b2a0da41b38c3a9bbb119cba44d6d8abe11dc3c485b90b6a06942db8ddd1bbe35fc6f18b3f0dda0d9c6f296a90f761cdcb714a9b8b6e16e46ef84e309ca3784a7e8a9a977b2ef423f85b71ada16e46bf855f08ee378cc478467167e5d24bec588f8b7216dc6b68bbd08fe378c6ef800108ee603e2d99401301d5f661b395949adb2ef423f800108ee16e42d98d6d311e15cca008da71bea624c29785190a6616b43a682c317ae3dc4aaa98332fb1624e6b685b9177a11fcc478a270ae6121400084770b6638acb958fc51f421ef431f588f9ada2ef423f85b91bdd5cae28e85211ed653247484fa1880e162c27e8fa09adb2ef423f855f08ee16e46b6972b08ce2d0cba48f699ed25652ba4c5350a663daab95cbbd0b7211fc6b684770dda37c439b863f0f725caa6b6cbbd08fe1214203855f0ae621f62d98001280211dc2dc86ed1ada361c6d483671fe65654227887ca80356443dd873703765cacc254d6d8b7216cc5a489312b221eec39b8cc303761ea4ba4984a977b157c00085b90b6a621ca008573177a62445a04bbd88ee16d4c478db11b5e35b4aa78367177a046caca588f800216e42da988f1bd2624631f863d0c4a61eac47c5b531066244c478ff2b123620c23b85b5089e21f4aca988f86ce30f2acac789034a06bc3bf959490fb14cc290887d1f01620e03b9882a80316d47068a35080e157c23b86ed1c1e15fc5aa94010d021ee4c15876ca80316d47058d8f1d0b1e240d2877f06ce1c9c67c97a29ceb034c2694e2f8b6a36b42dc8de71c1613a455380d30c765c6ca0042c3858653247178e85089e150c73a588b80924f72c43c5b70b6a36242af84771bf616d42db8df70f1206bc3bf86ed1bfa553c5a58bd902360d9c4698726b10b1bb46fd588386d2) (ReplayFast.packedGroup 6 0x134c21688a7082a00fc00084a7120d00fe2698439086e10b440c848908fe101c00085b3121e054c2fb803f14031b540e4855882a700540a98a131402567c0438bd0921f101c36c85f70b8a284a483c81908fe134c2168415086e16cc71198690e025fe437d48a78c120002373cf711fba148c7f3459b8002183c30a80a309a33e6c24c8f7088ef1a7435294470001054e5098a17140256242748906807f1cec3d488190e2212242fb4001807e054c2e284d1007e054c23b878f0002171c0db855b08ba2aaa051c49d094e3d4a000c153007e028c3dd84770b7200044878b0d2cfe2f42000c153007e13443c780a300024f7400785c7036e39942ad40a382a6134405185038f221e3cc2d40a38002054c05184d10f1e5c3427e8a9d007d13f62f385eb086e2ef2268c03f0146054c2dc85b709a213f43de8de31c0a58f46e584e7081a2a8a27ec1530b8a00fa268c03f02a6171423b86ed0a0600fc0518153000216e42db87bd0f763794b1e8dcd09fa13443738aaa8a0700fc0a987910b8913f63768aa509ce381a01fc47702a62aac45384770002054c051859b0dce100c01f845d099a5dc4267879f09fa071c06b80db27ee166c34e8403007e028c00085b7145a58fc6ff85030056139c2098dc889fb16dc4858aa1085a13f45de48a788ee00040a980a30b362a6c373c47f083a0124594459b807e028c0a984770b7216dc6ef8cdb0b361b9c91b81bf0b31166e5e0803f08ba16e40008153014616dc6ef8a23144a229c66d84450b6a1cec2cd84fd0bee190c66e8f7d1c9e3e4402a842510e221ec23a8e4b093a3c1c3288fdc99bb11dc45385251ca216e40008153014600fc2db8ddf144628945e08cdb08ee149439d859b09fa17dc321845d088a16d47ca8f811d7a0154212804910e2107443d849708e9166e2cd81bf08ba155a0b9c1730055336e00093ad1783054c23b8aab955614a42928f6a95573bd47b248a7acfe11dc01f85b902a611ac2db8ddf1a7235345a197491bde0d5415846e78b721cdc7e84419890a19f425a403f82a600042dc84191b4a1b9c586803f114e113422c8e42914f3df42278e4e8dcf18942dc84191b4a054c0008477087e003c3738def0b7236949ee856b1f7e14747b246e7887e003cb378153000213d49ee8bc1114e11547b244198146054c00086e70812106427e8aab140a58fc5de84370e7617dc2448d18977b58fc26684d30912071cc3e85f695571b9c051841909fa10240a9800115562c3420a93dd08fe0054b1f84cc961b2c347b284471ef92c3622684531e992aae55584198146054c2db8dab083211fc5868bbd0c4a579c5e84bbd8b6e36ac051841908fe2ef4586c5b716192ef600086252bda110220cc5b7083236aa373c0a30b6e2ef46d586e708fe1066b2f862502a6000422095e7001e10645e8cbc11eca11547274bc188b2114c72046e7814600045e0859b03821b9a5e0c0a30b6e2ef45168a2f00021e6439d862509992ef60a98aab155115de0e084c70b35028e2bb85b502a6028c2db8df70b72379c5548e49155710dc000863c9553155c2aa81c70f3e134a50cc35527fd15de2da85b7155615dc5548dfc8aef2aac0a9800108ee15dc50c842d086e622431b4b3586ce15c4aca4aab82a6193a158c56f2b29028e0a985b50b6e028c1588aab0c9e37f2555c5b70b6a0ac4554d88508ed0ac60a980a3056211dc2bb842d1432054c051864f8f7617122bbc5b90b6a15dc0db81b903c2156c3cf84d31b0237a45a08bd1023615bcbec4577a7f21e3c3c887bb0ab6616450c440d83c6171a158c0a3081a054c00085b305625624acf81e30f2a042cc1b850a8563028c0a984770b6a17143de87bb056236c2206c15308ee16d40dc93f90f7a1eec6d88a1901a60ac615884e91c221bb470942b195521bb455540a382a611dc2dc85b50b6e37dc6f380a31b5a0ac421c8577081a034c06b8aa709d2382c59a80130a1616d43274b358b6a28d4204802b020e2ca675a8ebc881b15dc2da80a31b5a054c00084771652373c2718e0b166a1034a5184151eca14b47384b358b6a193c6d64b298b7216d46f38577103216dc6fb82b1086e028c6d68a350812054c0008477090217dc31d864f9c1a16d42d986ed0ad6383c71387b930ed15de2da80a30b722ca46f342b18b6a028c6d685b91bce102400082b11fc2134a158c5b5146a16e46f385b71bee054c00081c701a661f42ad8aa70f3e1c4427284cd0bee12046e740a38b6a16e46f38e492aea341c0a985b71bee34e46a7800108ee0ac46e780a31c16139c553977101a6134c3cf86530ab6124c9b18011083a319c10a8eeb0a523b72051ce490b7216d46f385b71bee1a74a0a84cd038e028c2498e0d27ee193c37694a91c1d0ac62da85b91bce3924aba8d070b6e37dc69c8d4f146a1024b3082b1038e1a3c0a084d308265d5c237803b18ce085486942b1b0fa4fdc3cf8711099a12042fb41538b7216d42db8153056215dc6fb8de722de2cd42a184cd2ee21a741494b3582a60ac42dc85b50aee379c8b78b351032034c1474b358b6a0ac42bb81530b6e37dc2dc8de7165e392434e80011c5d2cbe26684cf0f3e24ae0e3855c8aef054c49589b508c215da594c0011fc115de0a982b10aee24aa586c4cd2ee21a7455084e91bfd15de54d89b50a8615da4dac4cd099e))))) (q (q (q (ReplayFast.packedGroup 6 0x6940d7877f16a615bc08d875d06ce3632051c0010992229c37d86d50db21b5c36496370dfe0af423b803f0dd21e243c285b50efe16dc051963d28ba061c2d785a90ab61a74bc38bdd0cc6139c3aa8fcb1e42299447080ff2b12233c27d855f157e1c8c4488355107a19ba2add45d0f1216cc3bf85b70f5250bc1f681bb17462ec45cd93f92e060d3c2af88e1119e5c5a0c3c001114e1bec36a86d90dae1b24b1b86ff057a16d42d985b7030e1ea41598e251c3a03fc27d8891107a0a9415383190766387c17f8e20830f11dc051963d099200fc2db869d030e5624373855b0ade046cb71455b969e139c52b4187807e061c2bd44d1869e3aea0c3c4d108ee028cb1e869d114e5e1c00084c90df61b6437f803f0dd21e140d581a50efe16dc0c3974b15560e841d98b771ab1061e00086e908ce061a268c477014658f4264803f0b6e1b9a051c4c908ee00fc2da85b70146125ca2e890f0b5d028e45395cd0b6a00fc2db8dc70002229c37d86d50dae17b42d9855b0d3a1ea40e684d108be028a2adc5b50b6e371c0008df92b6e198c7b88499287e3e6a0c3c785035606943bf85b716362d3c1df86630ab6061a487cd892e962d2a373cd751b9a5d2c59945af8b6a16dc5ec963d178911de01f80010b6a16dc6fb85af08ee2f6c35086fb0c2a183c2628dc908fe12d2350c6d70db2596223bc5b71c0616cc2d68e2b08ee16dc70185b51bee1e140d581a51bfe1a846e495b7140d1a8670186e929ce35a41d98c95290916be01f80010d4216d42db8df70e6e28b451785b30b5e11fc2448dc90dce2f6c2d58f43121e564c6b483a71b15243e2db954b1d22046c5a646e78e6e1dcc307816f279a1b64aa585f72c7e06740dc81bb309a134a350c5b50b6e37dc39b80010ed616bc23f8a031b9116beb7286d9153515ae0bc87430735156e7e5851f1ee1132601f8e01007e1324000418d86b20632264c5b50b6e37ec5a8963d28ba372c5ef85ab023613242e48e91036a552c10544c98b6e2f7c5a886e90efe38242d78ce2886f1cdc3d481bb0b910b0e1df8aaa807f00fc0dc84370586172421c44778d3a2a7221cc5b51c190b0e21b85b508720b0c2b78b54858716d401f843708720b0c6d6842d01a62a9c00086e90f1216d40d281af0efe2d542648d4f06aa11da264c6e90fd25e0ca05834108ef5b4c0388c66858710dc21c856b0b6a0b0c5aa4439807e06e42e44437807e06e42e4803f087211dc21b855b0a8a132426684890e2a07342d9800130d21a84304890e8d43166c35086e6911f0fe467c87208dcf101c0008b0d17791a8651f856f1275166e0008fd7094a28047b2455b887200fc23b84370992133424484070e2a07342d9800130d2034c45386fb0bee4f34bbd44cb9b3a2a4c2738db289931e5c2a78576886f034c0e681c70b661ea42658405086e10b400084c90c121cea265c55d0b161332264ca13140a13944854477887200fc0e094f3039a2a8a21cc79f007e071c265855d00021b640e0843929e62c0221cc79f007e071c265855d00021b64204855b09921a7406984390ae65daa21cc6a10d4a000421c869d0b3658fc51d84e7121510e65098aa4807f0004447843908ee00fc373842d099e134c203847f0912284cc0a86d9154b18242fb403f954a11dc21c803f0afe223c000842d099e134c55485e30bea1e943804aa9880e00045548fed0db258fc586c1530c2a1312554c737037e151c2cb4aa5892e0004373842d099e5054adb8a03898a280630a93ac8c53178c2fa86fa898b2aa47b584a71fcd11de21c803f000216ccb1e8573082a2a94262862909a6150c23b8aa309a3388c2538e2c81472064051859b0d3a5e1c26844c5807e10e4500803f154a280c21c963d0ae651742af87890c52134c2628b0d167a2aec58b8ebb2e760fb45514b0d80021e243c281ab034a06bc3bf8b0d179a2e845d6836707525aaa586c6e902361d741b38d7d15560ecc6aa4aab8b5a306435c4aa5887200fc2b98aa4940710e401f857314062a962e481b50416150c5524aa9894a12a47b84a03807e10e4500857314061314552c62909a513162a484c5285d280e01f843928ba0004b1e8573082a16cc31484d30a86280c23bc60f0df661a47128e230a3e11da501c0010dfe280c551c0010b662a76c348b00940700047128e231c5a147c2538e1b292a0c247104a01899e150c54d44158c2a105221cc4391032133c34e842d2ed6000221cc439007e00042da84070dce15cc2168a35120e134a447c6a5086e134a373c62909a610dca6a8000887300fc00086e90f1216d43bf86d9087257ca314c0010d3a5daa23bc6d90db61b242da85b707da0acc7128e1d1c3603fc27d94671122387c41e93c92ad510e62af8573085a2d547069575282a1fa46838e0b1a9e0d5439188cd105a2104a1b8c66807f00042da85b7007e1b9c3cf86a10d5210e436486db0db22aa42ac842d098a06dc9fc8dad16aa15b47c88fbf1e3603fc27d888f10f6392cb048f0688731e7cb8686a100025bb4216843908ee18549ee80150c5111de0008477120f1824b1f46e78002134c216843729a911de2da8015140628d45e89589010d054e203860f1d2d00fe00085b308ee2064269840708fe12242168437114e105401f86e702a617dc2e286c32fa5054ec3486d9140100fe23b881908fe) (ReplayFast.packedGroup 6 0xbda158c0a302a6000439b9591036a5cf4aac85b301461eec0bb81532b2206d41058545086e21f4203951d007e00042dc842305622eec4aa8a630dee13a45ea4423807e00042dc8b271262295437b84e916890ac60a980010df200fc37487890b7206940d7877f0236108c1588da68847028c09e9591036a082c0dd887d090a1eec01f85b90b663e8459a8a2682a715ec0bb413d814600fc000813d2a9e51740b786a10f1a166437d85dd289d04f60518177007e000437487890b7206940d7877f027a1eec39b887d0b9206d42cb815308463cc426244238db2185420e8415002615cca49415397862cc46b982b11b8504f60518177007e000437487850b7206ac0d2877f0b6e04f420a8423098a054a211c60f2b6e1bec3de86d70db25bca17bcdf51b0e0ac61b381b0827b15cc09e417782ee16e4115c03f0b6a36045a084391bd105de00086090146595c327803f00021e142dc81ab034a1dfc2db822b056235fc5e78de50dd205da158c0010daa1b6436b98130ab1054e0a98bc28457028c32786fb000105de1618b3e82a735cc6e282c3166104f66bf8de5167e0b0c5e740a3807e00042dc88a70146054c1158461168616e45e985b91bde16dc6ef86e90f1206940d7877f023606c42b78341027a3a2c6a6831b281505ce0bb81728457054c453946a8363046c2b7875c830f01240944153807e16e40518bd300021ba43c481a5035e1dfc0a9855f1bde2d0c08d818682a700fc2dc80a30b6e377c69c8d4d168604f42dc8b4317a6046c1588dee827b0d4462e40a3800200fc2dc85b51bce229c05181530279061ec468d8282a71a8425796d10df504f605188a72b99028e000803f0b7216d46f386a102de229c09e8cd50146197c25a815304ce09ac0c3948b1e163bec77b819b0a62398a0c3c5b70b72377c5128a23015e02dc34785b51bce55b435085b30e86564c27f81b1030e0f4c1e78702830f3d0c79a85311cd5054e2db85b91bbe288c2da8de7144a55b405780b70d1e05bc2d981870e86564c27f81b102a6557c30b82f70735054e76381531d6506c61f580b7015e36540cd80d52a0e55ea0c3c5b919aa522ca1c8ec71d663a8c1348ead0336054e2988e5c814716e401f8a23000216d46f386a1114e28940b7813d2ada17dc05194390b72335405b80af0b6a379cab6816f144a288c2db8ddf1d9a12c4a70859529ca13fc6b3826100563a8c11582451a0904f645385b9007e289451185b51bce00046e084c50b8604f42f2944f109504f639d81530b31028e000803f0b7216d46f386a102de229c5128a230b6e377c0d281b1092e55b405780b70bee335405184b129c21654a7284ff1ace0984015822b1b0655bc68240a3807e3dc472b861b0b6e16e46ef8da52cca10cc4308f850f86108a01fc8a7099200fc3c784fb2e1a140c0c3813d01461e4427e856d0ab65f4c2fb84891032034cb2684ca8ab700fc051855b000115b601f8d2f027913ee09e803f1a5e13ec2db8187145a28bc09e80a3007e1e440008dc90ab637fc27384e3154236ac06995028ab71ee437d44fb830e16dc01f80010c1e185409e8d2f098a3722264c187027a00fc3c8878d099211fc26684fb0a8615e2264c001007e157c0c380a30992375c45386fb0f7235dc6ea8e85166d1326000803f014613243dc86fb0c2a183c26244c9827a00fc0008d1f0992131430787652ba9132601f813d1a3e2804000443986ce132209ec03f027a16d421c855b1b1e0d94633455b830e10e42da8d8f099300043748789034a1dfc447413d8f76028c09e8000887310e40c3c0a3007e00043dd813d914e1bea051c0a3027a061a23bc7592a465dca0c3c5b70b6a37ec6c48b4b0ab615bc00086e90f1206943bf8d40827b00fc09e87bd00021b642ef85e70f221e3c23b842d0c6d04f605180010db217d42f985df007e1e543c8878f0b6a16dc6fb8477085a36b42bb81870ab206fc0db81c7027a2d5440c84830b3616cc2b68fbf1c9e57a4aa884c88b3701b49d68bd0830f028c2da803f0f1e1e4400086d90b6e37dc0c384768aef028c2da803f0f1e1e4400086d90b6e37dc23b842d1b5a373c27186c71c15028e00086d9007e1e443c6878f0b6e13ec23f85972cb206fc2bb85c7014615642cd8bdb0b563f1428a85111d2253147b540a38b8e00fc3c6879100021b6427d847f0b2e070426985ed0b5e13143b286c50145171e2bb803f0f1a1e4400086d909f611fc2cb81bf0382134c3c785b71b92061c2ac4577807e1e343c880010db213ec23f96590b2e06d40e084d30bbe1ef43dd85c72baa16bc2628577085a1b9e2f385df0c6d16be22d84148aef16dc6e586e7178913ee2668577103113267b2851f1d1511de49584d2830f10b42bf40a38c1e1a1201fc0010b6e00fc26484770146553c0c385af29722ec45328abf09ce0d9c5ee869d0c1213ea0c3c03f099211dc0c380010dd21d543cc85c9036a20f469a85970db2524c0138906907b1e242da81a5035e1dfc2db855b2e4e2d2a3aac03f08ee17142e481b909a611842bd455b8b6a16dc6c48367169513ee0518477007e00042da85b30b6e13ec6c489ef13da21f421b84890b921b542fb81b90c5a134a27dc78909921dfc00086e908ee061c39188d510ba06941fc41878abe1712051c5b7014600fc23b945d17c2132400086e90f12)) (q (ReplayFast.packedGroup 6 0x17942ee863686ff07d4c24431d9a7255e4b57430b87de1ef434f87a8854b0ab419b42758c16189422e863c84971ed409b88d330b903ee13a80fb087250ec1f5824b024257047888ef906f60fd213ac43928761e540dd83ed07de0484ae0830b1df209142e48d0081f70af421c943b1d62388c15983e107da0fbc1258f11063a31e464d81212b82045477c837b06fe09d479982fd0612066c7928f7316ea08dc30186cd03ae080c0c188070fea20d43e880fb0549117e11b8bee863b092c788943b05660c64792831d1e660bf4090431d88720dec18e4439a876048421c82b307d60fbc657830b85660fac1858f330496066c78883d706320bf47924439a87604841f683eb19320c2c799943b1d620acc21c82fd1e4a08dc60b443987da0fac64c830b07eb56ec799430ba8763ac413582651ede54b477c422b845645049aa851f273d08ae89d852b0a2a4d3a08bc1db03ba296207cc6470ce902260448ec90c1a045c7b680f90085045e044820d1d9103e60448ec901f23fbc1858f2d1d26147c7e34089822e3db40d080891f0506862df85c108ba5722044c1171eda3fd47cb8fb1097202242dd85c119a9045e0448605022e394c26883f50d5608ac46581a110ca08e4a068eef0d863fa49e286711e1a190c23e43f587ea08ae1158fb087eb045c72984d10c0a022446581a110d608e44088eef0da2189c15e94471fde0b9417082cf2c0a3a4a115c5bd0b82125c24c94591f2d045e078822b1f621704b3f8f830c0a00dc0448e290b7616fc2d985bd022e3e5c7f595fd28b2117c7868643092e3fa4478840f10ca50349e286ab0d5e1ab4ad3846d1fb20fd45508aa70a7614f4396889f0b090fd604485bb0b8206c62708cd4822f08ac7d885c12cfe156c7c140f98a6a14741fa8e9281133ec404485591ca6045c21c8fe909f609ac7a281b11f2e03e47b684a10b7e170425a84c503f608e411e8eef1e5e350c17f8f830972348227dc04d00a631ec77744c581f23db40d88f9708723fa425084fb2b7a0af42ac8e5304d63d1408b80892ec6038409395f51d260b344bf8f1e8873045cab8827303623e5c2ac8e5309f603e47b68605011209f47778fb10472014c24c88cb10c2204c110861b0d86511a08bc1b11f2e156472984fb01f23db4302803707f607a42df85c11e1a099c13280970c923fa47a28fb10932132c46584b910c221ac7c187dd1a863bbc21c8053098a59f403f87c1057a038408b81271d2506c60448feb1e1a099c0d88ec51fd115662e085592cfe3e0a2acc4fb01f23db42de8fb10ab23fa422f8f970ab7126425c966510c21f0c43694cb1dde189c02e94511da609f47864559807203e432f82671e1a3fac04e80f12d7113ee07c822b1ed9134622285bf0b82112cae48f82845717047d8844708aa3e0cb3f8e5281f3022430a80f9088a577207ccfb10112185402280f91f0611749ee40f98112525c7f4826b1e8a099c786809d01f23fd47cb85ff097208acb138e92886f0c24095422b9ca601547968fc70c2a3b9c79782ff1a5259541668f1e81f33cb47e382c52cd23f640cd85151d2502267f780f91e1a099c1328fe91e8a022415e82e5059e3a4ca108f1e81133c342de845f1f2e192404b8fb11fde16fc2e0822b1dde350c7c184b9086e00e4078805d01121114265846b1ed9132e24c88772cc910de7d885bd08be3e5c25c860303f2394c22794971eda126443b8e3484573c342de845f1f2e19241ff8fb11fde08ac30181e9087213147b6861108d6394c0178207100e176430d8436898b16fc2e084992b7a111422384551f063b6c72944398472394c211c6c305ef03c414c40f99fde0bdc17280f91fd63e5c1ff822b0c06027421184391e3e131441a8e6f054e186c21b83792c423bba262c2e50066180c40382070996131423e8eee8997180c1728033100e081c2ee84c51dde14b47ec84c988ce52d2262c2392b56394a21ccf9f0a423f1a21bc5bf0b82187c7c1845d0875108e7f782f70a6a3db21facf411f8d0bde7f7860305ee3a4c1fa86510c0e1b0c34484970ca202740cd847d096659a45428fb11dde3db472980e100a608e422a967c87eb3fbc17b8e931fd60274020819b018212d47a094c91f8e144c7ec42f78f361e4c7a2877104d63fa4161c6510563181c36186868363099c132953d1fd103e607c80f7036108ae36686cb03633c7c7cf8fc6835f12bc02280ba83575b3410241a5919a1c820bbd4ef0ead05560b781e10339054e2cf88de827b16842c340a3ae66055201fc3ef0d4e1ea2000c5b9045605dc2af80a3007e000437487890b7206940d7877f0b6e04f42b98d7f1bc62cfc1b381b10eba1c8c5e7811511aa0784aaa816f033a21746f083a107e904f601f80010dd21e242dc81a5035e1dfc0a9813d163236140d58baf0362046c1a0836106aa34546a2940b2df20bcc17c8d571cd60ebc65a41ab81460004aa786a1160104f6051817702a604f400085b303560784aaa954f28ba05bc314878d0f2a34d42cb84ff0a8e073c05b80b5306906ae0a9803f00021ba43c487850b7206ac0d281af0efe0ac417b8bd705862d1a17bc1770abe00fc00086e90b72069417b8abd06ce2a1a17bc1770abe00fc00086ff0dd21e243c285b9035606940d7877f05862d241df8ebb09a216b41a08b091e860bcca0542c38586) (q (ReplayFast.packedGroup 6 0xd0e2f085ef016a1a22163c343058d2aa62028409026a04dc553c9c70fd228ba3adc6650eb52a9652087b314792a8e52589e5145228e4526894313961a4c3d983e502ca16e4064873103b23f22550c4a126f12a7601280172aaa02ea54dc40508121c3438589bd0fd227ba4a9c953152727d44b6d555004a005c05c49638fca03924a9d4a1120a254c4fc84d513d6138420184092106426c28b909e92b3101c2048e6089ab1aa426a472d939e1cb450789f089ab101420380dd09a9254e482892900e225b248bc777264e4994480c26723411dde480877723b12406132826b2515021e014801f0806005ca7e9555120225644a98087122e04a4039896314ee422428f900494ef146c28b8ffe92c7100c2049003214a14c48424959a9fa24043de89170b8a07644a8855f0ae6258c76a895894cb05bc69a4a638b52167451c4a598d3a133252bd55530752956741873905f21dc20b4c16902460672528c70b06ce561cb128722945b2fcc6018c012cf62fb2513d2b721e614d49614a078b5a2f1a502c36906ca2c8a501d2e7239a0b4c98d4a0194020b841634a019402432416590b694030b2417191808b171ea42c583ca93db34742b88afa936f61ac277497f85560dda326d1350a3e4e3a325c64b0c9a1ea21b0c361181910ce21989318e325c2a497c32f2db924b65c98ac3023e2bf2495c30306ed243e48391b30932470a483c4a7093a46a2469c5dd1dc5233629f88c38222500a453c4a125b122469808891220a14a488a48918a5614b4983488f8e320dca43ed2c90a264b4243bd1210a4a4472425c25f04b619641cd483d89623cc23cec4db18b91e5697084a725e10f261bd83c904a5122e069848a8f13467411e90728e074bbc31c46f38de61c0c534807714a11c0e03a807315911bce5fa8a7700e22ba229fc7190a7d117e2168e7487b7014c11d8ed687b302a432d825e879761dc2854343859e0b8417290ea858f0b1c16682df25390b1e88a82c721e1073615e86f28393158439341bba9b603920bfc5a70315012e1a6954c800b3f5422f8fdb07b63b040028f3f2b823c1413385ff079607241f581cd0376070c1f68fa90952012c0cd8e8900660f643a280f911722044104834306de3ca2025c3cb07d600141eb8f3e800b06ec0e183a1000a3a240ce804b03023f52025c3cb00962e3415983ef171608545b1404b8096001474482df05923b04afb8f188097001474483cb07d60fb41f78fdf05c60f6c76080330c06012c71c88071022117c7ed874f0a42344c4db8d0d19fa3ef4aec8f1901ee1b341bd817e80970e843ce87950ee100161e5800501f61c0c0258ec08e073f5400280fb0e060fac1e583ed1a763c64163879503764fe43c48d370ea6518c7ed4789800a03ec38183a10f3a1e54a3187728e070fac1e583ed1a763c6416383a10f3a1e547ef8fd50ee21d446898d1b074a325a0bfc17f1e090f2e1e58f192bb23ef47ea87891d120be438147899faa0f2c78c95d90a363ef2381c5191fbd117e002949701f50f2e1e5883c87b7001410680fa879721f41e58f3f07b60acc1f583ed07de0dec69e43db84d609944488fda87970acc0e481cd0376070c1e58ec107b60bf47948319046e117c7ed887704ce21f222fc3cb1d820f6c1848fdf0c060af400280fb0566066c30896f1088a038407897c31c990f6e74483cb07b6117c17f8fdf0a663f5222fcec1056607240e681bb03860fb4794831908bd0f6eae08f0507963b0400280fb04ce0f6a1e5c1c9039a06ec0e183ed05f60f2a1edd4971fb50f2e46c8f28800b0f6c7ed94c708161e2400281210612223a002c8a71d82212c78c8f3f058e0f6c7ed87890c1e00dc302840b056607240e681bb03860fbc09095711e0a0dec13283cb000a3ef479486d906061c0a453cec110963c6479f82c70f1200dc30283db1fb6102c15981c9039a06ec0e183ef0e8a0484ab88e391e0a20341bd8265109e0f2c00283cd1f7a3ca40be810706064eba3c4c7891fbd2246a968f04911f0facadd484babb23ef4425851d1fbd212eaec8fbd07d653b442543db87d61e247ef83db1e325764a768fbd1097147c74443db907a570478285fd081607e401b82670242223c104880d109e0f6c0be819b1e7e3f541bd977887b7570478282670bfa00dc44782091016503420581f902421e247ef83db109603e21edc74507b63cfc3a98fd487b70fac1ed488f881607e409087891fbe07240e681bb03860b04a338f2890fb5704782487787da2fba425c4a71f5120f6a1d8ec08f1314bc7ea478581921384a85477f8b7e55023aec6df05751d5614194508ceb154c22141a383be0672075c645093a19d2072c0e5034603aa35bc7b310ae216446788c30d6e1c9a37ccb57166e13645a146f7837e0e6a365c7b102c2169c10e46af8e260cf419f82af06ed1ab611d87268d4f60cca1846a18f5e5e42050c25b01425d62342d7e72fe919bebc187e88c53179c2ef86388b8f24bc496802a8b8713dcac3415782ae076c5ca45af8e3215ea2cdd2fd2c8a4c622c3c0ff0cdd1616c138e748aef076ca8f456d8be2178c346455b8ab6334c1d48ca88ab70ef41d28d648ab307e487692a5059a448229ec365163d13ee5ae83631b2d13462f285dd0c71132e25c84ca898b17a42f08638887317ac2f1863887eb17bc2f0868487c3) (ReplayFast.packedGroup 6 0x178406386fb07ca101c3768a2f13f628dc0a984f710a24e049b588ad097a27ac5128953147904e60c580c712ce04e41d9ca1d14ae291209cc0c7080a102409c87e91466062c4b383f5027a0ecc51c88df09ee228444c958712850ece063818b14ca259a09eca6514c504e60c580c712ce29942e18a1d14c6031c0c58967148a299451c83f507ca0ecc4e584d51452170c50e847303c224fc49a8403080e16244508899027228cc09e8a4b0b965cd4504413d87ca1ecc09e45c387ea0f94063818b12ce0ecc4e58a4514ca28e426a83792aaa27c4551891289ab16d449f8935080a101c20484d512a626b452585c30f6622b444d8139165e28ca1d9c40708121cac3988c0b1471062e06383b3031629122e1c6970d2a28a44a98a4a83170fd406383b30fce170c0c547e7880e102439587310b2628e20c5c3f507ca031c0c583b3117a24fc202840708121f9c51484d512a658f44d68a4b165e27d451c86950fd628ca3f3c0c707661f9c4b68a4a8fcf031c0c583b30fce27c448947e78b720fd406383b3127e0f94349815f03aa0324a1587e7128522f620384090b4228e45228d350b2606d4a4043b387660fd40be85f30bc2031c37d83790052100c00b84090dda04a4452c3dd264120c65978a288317031c0c5872f106228720c5c0c70316227e2d585ad1439062e06383f5106228743d683b30dda1d6446d88e5108e2174609818b134254cc4c2483182fa279a063c959018d1fae44f88de8f17076cbd1472d8806101c204933b26fe147c89446b58f6a0d9cb5e45c38f6a0d0a09ec6932e61031e4208a37027a031c50a834307ea1ed42ce85f30bc217bc2f48953144a162451888a50d2e21744d3898f1e56273a09ec5c3018f28f40638a37154a0f941fa8405081216d439889fb13d6200c456878b117a2144418872d0d6a271c3f48a2f09ee04f235ac5b5154a27ac1fa89fb100622f43f589350d6a24f41aa81352e7d04f609e86b592be28942018407016a12d4486865f0d6904e627b81388e5b17cc2f085ef0bd2135439689a7121a51e4122898e818f290450a8a3d1456289426a8aa507ca0fd451b85b50e6227ec4d389eb121a1e2c06384e70fc6039c0ec893c948328543968a2514572a945158a3714630f941fa89fb2f1928ae3498a3c87eb0fd45204a1fa26a147488b43f587ea25b6a7e896c943710142038409224e44b425c912287eb0fd4c1d8841804a005caa7951d01710fd6012801707ea1eecaa794b901750fd62f985e10df6286c5238403081229341fa85a90cc64e8c9ac851d27550c7e48689e90b6a0fa442087d1143e0c7c0b2829b27be277250fc95f07d224340b089e90fa124fe20284090e1624fa4ffc35d06d21cca4fdc40508121c2c3868aa693f30f3c69949f58b6e16d451549f1a9fa60ea4f4c0c9018e27a24f3c4972e292706202840913821fa450f47e7880a102409b81350fcd24fe38687e6926b157c2028409126a155c0db970d0f1e4fe44f34935927e24d24f7c3bf0d9521f643e85290a224bb2412c6d310490fa61f183e90316269a4f5c6930d2a27a651284d5134d24fe2b0893e93cf29042b7893c939f0a3448649358be617842f785e9146215bc49a493f8ac624fa4ded55730892676ab9958c930700a400b812890ff07143d448698c0a5b3a412c0ff06f60a9c4128868885305b41cb400d801a21fc21447958f2a4b2a4a8c02f0bfe22d410249298c8a1284338490585560ce419b87970ded239e0ed8a8690e717f4439407fa8be01fa45fc5812bc522be30f8a5e8ffb450c28f93a08fcf272c3f48a3286870d0c4fa472d880a101cbb84343868627fca8e818b15260a5a2e1c6810b85168e2af9816868727d41a189510e8a295c2d145c38806101c25a45a38b460d0c4a88a6513e21d144f485c313f2198c39689f90f5e062c4ce8405080e5dc43f389048e5b0fd44fc89e9080e5d0c4f545c3868625444f48a6513e207843a285f30bc2101c204895313d611cc45f85cb13de27ec37d84f70dda4e022d1c34312a229944f881e1033e1cb44f485a30ffa254c4f5847329f222fc45085cb113224a44f785c313f51ff61a189510e5a27a453289f10e8a1014203840913f20fd4331974313d62cbcbb889ef120a13dc273938c8e5b24a40ec80b512090d0e396818b133a0fa44f389fb15361eb455589f506861ff445788492a66260a3fec5b50b7227c4b1e89ea86872af43968409080e273c50789f102c227ec3d68a9b031626741f48aab0b6a239c1a187fd137a51f44f749bd880a10243f489bd026a24a2396c40708121cbc3964aab8316267420284070d221a5c26689ea8687062c4ce8405080e031c06583431209279e0be971492a710142038a5886875dc44f5418b93ce0d0c4ff818b1556254c4fc84d513d617842f78405080e260c1ee86870cca4c3498984b92631062e55589e7068627fc4a989f90f5e25442038409141e27c42d389830cca062c55ec1d312512aae1a189e713fe25441e3898292a70a344a949e792a654744fa48bf93d2100c20389e72ece54aa1a1c953051a254c4c1834313fe27e426a89eb0bc217bc3438407081222fc50789f1016a27a433284072e8522fe4c189ff13f21a4c4e783b1016a27a426c88bf14ca27c21a1c953080e5b444f8898309aa27ac14689f9068602d44f486672e85)))) (q (q (ReplayFast.packedGroup 6 0x215c41f8723131a26c40fd82e68e4716244ae89b1023224ea351c17f0b1202d42e3871f0d4627ca38fca350b422572351c589147616243db8a350d4625722c4c17f0b1210e2351c161043917ce0ed83630315171e1d085c70bde26044a783af139917be2f78947074e25f22f7c3a5077625322f4c53f0af517864c089fd076227322e3c1f703ea0e5c1cc81c10f320dfa2e1c5e30bd618ea2d2c0150bc64f722c4c023002a0a34aaa80b88a87178c2f5863c89ab13544c8866b1491135633386631329131606e86a906fd05fe148817f0b1258c20bfc4d5098a168c2a1817f07660f722a1c0150046168c2a180b88b4702d414744d59336076c48f417f9356268c4cd84d512ee05fc33289a90b121b2c4a4417f93361ec426a817f129202d4c2189a4898b131460289a5098a178c2f8951d29fa1a1a2c4d5551349131614784c509aa07c42c491a3016a46744cf84a92341131600a80230172252426285431355131626a899b0f621b2c4d183b3133213144d24589851e07cc26a89770b46099c90a80f10b1241ea2d1c28f09aa07d40f991e301e240f42c4c23912d113564bb899b074a0ef41da8999135613544cb45838f5e1d6a1d9c1790765150ea8e89a489ab07dc0fa83d1296d13161d3815f043a54742d689aa89831a8c14544218842220444a84c10f0e5a2a239c017016205aa226c60508aa5f0a224c5431d1d102613e8290880f14c428f92e8880b306c47485a30ff9100e84384050806114c224908e880b100c83f844d2105100e228845908ae4cb21fac03111e10fa62d085ad1c1d0ece0fb81f50e860e7a1a1c57f1a710c7e52783f083171edc7a8413d83b61fc449b40c7a30e462425c918a8177463c978826724a9028e3f1885907e1021e253986d28e900a6b629068804b1e643b8401f8fa21fd40c140178686021c012890d13d2028c0ec801712b228dc00f89dd0e722aa41fa89fb07d224d43da83672e2226cc014895f2e46271c18f9508805316d40144025810e005c0128a1512b228dc05183f5126a17cc2f085ef0bd202d44af83430f6a5d144c740a3810e24f203fc03100fd021e42080168053046c0514017818e04f44b380bb010e17cc2f086fb0052100c00b89430252046c50f8a1a827b031c522802514ae2872063c0c707ea1bb404385f30bc21bec491837525cd031e063840508121fa409e40c7880a10243f483f50dda021c2f985e10df6007c20389dd145e283ca128a368177021c2f985e10df6100c20480c7017613541fa40bb87ea10142038409027a2cbc05d955508e504f60438025003e0fd40148017080e102409e86ed13ca28745198943141e295c51c81292fb6259a09ec0870be6178437d84030812031e9a4938f0a2e4e62043c087027a17cc2f086fb0052100c00b840903160ecc28b80c6876700a400b8409274a14c4094913c831700a400b84090a5e147429a81292271021e09e80870be6178437d8405080e10240c583b303c255542e48791099a11cc25c936b0a2e4dca239c0253076282a1d9c0250766062c53280870be6178437d83f5080610142038409142a0fa451b84b50b3e610432f93a5145e11cc26244d58dda2912262cb2f144911ce25d8583148a00043d6986511b627ec401413d827a021c2f985e10df600942018405080e1024532818b26b652449a88581142228844a9983a831700941fa86ed076504f604385f30bc21bec1fa8403080a101c204813d031611cc37689672e8e16849a6933109ee12e44188a3288e7100c204935b26a216044ad85ad2e8d062e2f985e10df6007c1fa840313ca2764376859f26b504f62f985e10df6007c1fa8403080a101c2048a0f136a27944ea86ed292102ee2028407081214e459789c11452255cba08932810f17cc2f086fb0806101c204808726724cfc28c8588810f17cc2f086fb080e021c20493810a2e1622043c5f30bc21bec2978588804b131426a8025027a17cc2f086fb08e60fd42018a450b121bb424c935a804b131424b8025002e021caa794fd0175021e262895312b2021c00f80290bc2005c4ee818b0e5a162418d93df0251021e2ce808712b228da2c4c403080e102499d937f0a3a4e22239c4730806101c204933726ea145c9bc447388e6131426ad4fd092e2a72043c4c50b56021a239c01f0812101c2398a0f13b912f6386834f0e4511ce2628953031728dc2398a24827b125c44f85a9027a259a0a9c1610b4a04e61dd821c818f04a4a55401f803e04e42d483f50dda125c2f985e1018e1bec2f78403080e4e249ad84a10d1a4eaa00fc3f502721eb449a8405081212f453284d514221bb400f87e9141a1c2c0a9871f1141007e26a8139031612f42f980c70bc21bec1fa89bf003e2424a7e84c4803f2994508859f0dda1eb42018409295624d4014801f004a005c08a85c703b25cb226ac0c70316295c25ec0c706f2100c09c83f50dda0d0c1d485f30bc21bec20489831149062e25e818b12bd12f609c8a65146e167c09c83f50dda135439785f30bc2031c37d83e5080a27ec51b89c70b6a05942c494f90b8628f44a98a250eb212f425d93688eb31eb439783e51006236cb8183428b8727ec3d6893513d62014467971706aa24f22c4c6ed0f5a1cbc2f985e10bde17a444e88db0eb20ec44c744d5880a10243f489f507ea04e43d6872f0be6) (q (ReplayFast.packedGroup 6 0x17ac0fa90cb23e2477c07b852d23da18f41ba844508ce0c5c8f2962f1dbe20ea478c1f103e607d4c01826711e208e411e97e291e307cc0fa903b046e409a474c0c504e6572a472c1f303ee21fa46fc00d0742249448a892707a20ecc0eb89411272169c74a48db818a09cc0fb81f30bd607d419b833b037e1e5c1cf89e106d2249245ec337067606fc3cb839e914303140f881f303ea08541a588a0915b03140f881f303ea26ec493821506a22282452c88709dd2286bf1914c90ff14fc1ba41c3838621fa2c1c3b10b05227e1d08a0091374edc71b48518192537233ac62d0ce906be04f81ae861716ec18542a582760a92424c3d1301120fe04e94829063000473f482f80023d62402c0011c8d1ff60008fae8fe3000477247eb80023ed23e8c0011f151d660008fa48e9300047dc46cb80023de235cc0011f55035600b8273018a03521a4c3492d1d198620597ec89af135c9da45efaf9a39d22f0c1d30d7106360ed818c8b470d9cb55456d8f5a5b221c1c6d91cf10a56296980084df075ca3f41a9869a385a0b1c7b52d0503f63cb833e8107226c04180b529fa284c521866b01fa20ac42c89f3001a0e843d8885081fb00341d080c504de615c12289b1079e276a041c0c501062204a7e80fd048a263207ec88129fa07dc9ef89da810b17f43364083818a09cc14781f727be00341ea94fd010626c400683a1018a276c4f98a2306ae3d8c417882d1092214c42883f10ef253fa006c0c5003a005414a8085087206a4122800d01fa1f443f8400d82c60034aa78970810b10e40fb81f5001a52dc4be838312060a5400e801512d6021449280710fd50e0e0b180b503ee07d400694b70706277c4e882950bc617c44be86890cce20c21c1c1f703ea0034a5b94fd13b50a560d48163001a553c0fb81f5296e0a544ed41a982c606a40064295874a27ca10ec0d3103106a6aa7898c82c7058c006951d11b5067e3dd944282c726340b181f703ea0034a5b80c5048a276a0b1c98d03ee07d400694b702c627342f788db03ea07dc00694b701fa25aa0b1c95d075e236c4b880fd83ea22b2006c0c504e60a3c00685a3043a228442080c501fa53f40b182450b5a25320b1c5e30be22104343800d043a178445081f524ce19944ef896113ee54c4ab98c1281fb087442080c513e6276c1228163114200342d1883f033e08742f080fd1081067e006963082c7178445088410bc617c40fa868724ce199451d40fd818a1ec44288853105a211c7b194d713a654cc4aa400d8be20ac42b680c504e602d414a955513e6031442086cb048a07d42f0856d04e602d493382952aaa22842d187490cc207dc921872f0ffa227c42d88530fca20b44238f632a0a0e0c0d4819f01fa058c0fa81f122c6079c51a88ff1216288c071847f005e014c006925e8adb031442086cb048a17840fa856d24ce1d649d846cb8b46087445086cb0b522742365c0c5043a09cc05a82952aaa276a2d1c21d1142210406282730d962014452866b0b462742452c5e10be20ac499348058d96178442080c50be207d412288050562499a402c0c504e60a3c3acc8410bc2031412288a10cd603c405a87590fa225ba365c5e1108207c436589010046005405c8841043a178441885f105611b2e2f081f524c908762f088a103ee07d41d98397100a05b4452821d13861b2c4a5421d91be07dc0fa83990f1a0e5c0b683b311420874a5c883f917a257210ec1f703ea0e5c0b68841018a229445087b102ba0e6439585e103e207cc10e88e5128a085441f48e5aa4e076c48a48df83ee07d41cb816d11b7008c00a80b8917b169c51a48a583ee07d41cb81b507321e342e489f28bc3228442081f703ea0ef41e385e10852253a450c84103ee07d44fe88a1074a0eec4f1842912c922864508911108203140fa8975114a08544e4880513c60914456c7d101e240f2452c84103e217c40f981f5229e478c13382b1242922867f880c4913f6114485489baaaa263244acd5113e522060628273051d21466a883f6908326340628273087253f4147483fa3c6099c8a74831818a07c40f981f5242a468c93380f1048a41ec11c896a900b07dc0f981f507320e5c3cb96e68ffb03140f981f5048a0ec48f147f1810a1fae0f881f5207a404c13386c320f51f9e122896a8fa307c40f981f523c608e48b1475b8bea178c2f885eb12391d6606281f50762091481e4723847645622c4c53f0af113160fb81f30a7e6082173c0e105310316062858912e105fe84f91c9047248ba062c17f05ce0a342c4890b03e607d40bf82e70d3e0a2c0e0858903ee26344f980c5098a290cc3389db147e1ed479540c582fe0b9c0f9869f03ea0a2c062858913e6077442d87e5127601c407144d5b0ce0f5a262c7b130c50b9e0bf82e7098a1d642f885e30bd60a64068837f0d1203c439194472c6613523acc2e70b12284a262c5891426162451d858902fe1314bd5472383e207cca2546a381e25f422e3c0c901d10b9e14c85890bc617c435182e70d0e28ec0bf85890b8e26342c486651485171e3ac8723016a171a3acc3b30e5b02d41ee472383e207cc8d19215047203c483d42e78d460ecc0bf80d106fe1e643c885890f4a02d41eb87710dd227cc0bf80d106fe1e7c2c481f703e628ec173834106ae0d2c19c89ae85cf05fc2e385891eba) (ReplayFast.packedGroup 6 0x160475f4165923e16ec4898b370f361e4c3b883a10b7616f44898dcf0b82370466785bf1b921cec2d981370ffe54ec5e383d31aee35840ed83590e6205941f28d03023a16ec2de8dcf02ca076c1f185bf1b9204dc2e08dc10b661fcc064828d152d1ffe2df85bb1d3d0f961f280cb0ffe548248ec1bd038a248448e49279f2616047e049259e6e145c79e473b8e76247e48985bb0b7a247c6e7473b9222244c39d49238a2e3d9a490c9130f361e4c2dd85bf07aa1dcc7a0941f1d3e52747b385171f811cee3cd87930b7616fc2de8dc9199e373c6ea8d770f6e2cdc4908d2307aa1dc4374873b1bad24862dd8b3703b616fc6e483b51035247e2cf8dd8923307ec62945a7922616ec2de8dd91b9e169c5e346898bda177c3444915922616ec2de8dcf178e16040c08f3c9227244c48a849b093e3d6ca4b8918922b24547aa84a51f192456a4b8914923b0f540ce46ef98e21bbc637491b801e3c9a48cc913122b245425484a31f1924567ce849b1f6d244e2de85c128b124462dd85bd2a762f1c2ce8be2921b2c3c55b83a91571242e01c94ea92132b6c2b78c6e920724c4480d5791a7123fe6ef9819168523f60cc93fa856f0aec15b82e9073923ee304962c91f3020c48c48f785ca43a247ac7370ed923c609b95fa917b169c45e48e9810625ba472c0672c9d1df60bc87432b2614241cd40fdae460aac13780fc81cf039c3be95430fbd237e8d282d122ed236e06d802a91af089ca9a48bd82c2518498f95a4915b55e48b7987e914312bca2785dd2759225613385ff10d62194408940d0da203e415e874511a5210e855935508aa4e4a2f5c5eb0c4e1894035802a9077005c0bd43218f6a058c1a7870d064120a604d9754903704741ac8563026e5b841f847cf809211a239dc56f09ee294200bc0170e7513f600b84fc8f9b005c6614173802e05ca3e5c01728a905ae00b816a8eb7005ca3b471f802e545a387c01730551a6600b93028d1f005cb1f4669802e42422fbc0172c81033600b80cc8bc7005ca4444f1802e50d2262c0172439100600b86988767005c46b40c3802e030a137c017279d09b600b868e8057005c015423f802e17da0f8c1f703e207cc11f915d059a47d211fc1f703e207cc172969e843307dc0f881f3219a42ca10bc0370da2546ca3a4083818a09cc1478217002a17d42f185f10bd6020c1a8891c83fb118431d4083802a023c10c823f042e00341d080c504e6178c2f582911302020c0fe89470f4a075c1f8885710a6210c416870f1a5626244c3845f0c7908fe00683cf07a20ecc4a38995131627bc4c04219842e005400683a1018a09cc4bc834505220a3c4c0808307ae251c1d981d7131603de1f880f710b5085e00a81f303ee25ec29f8989018a09cc3ad899308720a3c00a83690ad2020c4a3898103a6547a0fec00d01060f720f3c78f2b1103de3fc826e811f00540f981f7018a08544bd853f131209cc2f5891b011e0cec4c987070ad2003400a89930742168c4c0408f802a07cc0fb80c5042a25ec29f8989123600341d0827306820a441478981132610040ed979480df079c41d40278bfa23b200ac881002a0ddc0628273001a0a4404186c307ae0f7c0fe951d115a22844e24015801a0e84062827303ee07c42f180230bd607d400a82bd00de0a4414786ab0106038404782fd05fe08fc10a80c1004e09b424b916b22be42d48b9882901ee20b4b17863d1ec620ec22281e7911613ba013c0c5048a08fc10b821504320034047834104e60a44363828f010601bc1d081f703e6009c0f3853f080252e444a84c5076627344eb979513c113160f885790e3e4752200c55f2b3e13120f3c00d13720f444e44027818a09cc14780f1048e003417f82fd11d20af43a283dd076613c401381f703e2079c8bf91dd218e03dcb1787cd204600b43e54027818a0914124800d05fa0af42fa81f7004e07c433488bd0f9e42dc200881b218122f600682ff057a17d40fb802703e2460420091d31037239428647cf83ee07c43a6917d03df03dc36681ee89e323d447d89ef11f908fe006808f05fe0bf41a080c504e60a3c070829101061aac03782bd03ee07c401181f303ea005411f91492296455c859915d1036091407b86cd105a0a9c69580c11076125c44584f0811f01bc47480c503e207cc0fa808f229a452412288db115a22841b18920811f0314139828f0522020c474800d042a023c1e883b303fa22b44a589c913de270a0fec0c504e607dc0f985eb03ea22f2047c0c5042a09cc148828f010601bc474800d074207dc2f583dd03fa0cec38387cf2a3a13140478245124a27342d189e0811f07c40fa91610476023a3e7c0c504e6570a0fec0c503e207d445689b9124209141b1916080df0314139828f03fe23a415e80c504e600340fb802303e607d400a80f111e20bf417f82910106030403787cf20aa42c481a904d200e07f43668219042a092412280f70a7e23dc0f747cf83ea099c7fc904f0a66412a0fec0c50bea07dc01381f303ea41548589035209a401c36682190492091407b81ef080223e485383b30a1901be24b800d05fe0bf40ff81fd057a03140fb85e303ce07cc2f5823911fe0914123826711be48fc8f990db00de052c03b86cd01ee48ec153883b0c7a083c3e7846108ce232c1fe921691ff125c0fb85e303e6))) (q (ReplayFast.packedGroup 6 0x451a2abc26d0aad25d6056802a92db0b94885496991e218f24b3c9610421259632b84948b1f163c0e14825a7164aac93f9315104a4dda4b0c5910929257e00b859892bb005c2eb495b859a0b64949495984ce461a4abc17512ab05c401545538aa62bfa4a9d2c7029a445a4a7c8f32ea1044e09d8112929b0e74bc148df858e237c85d494b8f9a1dea4a4c0d50515251e13e83d8928b019403081ce92870e440e7494189b2335249fc2d12cc524f60c781ce917f127c45f493b927624f489e852f223124f628b8519224124eebd2914492730374a0a49378ade544a49ac3690e490ece30383b3305923964728933926605440a590b8926740440a68ff691cb5ef480f42038bfe080a044c08911c924c604494ea92170224485492f811261e2325c0890c95162e044858a879702241e54927811224ba492c0892ac9028604480a08ebb02243ae403f811200fa491c0892f4d24860449874923f0224b23491d8112612a48cc0892ec12456044987692270224c344235811208d2488c089295923ce044964891e30224b2d42118112084246ec0891cf91b7e04486de8fff022475247f3811255f2278c08909e1042e044810a8f530224a7b47a1811255223cdc08928811e4e04488f28e77022446e462f811218ba398c08928651bf604493f48d1b02249f4463b81122b32309c0890f51073e04481ce81ef075c1db80f68baf0224c3b9684890f113c25c8055090e13ba21fc08911ca10fa2e0c7011d061bea2dfc5d308f116f62eb85d508f2002421345bb955e375a2d9c03901e2169ea0880bc8b03187c2ec457588de189431c453ba9660cfa26ec62508dd13162f3870082cb0084130408982ca0222256c2f1284110de41a858687cb1b0c353435386aa0d4c776431b847a56f214ec62508850716313863a837b1b0ca1841a18a7650b20c3c57908dd059614e84dd037a1e6c3c985bb0b7e061c3b981650a36143c0d081c508ce15d20e2c4371d1906860b285170a361e6c26e8793030e1dcc14e81bd086e39ca0b2c79b09ba1e4c0c38773053a3cb40de81651ec214c40d04165853a3cb426e81bd02ca1e6c3c981870ee6068621b8e8682cb0a7430a81bd098a3cb40b2961d1f4e12bc0228f8f27ba12e422d8f7a830f06f4262829d1e5a05940c381c51ec212b47c78fa7097206847bd41c589ba0a743b58f2d030e3cf430781bd0f3607142988e8707ca0c6c1cd43e58b762e920c3c29d037a1314287851707ca061c0098581293a3d9a2c0c1a127de3e4c7d684b91efd061e28d83e5037a13142c081a1030e3a0473d84b91ced160628d851709ba0a743b581bd0f2616ec0e28f371ce64ebc52a8ba487cb170441e429d89ba1e6c3c985bf0b7a17043b683e5309e3f0c0108507053a3f4c28b8f76853b146414e44dd837a16ec2de83e909ba167c5f344dd8b7a16ec1f48be287cb06f40b285bb0b7a0f9426e858107d21a0470545818b7616f45f144dd8b3e16845f3868117c913162c085a10b7616f42e08de687cb13142dd85bd0b820f942d08de709ba36b42d984b90b4e146428785171f123f8c22d8f768b6705947d1852f09663d521f2c4c5037a16ec2df85bd0b0213745ed8be3177e13dc2d384b91f463e3c7a083e48b4f169c292852f07ca3d047e08f7b08b63d822d3cfd328da3e222c0c5bb0b822f4a262c4c51f4e3d047dd83e58a660f92262c5191f750f962d384c4837b06f41f28f2d293a5874746850f1d0d0f961f281bd0b4e14cc28d85311fa616047bb45a79d3a14642978e871ce61606233949a898b149474643e5837a16ec2df869b1fc614cc74641bd833606f214ec52f1ec1072e0ed88f0837b0f940de829d03963cea14ec5bb0b7e16f466f84f719c9072e0e581bd053a0ef42cf85bb0b7a363a0dec3e5037a07140ce8f411f4d0f960e581bd038a06747a08165016a0f9479e84c50b7616f46728e0f077a363a262c1650b7617042cf8df119de2ac426f8db7098a3e3c25c8f7b0b0212cc7b0852308c2249a2c0c165034212d2262c5c11fd620f478182691f990f962dd85bf0b7a17041f28de709ee377a1f2c1cb038a059405a81bd015e067414e81650b7616f42e0859f0a1e146428b9653098a0f9425c858109663d9c2308f4e8b03059425a81a129923dfa262c5bd0b8220f424a95ff1e910f960b28f391eaa1d4c2598f9c853b16ec2df85bd1c0613dc70741cb838a05940de819d1e821e6c3c987730966072c14e949d12450a767a085bb0b7e15e47e041cb8a1e148c7b041658b76244c0b28d23123e24744884165857a0594aaf85bd0b7e072c78785bb1226373c66785c128b216ca0e5c1cb0f361e4c14e876d123d0a762de85bf30720af4488955f039616ec2de89131b9e333c2e094592bf20f94135829d0b023cf478b819b059a3a1a14ecf391e2a066c1668e7a83970af42dd8913199e1cec0de81c502ca183c2d3891129d213146b083ab039617b436c868d0ed60674a0f892483970af42dd8a1303960a746a544c58f3607149ef8e5b073d072e30781cb0f420cfc31384c50df90a762dd8ccf1ac20a7448c8ea68b4f16f42e08ef1057a16ec4898dcf199e16fc78785a70c2616ce48c83e48b4f059436d85bd0b7e3c3c15e81bd038a169c770819c8b4f05942de85c11de216ec4898ccf0b4e2f1c3b583c11cda245479c43e59d6e) (q (ReplayFast.packedGroup 6 0x57cc918944b2f86313415e86f12ab24e6a249ca43287603c414684530a86487c0708a6504ce124c31295790c7a47ac30497c104724a143788c4c8927099c135926124d63c042ff943b01e2299407986c70d7e03b414680e12cce49d402a8493047a08e492891eb0cee189ca4794fb065624644c488f32ea2184c4b084b489273124603967d094220ca229d8532876290c078828d148e1894abc863d095a124c229854928de49c442182650b5e4c122a4c625051a55e4a1d8a6308b21524b5a916504d216bc8cb45918e8a19b22a4c625051a55e4133826b24b616bc9364453892612b4a1d8a4301e2291c312828d2af211542298a1d1086413413285af20f5114e22984550c4a0a34abc943b0a925ad480682690b5e404a2a4c625051a55e4133826b209216bc9884493948650ec54d84ad2876290c0788a470c4a0a34abc8493143a4a0c42182650b5e4c62249c6250c7a182414695792876297c53280310d9e45ac13485af233910fe31296a51312064c07989190d8e1afc21f97510916110424985490b22184a2d7d6a506ea16bc4f746cf84ce09ac94291eb262208e41ba8377062e0ba417e92470d9e4392256d43b148603c452386250c7a18241469579095a2a7452b8a93051a55e4a1d8a6308b22a8c1338a4924d92a76a1d8a4301e2291c312828d2af218f430484ad08aa00a4549845308aa189431e8609051a55e4af9943b153a2a8e52496b4953b099c82790490a6a14747fc95b3208d12b62568a9ba4d646ac1339346895b291c25689bb1527292442144adafa2038452f96a514ca12b48c58a4991b226d6b57857a895b099c13589b5250a47ac98882db10d2203c3ed959921ca12b45244a65a08a099c80d4a5fad6a099c822845724fd291e6ad8a4714be298c22791a704ce49a2531d03f04ce405252fd08b089e4cca52bd2251375291e22a84472126405c13390409487487c14696088763290c5238b9d07622eda446c3ed047e274436f833a80f715143424007a352469c25c84ef110a223443687dd000e01ea289d1cd0a26471252ac7190af1294625c89aa949f18d431981f50d8e1afc63d832b00321dfc12d490387da1c644818a098cb2184a1cdd80d16390966850823d239502860fa8a0106ee0284155877f0f2e27441cd825912a910fe732969d087d280605083ed071a0e2c504439587da050c38c81cf072a184a12ec53f30fe34e2050c3ed04ba028432c8a00949b2b2c567835b15bd292e0a1871905560cfa38dc6230e35292619b88d8948f0e941de8ba8948b2434563455b8ab635541d88d7c94870eec1e383af1ab928fe51f8d710762354a520c7b90edd28fe1de83a51abd269e48986df06250f0e1da83c107862eda265c0970c92132a4bec9a712fa0b6c89a4a3dabde585a052c0a52d2128ee17e8126856b0e1415a85ed2c6928e64e8833e946f04643994a358efe0f7250dc3df14360f724d7c1df07b923ce0ef8193016223cc4d7464b8c0e192a519c8f1288d28c63138945135d28be3d9872693631804302973723b91cf61cf873d136128ae4e99144905301044144a29829244ca512c2ab07b925764ae861294471814b3e4a218e6e0f724ddc9bb20d1230e461940a8eff0fac30987318e621dfa50fc65d0f992876b5991b29087210c50e908b08a6428250ec45708b24d1a50ac7971429286e174839e8d0f4b9c29a92c68c97192c34347cb81561f2a1c6c6590719285632e89d094271d0cb584a1180725a6c4854a0f8c1e234c3434a0d9232030233ec6830cfa2742505c171039e04241cf4a09839e2806196861290330224221438d871a09722a9c9152925120e2418818898f154c26381ce93fb022422049fb928a08b233fc67f0ec6274430949f780c208ca4fad19522ea0b4485c49f3816226ba4f8c1c713df0cf419f82e906ed27b6317823293d70cac30949e98a6224ea4f3c93b0a6a52aa3bfc73d047d1c563bf8715047d27066a389c11b2527962a681ce93631d0411f414d9362401c0a690aa93c724544f0c10b2925277e3358b5e93bb55d47e749db8716064c1ee49d993b214c4bfe49d9a59a14d497b49d78a5e43fa4eac5350a664d4a4e9c52b0a5a149c9ad49d18e2e1c4c11f49cf802e05cc2cc49cd8cae184a4e5c2ff07bd27262b79716938f46148c8853121712716309839f0dbe1c6a4e1c7630ed2184a4cac995138641bc223906c9387113c22a92fa93830d5458e49bf878e2c8a4ddd2cf08aa4b924dcd2bb20b2115495b455380ce154a4dad03b24a21154926484b813a212a4d9c00d0f721c3c3b749b182a205248a04491813e124406085e528ae08d610982b3039e09bc11a49af846605ac13781ce834705ac0d149ada43e09824d5c5fd094e26a64db88ca8b9b00c402985cc934f25f485f49a5813a196ca4595930929268ebf283769343264447f499facda0eec1de8b708b9b01f4b3e87d50b9a3ba24cdce5909dd266630386c12965265e96182e521e5229643184b9114925b64b6931a932b4c24839844b25fd264e3b289129323466c25c9198931f1fccba842dd85ba46924c6c9190179262e082802a931303cc07681ce930f030c3b64985802e25924c1c9ed0e65165e0b985968b27005c2c9418183021d4c5cb4981821205124bec2d905ba47324bdc7530ea24e6a4bcc60300663c224bbc5ff0c06) (ReplayFast.packedGroup 6 0x50ec043849308a602048d980f1056e189431e85f90c121904524843b136e28fc8d14a57892e5a5251fc37506ee14fc1558b9f310228fa524c0f120461aac07084b71352192625291d88c83600c5689192856f021ca1d8081236603c481180310d8e456c521917115ea124c1468453243e0384b3391bb0c3e0adc32491c3289e027c24a8969016a19045cf91a28c9312641a7c64904ed0ade8ad902300a6600c8c98c4d186a01f41a7825daaa61f52040d43b010e124c52184530d56038407882b722ca298c32382690102189431e85f927b6292412e84b714ae297c25491b094bf60942774a578e9a46c212ec625287609748cb4a49a30a47e45684081810e114c5218493056e50ec8b28269232e191c8a880f114c61b1c57a80e12cce469c30f808112d246a424e827692d3487ca27809f092a02d452388f50ec218244b44a4787be0f741748a1281034544029918523f22c146268c35062e0d9c111960d01010adea1d8af50d56038425385fd056e2584312863d0c1203c4a1d8a1da04a14bc81049b78c4a097215bc5fd094e1b1c35f80f10d560384b3382b712c361b44654839a2c209a48c1435ba29209a48a742b7894e487ca1d9017201a402c323826904ee404c80c944f013e125405a90210a5e4094304863d0c4623c4a17876107b909de04b84b910725782043c49314860a342298543243e1aac070808704ee0adc1098627296a523cabc94fb056617e43049667001e013400c806500c226241ad832b0422258436797b9087f10fc132927924fa12643e0c4b9099726dcb32443fa4ce4c34265931286b703841ad92cf26ba08f416d942686b70a34abc80e106b610fc11e86eba4b20994960443f989a30d43e0942686b7599c10982b30d5603844799697092e5994b3e8863047a221c96b84ef097212b496e42b784ee021c2498a4308a6038407680f3056e189431e85f90c120d6c21f80fb24e248849ae82652f860b9498282bd0dd6447a21fc6250c7a1824521845301c210fc4218239089a313461a87c1876a1bc4995443f81c220ca1adc2b70c4a18f42fc80e12876114c043827701e601b42499803189a30d421f9221259e0d6cbe1443f88a601b4a1d98030c4a18f430485f9243e038421f848b0f820fb4b57844113fa0134b3e849727865d423e0cc4d160a481497c86f1089910fe62686250c7a18242fc8e6508760134b579427160a1bc497c42b781c250ec2298a43010e09dc01781e909260a3490f95f32cce5ecc21f8a1d266649c491083fd0472301c03e8c49048e09143ea84b90f82309c409933d01ea22bc04f8495062e0adc5094a1da43e181441988430472113461a967d076a125c24c944f2625210e8f78265242920ceb118377057a0bf42269804887f5ecc017806d3006313403e8c350faa1f743eb881310d6202421f933324424b3c1a788ae887f18144658869092e12641ad944f25b909de043849314860a342298543243e1aac070827904ca09dc10986272a0252d4abc94fb0566422c83d86092cce424c007801900ca018407981cf11e65a5c24b966510c6221c27784b9095a426213bca43010e09e413280f1211641ec2a48453148650ec13c826520f609dc312863d0c1242c472a921f20d2600c16d8c4d2b7a1c7424b843f215509de30280372876424c13b8549ac460ddc85882fd0a6a401a13bd0350c3e015c8349803160a313461a831706b609da13cc0f12099021e521828d08a6487c070826704d603c4b63854904f2084ca5a948f2af253ec1598609027e599c007804d00322624043925b24e61bf4926832b0422258436746fd847a0b6cbdf408794861aac229849304ce03c4b6380e1010d1b3e25a969684f3099c13586ab08a6290c24980f12d8e152407082790c4a18f430480ed01e61b3c07d91e524b649ccbe082bd05ca438c375c04103361bf2367c62501c226aca3a85af096e21ac8f18e650fba013403e823d04ba478213cc26704d61aac90f854308a6290c146849301e25b1c2a480e12cce03b407986cf23ca5f0411c8c4d186a301c62487b506b609e41f946cf84ce03844d585af0566479c36784b923d2513c04f849506ea02cc34c8d252ed200aa2d7c0530b5d1b3e13391e72fc6015411e97de8b5f08e4bef45498926290c22986ab01c2021c81f44ad892a2584a0e971284bb10ec2d7837706ea0ba412e449394860a34229854328761aac07880ed01e6124c57a901b22d6472c8d581ed0c8e09a42fe919d095a189ca5a948f29f6182418b800f003204fc4a291cd11e6283424b88cb10c2219441a940d0cda1d141ee83df06f20e1c15e917b0d9a0a8a256c5fd01e250ec80d86c7243e03848ab80530a92473425686250d9e125c013967d2fa20ddc2d782fd238e052c85f46cfa8761b1c2a491cd243e10fc29491c6895b455c35580e12cce46dc30f84ac8a9357cc304863d11e21d8437d44ada036455c02985fd07f612b424b88cb2cfa2184be885d906ee1b34174917a895b17f41fd944f237a12844398d9f10c221942ec940d0dd619b2249ca4301e603b4078828d08a6124c94193472142099498c84ad009a014ca7d9230895b18148508fb30a8650ec07084ad0c4e52d4a4794fb0c120c5c0078019027e4e6c4798a0d092e5994b3e8861047a07ec41a92e506ee0c8c17e92ad2cc644ca256c6052142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc253808681ff03c480a4087a8760a8c00083830102021c07880ff08c20ccc80f43fb813e18d431989850a850cce291902081ff50ec078900d04d2404c323809f06662bd431a8633088a599c23780ff011f17c40fb80c5011e12541228a1312d503feb3386c70d7e03c404f86ab130a08442e883fb014303fc05045f9816600aa050c9890a9a02822e8c09f016202d40c9944f131217b42a684bb84de1c6a1fdc5fd01c2222c1ee4087a8760a8c1998af50002020431a8633088a4f8407886bf0d8e4034043826908c2404cacf901f07f612ec0478970897703c43bf87970cba08fc48989152f6d0feea1d80f1201a0fec062808f0fcd0fee57a848b004603c407986c70d7e03b431a863307f6084438783dd0162066c0c987ff1fee408428d901c87f71e5c1ff865d032608fc1ee89132951008e0798019004602ac48c83dd0cea1c3c108433381e2402a151c0010706099c15184a9094e49ba151c26700020e0c04084450d56038415191e501e25b1c81f823900a60a9e03e87d9111213ca151c3830102111435580e1034b61b4b3240ff837e05c40bc976d005602cca2c40a193120e7c19989c480030e0c146943b07b20fec48383fb0706570414695b107b203c424583792c1219642f68643010218d4319844528761aac07085f901421184acf88d304220ffc1c5839102da465c8bc80010ba213cc442883501fe0ed41e08bb281ff0a8c153831701fe1c6c2a791ac800345441ec91a9088a258411d80010976297c1de83c7175d00063838eaf000211142798887116619b43a5874f0e8e0ef41e38803034a2ed24b0c445133e222e3a2866d116e222c27948d38102111435580e1114b17f44b040a1851a0f64a1d86ab01c203b436380f30142469c8a885af23510286bfb828d2c12196432183d92e3e56c435580e10bfa26ac46597df10ca503433688a50476031c1ba837714025da4b91899101420ef41e380b3175922968a984b922a917e614683d90916582432c85ed2b625704222943b0d56038480a900b203208442d7901708c20ffc80f85112daa40722d7d5e10972266a1fdc383051a0f641fd84a9094e127499d43fb84d617fc1c195c1051a56c41ec80f10916582432c80810d5617e41fd84612b3e08441ff838b0b5e08e4369c4b518a516be22280e112c248221fdc02f04d617fc14696090cb217b432195b12b82111435580e108de1b1c10883fb0b5e5f0411c8053057a01f43ea87d90f86204ca0685910cda4bec3a2838511a64a7a1fdc0f301da00bc1ec971f2876038436988a52432482424383fb23f1229602a83d9135612e4bef920d047a0fec8fe46d381e603b4b0485ed2e3e56c4ae081f524160e2c4c4854d0e36280434c8d7b23f517e613583832b820a34ad883d901e2122cb0486590102111435585f904220ffc369838b2cca41b2369c44501c261b21ffc0f307fd17e6135828d2c1219642f683d92e3e570422286ab01c211bc2fc80ed0d8e03cc108864110e6015c369487390c22214b3284ef09724202369c61f07b21f0c40995e107ce16448388539046e1c6c500905e8c8303cc07696090bda5c7cad895c103ea41bc1c589890a9a1c6c50086991af641722fcd02b205a40bc01b88a528e912b625c88fe87070204222943b01c20e0c0788a65095a46ac8b58269233a17e425591c88bf3455c02985fd11965d8c43097d1106a588c1ba8377239a0c5c15e82e905fa45ecb3190be895b099c93591eb0472014cbb184ab25010e0e1468081088a50ec07095c12c1256c4b8f83d90cb203c41c191ab22ae406c8de805301da1b1c0798211094221ccbb188612fa220d41ba8377064e0c5c29f8a01057a212c8bd858702f2175c8e2438381020a34ad883d92c12122c07886590bda570422280e104d60e0ca24802f01e6084425697c104720af42fc805300fa11843ee886b0c824bfc1c583fe8c8321cc9bb85292ab24df22fccbab00fa1f543ee87c3102621ac2c8932d10e64d7a2c8c61f07ce22bc29c83170e3512b690d84a124510e0e13585ff051a0f6424596090cb2190cad895c1088a1aac070838308c2567c2fc802f095a5f0411c8053057a01f4bb18c530fb24bfc05a940d0b220f7a256d5c1051a56c4b04865907b2122c13585f9241e12b41c58211009a19d44c445f9a0e60e2c2a1c0f304220ffe4c480890ce90e0e13585ff03d20a34b0486590c860f64ad895c1088a03842378383005e2eac25697c104725d8c03e933725fe4cb43ea83ff070a187c40985d925420a7e14f88ae895b09ac146971f2876038490d920f2ec603b436380f32fa20fee5008374870707a484190732062423c1fd966507160e1407680f30422187c430898920a617642a686cd0da6428c1c1909a892700bc8f7927924fa08e4243445384f240d4849834f21310206c29808084ef1a641ba4087a02e406c806900b04ee4062040c28d08a6487ca1d86ab01c2124c0438af501025404a5a948f2af253ec2fc9667009a006403284ad2366408c8dd898914ae26a42a184b92326470c19589668a8759f415b88ec895b290c14680810c4e53ec03080650032003cabc9667296a1824a1d808715ea150c90f864122ca262413491972d2e23cc25684b48c83124c2538081051a52d430485f92a0250ec04384530d5603844b08a1c856f0da41b18d6e8103) (ReplayFast.packedGroup 6 0x467207fc1f3095e1242037cd392b3e599c31a8633287628540e1877f0e1e005c0bd80b50326156c8cf89a12339009e000828d29f60184007808f2cce07cca1d80f3004e125c2489680804f0004003828d29f6084c1598081011e54042378019291e18ccb3381f30c6a009c4c2821129fa2952013c28d29f6019410982b313121b1c35f801b0032003c319948f2a0207cc31a844528761aac0708a1503861dfc38780170d9e05ec05a855b09e64672003c08f0002084c15981f3010218d4319943b013a0a1c003804508ce567c076828d0d8e03cc23e8c7b01fe523cad88395046a17b400d80b5149e1dfc493838b2a8e5c3c34d86fb21860c348ea919f251a0602003c001013a0a1c04081ef011e084c1598635088a50ec35580e101e203b414686c701e611f463d80ff08de523cad883d9072a17b4026801b128a02d418b8a4f124e0e2c0bc85d7054613cc03780070af25c3ca8e830d133e1bec4ff8684800f009c003406fa02e4064808900f203a12e415f806f0b0d13ce8099197132226aa151d1ab20364ecc8bd91c50bfa0a8c465408facce000410982b303e6099c135808f092e07bc14694fb001e0194030894f01e61244b4b9261093a497a0f7c49701ff03b414680f318f656c4032898e811f09ac133800104260acc0f980810c6a18cc047828d291e53ec00c801b00ca03fc233959f1a721afc363898903de534c50a81c30efe20ea0f7c0b503263a7c93140ff8002023c14694fb00c2019400d8019009a003ca478317010218cca80826b04ce599c10982b303e618d4222943b0d56038407f80f3131207bc248898504220cac19889d10e261c64242850d09e617649269245047a0b04bdf45d984ce5994bef886103f608f441a92410b0e494a279c26714c65b1481c90470977599416082a3a95e161a0f7c0e10d9e40f492d925d14a2497a07fc28d29f6019400c804d001e18cca47950104d617fc1338213056607cc31a8445287603849358a6524c259f411e86bf0d8e2624928832b03862614367408f84d600040f980810c6a18cc22280e1013a0a1c047804508d6119cacf80ed051a1b1c079847d18f6523cad88903046a17b40268a4f0efe0e2caa386fb0d364c9495e86fd20ed023e047828d07b1023e0478001013a0a1c13585ff04260acc0f980810c6a18cc22286ab01e211bc076828d0d8e03cc23e8c7b291e56c449383950bda013400d8065128a0c5c527877f0fe60e2c0bc850d01fe03842bc970f2a3a1bec1639427047a289a07fc0e10c824164828907510e60b0421b408f8002020431a8633088a03c41468c7b291e293c007828d291e03cc0768213056656c4493809d04d607cca1d82a3046a0e2c9d992bb06364bfa000c0810c6a000402284bb000209d4b3388a1011e020422286330c6a0004022846b04ea07bc1c184672b3e50ec35580e101fe176432b825d09e5195e8ac91b9069e46fa2ecc26906b617468cd834f233113ce04086330c6a0004022846b04ea0e0c35f84672b3e144c2f684f3015a252c34d44f3808a18d420e40ff81fe4522047c0810c6618d4000804508d609d40f7838308ce567ca1d91c722d63ae435f86c704d24674279825d047e144c32b84af013e0844b4b808e8a27567c31a8633047e19743cb870f0e821742279ceb91226245428941ef80020204022863503de12ee24b841c83df09ac13380810002119cacf82752cce11ac02286350c66111435580e109760e0c27985d904ba07ba2ecc8a123c649742d7925e83df020431a8001275a0204000846b08ce09d4acf8267097618cc31a8045070613cc22286ab01c217640f782b31dfe16bc77e45d9a4f649dc2d791ec83df1b1c35f80810002119cacf8275008a18d431981ef04221dfc38785d187ba02ac05a877b1d3d07be040800108d6119c13a959f0c6618d402283830d7e07ba279d27f23d608e448444bb84d6099c040800104ea11ac022828d0c6a18cc22286ab01c20a8c1c19041204e16bc9d6904287071b1c35f828d03ea570404e96092b6217b43bf808713125db44aa42a38d8e1afca1d8a6520e639140fa809d2c1256c42f6838b0efe023e4c4808784da12ea000d43b07060a8c00084a9094e46c2000d43b0546020404784612b3e19d48d78001085a1a6a000c00128760a8c57a808701c21aac0408383011e19d423091af22ca09a48cb959f04ba08942388647083e0a3422283fb032646c4279888711660c648fc85d10cda588ca3245d18e8a1d341ef82ff23690c6661f8b6b18ba31bc60487b503ae5ce4b25425d802a25c2112c48b01021184acf86c70d7e18d431981ef04221dfc387802307ba02c405a8193131209b474f41ef8f2e19743e6869a83db09bc1ba408fa87602041c1800105461114b33867522ca45448d3834f2352027c04782a30cea50ec1c1800122ca45440408445234e0d3c8d4809f04d2465c30f808700da11bcbfb966701c21aac36386bf15ea18d43198985042202842e8833307ae1d140f6946505e60c2417f9179217a47e48c2831904ba56620f6c2bd04d2465c8a8861f07fa191c0f6866d11621f0c40985d9285a1b2429c871b0b220c5c8fc823b044a588c17493d7048a46d40f791788ceb020404380e10d560e0c22288a48a8705744c443338ba20f72050c09f014103fe8b485af22cd021e15183832876)) (q (ReplayFast.packedGroup 6 0x1b1c35f80ed051a1184acf86350c6607d4b0495b10bda1dfc1ff817102f20e44015804d086a175c38d8317048a091e34d9354848b1814b32800b2cfa21848f9923503f610da0ffc0e1287602042228001000e09d423280c101fe122c23080f503de07fc6bd8245044b08949aa4245801620cc90241ff802a25ba0f7c14504ca210c0059304804703cc319969710321b1c35f86350c665a5c1ff89890efe008c1364145a4e2002c8f740ffa68e512c6da923081eb1b1c35f828d0102001c230959f08ca000431a8633287607d4ad8877f07fe05b4ba8844318a6240c1ba98028183020400384650002428407086ab088a09d4037c1a52115002e30282392d59001e00080810c6a18cc222943b0d560384b3380f101da0a3435f86c701e6001c8e58ecb204646ec02a806f03e6523ca7d800f0032002c8e180ff092226148d9821123b21c644e884850bae145c8e8400b8016126c8ec400b89720c5c76584ef110a1f0c41a886d084e16f476985d322e211e4ad8892700160de4154917e80df0004a1d80071d96472cb3380810c6a18cc060849701ea470c04f885f289e123c10885ed0be201bc0228649236503d624b8635093257348d940c1800250ec003915b23763b2c8e59667010218d431984450d5603842d791c3013e03040228467095e567c42f944f091e097410885ed00dd0306a1d800700020a3407086ab010211148e591bb22b616bc8e183d922e2027c07890231d961b1c35f91b3018202cc07a8015300609dc4c4976d0056043c081841a81eb00c40f5805507fa3b2c03e85cd2cfa1f543eb82470c021f0c3e291dd285a03d427c89130a72524c8e840c1800203c4a1d8007204646cc040846f051a03843558445239646ec8ad85af23860f648b8809f1d961b1c35f96670c6a18cc42f944f091e08442f685f1014201bc007801300820304c0181450b1a106a0a2c9890a9a0cb40a240c18b9a0914614406f8182021c0b78988800f03cc14680ed2cce0004040943b000e125c03781f3042607bca4794fb0566003c4a284912d2e53f40ff84671a7208d415188ff054e126c25c9370854f49f4132931285475ed49444235a506099498c41ff8b3609943bb9283094a49c2037c007092e020431a95cd00dd07a64bc913280df001c24b81e90d8e1afc14680f12cce000404086350c661114a1d80e1046a0f6442f82a3005e5ecc153823900fa1f540ff80fb266649c4037821083ff00041518081088a0384a1d80f1051a001c11a83d90c6a18cc24b966710be07fc2528fe50102111400082a32f6600bc07082a7047201f400384972cce50ec0788235289e17b414683d90c6a18cc42f81ff094a1f5440987c3042216449b842a781c250ec0408445000203c41468007046a0f6431a8633092e599c42f82a303fe4884252923c83ff5ecc01781e9268e4d9ca2592311f664a0c302807d042207fc3ea42a3800203c400390a1211612948574235838600bcbd9823504f208e403e87d50f86204c15195e1115e4cf418b844d27920af41b792dc85474ccc24c936084f35fac9104235a68e088e9bd849f272d070e330908a800f03cc14680ed01e2599c0008081088a1aac0708007008a119cacf81c3291e03fc69c8223005e1a6c9c9936f270a12e424384ef047a2214978886d149e3b4c9444223a142424c84c84ad2155070e003966711420204319863501e2001c02283830002111435580e10386088c2498279047208d213cd2272456092625c84ef102e3b4a11ac0e10d560204222800101e218cc31a8007008a0e0c0e182232f6600bc15342238002020422280f10c6618d400380450706070cbd9802f08ce567c36386bf287603849b3944b24624a0c7d9939300fa099412e87d52632144c3e1891503424e320e1c4532141001e07986c70d7e0a3407680f12cce000404086350c661114070800703e6084ca4794fb05660c5c007804d0032070c248898504220cac198871913a212142eb8223005e08d496792a3269e08f416097250b0d088e845906920aa12ec85341c381e6001c10982b3051a53ec4a2801b00320134007948f03e61b1c35f80ed01e2000404086350c661114a1d86ab01c2070c1118a1504221dfc367870f002e05ec05a855b263210fc9824223805e0c5c10982b30d8e1afc22286ab2b620e545278927071605e42eb8223046a4ccc99e92cf047a121a11ac6052cca59f443081fb047a20d494b858725d5088e9a392e527660c6a0e1d0a12126422c3e0909880df03ec40987c303fe16444899464800f00040e197b3005e0a3407086ab01021114078943b000e01bc1ec808f24424ccc30f823900fa1f54409955d062e23641ba92ce838703843558081088a0004078943b000e01bc14683d904f240d4849908b04ca187c02b966520f6218440981c283ff204c3e183fd00ae187c734859104921eaa0e1d0350a92600c8348223062e2362047c6052cfa600c11c8833108501be037802f2f66023c03e87dd10d65994999933d0b5e4882047c1ff04724884913922b097226a2037d035212616bc84c4007a68e4d9ca2592312142181402b967c800300040038027851a55e2003c00104260acc0f980812876599c0478007051a523ca7d800f0032006c0328061004e119c35f86c701e6262407f806f092e5a5c0c0849d095247020c0d16b04d2) (q (ReplayFast.packedGroup 6 0x2b241a68bee864308f411b903285f732e46408bfd193e33b410a832083df0acc317402386ee008c3d2800110820dd41f681ef07f60bec38c82110e1e0e36a7e857e85f715ec3dc837507da157c1a0800110821c3ca5c96bf07fd09c621e827083df0fecacf96bf00461ee43a2834100022104146837706ea0af43d282fd05f60ba41f681ef072a0ccc1ff87970e1e1cd41c68737080a599c208843312d212d2219c3750c161a64a5a89ee88235bfc246912f238e4e4c9c893f326ed1016abc86252e0e11021ffc6130e0e0e7c65c43fb80460ebe1ea8376849b064c4c44023a9fa008c1264271aaf2562c21d424d8002033e1d78cb8804702d4a7e802301e2033c2bf8375062e0ddc17482fb05fa0af4b11828d0002567c1ca8565049a0a34245966707b2291ca1f97510bca1102067c37705d20bec17e82bd2c460dd4078802304e2033c38c97cf051a077c1f68627048d09c6146959f072a1594acf8317000209c4126d6ff238e4e5484e912f2556180cb31802f049909c60ef83ed0002210414680d30916599cabc82710326131c18640cfaeee15f2011c02308ce033a1d7ccef15da33b4ba58b82819f567c0008023019e1ca41a08cb90822210435f86c70c6602d41ee96bf0efe1c1c1cfd6a919d90e56480853e819f0dd41f680230002210435f86c70c6a18cc13a80cf07ba1dfc19680f3008a28321c8caeb1966168c66840cf86ea0fb4067800110820a340ef82472ed211cc0768391065a2622199c0010abe567cb5040cfab56008a050c1db1035008e1bb86c301e218d4319802308c21b1c35f800110820a341ba83ed01e603b450080a1003204fcbb6832b11e628d2050c0ed07da599c36386bf0002210414694fb07221e5c50a80a10665008e14680f108de55e431986350d8e1afc17f82e905fa0004420837507da14fc1ca800f019e10c40798023140202d4523892308090e56000837507da0a34abc88410886034c24580f30722274424485d708090e46079800110821dfc18683dc8717562c1ba42b7856e2c541b28b2c8707084c15980f313121a644fd435ba8a200644c2434382e61652198c3c317220ef45cb431b875e2e4218cc3a507762e82186c0ab01620a9a15fc87508850aa61d283bb171d0a9e1f6826f0056073c086833e84f3314c2d58b6a84ef30fc6378c2d16d61ed4bd74271801e5a5c044425d87121cb2124cc7715c2311463283670aed091ea28800f2d2e2512122c9130df507fe4ff81ff06ae0d7c59041ff83fe1cca115d5550afd07fe1b4836515f107be1f686c50d7a19e433f40018d8600020e1d07d20da14d47fe41a9805e565a0d2c84322b505b61ad826704d6478a0a5d24b2306099c960414588aa26aa07fc215035103ee1ee83df05560e7a07ac33d12fe0cfa060c3430af9023e047900d04d2404a047c26704d640f2040c49d049101be346970e804f064c1c383dc802b255c1ee40078bb6179c37d40018102001c230959f04ba00540008081000e50ec013846123ae567c34d809f1d9618d4319842d130a084438c88d906ea464a00ac0010102001ca1d802708c2567c03780150102001c000943b004e1184acf91d70d36023c040800708ca0004a1d8027051a55e4230959f239609d48d986bf0d8e470c037980309323b2c31a8633086a03d406091a306ea2854219877f0e76156a07ac0ad016600ac46683748183000401383a104e220ac42c943b000e0a34abc915b0102119481184612b3e472c13a91b3238601bc11d84990916475c765802301620104863814b2d7e0fc458b408f800e09d4000943b004e46cc8e591c30932122c1469579010203cc36386bf01da11848eb8ecb0c6a18cc04e95b101ea1dfc05983ff02f205c401584350bae14448e8406f9212475a013c081000e119413a800101c2023c013806e811f0fb415980fb1caa3ecc22682bd27923b62037c081000e1184acf82750002023c216824700de0204000800708c2567c047842d0182129434d93a681831a6c9c9408f80de125c047809f0102001c2308275000218d4319885f091e08441ff858d105208aa037c081000e1184acf846504ea0004222943b0d56038407f80c100dd03fe22284b7085a051407f84ef110e218cb328246828b4284265908a80df020400384612b3e09740708081088a0004003827508ca0a3404783d908e21184acf841f28761aac1fd806f01fe05140f78265032606949108239063101be03790a0811f001c13a8001011e05b407d8f9909323eca0b6c0010102001c2328275011e070c112823908c2567c4b8816d00020204003846504ea023c0e18225047200bc22280e100a601f43eb880903fe4d1c99e849b26b107fe0008081000e09d424586c70d7e125c23086350c6607fc4348023057a003c058804107ae110c115854f0efd089613c923083ff08d424c82a682db122c0038275011e1b1c35f8497051a020423080010c6a18cc0fa95b10efe0ffc414816d2ea2110c2a7822a811f0204003846504ea000422280e1011e030615980fb00163952047c081000e1184acf825d01c202042228001000e09d4060848b03fe09140f780b3015a118411280e101021114000800704ea50ec23280ff001609dc026808e84ef020400384610c66110c01588cd06ea2364bf14245816602b40708081088a0004003827501e6) (ReplayFast.packedGroup 6 0x11c17a435b928a5142199c635047d0a363a790a284f702ac058802a82d705ac573402386c60d2c5724001a9fa008c0008bfc848f244caac41d1970e0efc67a4157874e320a07fc3bf16e5008ea7e8001197200041ca802281971ce4520402382ae1b0c01183a10196000407f8aed03b633b454386e90ee9055e0118001048e00041ca81df0196008c00080ff02ae2bb2065c6c300460e840008841072a032c3878a410dd21ca457688e719d9032e0e886330c6a1b1c35f8023000221040658cef06ea0ea438c877f19550746000839503a1055e6628cef00ee0ee43d883a902ae3244655811513f108563768724819700041ca828d19da320457681d10f6a076cab383f919aa214c34b80cb105a09ec10982152d5e327a17dc8cf0ad90ace0e98936848f5bec677412582460494015423b8f6a1ec467a41d186660a340008ced19022bb466f81d10f6a076c38583f910ae214c44c88cf105a1504356841f1a56599c66a41d199da2bb466f87b503b604dca8c416b95e60efc55a408187720edc5c440238002008c040816a83931c2c3da83f319f20722040c023068200045f98c01073e214c41682fb108e215c46787b515920dd4c2e81d107da2fec39381430e3214fc3c080f505362fc42a18380804703c40408023051a0004355839520b21b0c960823b041a182c13a9183047247dca4794b508ce091a11dd2bb20b226e495b80310bfa129ca3a8865281a4f14a0c823a848f34e419992bc8477492c1ec92b8828b051411e823b229d051680982372051020604080f10682008c1468001048e084cabc94b52cce182c4ca8144848f020407f80f1004650ec1c6921081ff00042af959f2b09020612380ff0002210414696670c6a18cc10982b3291e0cac108835b002e1c3c52786770d861114011837701020a34a7d800f106e006c10982b3291e1b1c35f824507965fc42ae812904bb55542bc40818046000435580e12b3e097498a930b2646498c040930e81ff50ec01180f101fe091c3198635000221041ba83910e3214fc3f48211002e5e0a1c8c43b07210fee7fe90d1047242ea1cfc7b507e50e4601180f1048e4844000959f04b90e0e3cb8a1e84bb0dd469c96a0848f50ec230828d2af203c401192112b3e00043944145999232c463e8cc10f6a34aca2983f281ff0acc71e82391d55008e000814501fe2fb45f980231592076c1ac83f110ae214c41682fb18021ed40e88349048e097217dc001051a0bec5f542478f6a0d640ed83f110ae233cc2e41d18002157cacf8bfc81ff03c435f814500460004420828d072a03fc0e88247070602d40ae83df07ae547446e96bf0e0e1c641998c91073e32dc57387ed16f1091e00088410d3204c41fd86af066e5a8c4c441d181fe05141468001016a10fc1ef40ff80020e540118145026203c41fd86c70d7e0a3407f83910c4e091c0e881e303be0f7c1eb88dd0e721c6419983fe872300041ca86c32fa2600cb5783332faa574c1c8840481ff00041ca80f1028a04c43618023051a523c07f841708ce567c21e443389aa0f7a1fdc2b3086e08ec11b8e30828b008c000814502d72b240008c0117e61ed41468beb06ce0fcc42b8853119e20b4c2e8bfb02d62fd4b6d8bef2d5e0bee10995791a56599c5fc416b800205ac5fe425d97f65abc5f7414580460004420828d028a0fec10695ab0c1618f4a5a8623082e0e5421b825d05f61a6419e425d8d8e23c4305820d0d7e567ca8e94c9048a097418842fbab0a0bea1fdc001072a0fea208c23d2b52115422791a687f703c4208814500461134219959f2a3a0fec2bd4433800256142bf843325de52d2226d4fd00460514078828d291e15fc219c0012b3e5614a1d97d488231b0c011828d000203c407f83ed0822189c229441180020a3401186c301e203fc1ca943b2d5e1014be8980306660e46253839119a21c2c66640ff872a523c07f84330c1a10420a2c6c70d7e1b0c15e80230002210414686ab0c6a18cc0a2820d2b56119cacf844d092e1ca41ca918f25e24194bea802f0bfe523c104888d1016190c3e4444d828a119cacf95ab041a18cc0118001051a0e5421b844d063a0ccc22997d4889b0e5423395ab041a523c21e4145804603c40a2844d092e18cc00088410d7e0a343638635111a190c1f68445072a11e4abc846f090a547452a873a890b0fec21d44798d860004355943b300610142fe867108e722dc10788cb2cca4042226c6330002210435f8023051a1b1c31a8145111a0fb407886c3072a113439d87070e320ccc1c880f32872091c208444d828a0fb43198023051a1134b5796f9135e091a226c001028a0fb407886330d86008c1468333089a114e0798246889b0e54a1d97d1300610142538cb319a22bac2bb8ccc887f547439482fa828b000414680f10046051421f855f0ae60bea21fc28d291e50ecacf8001072a10f639497d4828b00041ca828d291e18cc36186ab01c20ccc0a2843ba9fa15e20a2c46f25c24b2cbea92f120ca051441b84b7001e110a21bc2b31c7608e47544433872a03fca1c8411afa2600c2538405a3f2416a0b5d59f03c6172c0b543fbadf21cb20b5c00118022fcc2af8ac906ce05aa1cac395197a0d8c578439586ca0da4573416b97e63004564857717f500560b5801481ff31fc6598cd1193a03fc575434d97e6)))) (q (q (ReplayFast.packedGroup 6 0x8343068574823f047c2de811f0c1218e4312862329665c7421c86290c7e1a6cb7692370aaa1cdc27f81bf038e05042cc8299051e117c14580a90bf24fc208fc35f121205345ab8b590396104c5ad8665023e1c74858823d23b9072e1af804303961a6c1cd887d023e159c18a831107a2575c14796af04fa274c4e3826721bd159e08398812e1d08b613e822c829b0d7c0a684132d4e159c332811f02a242c4294908a8acf15bc70c44f9813e12d2209c35f087218a431f89090c16117431c94b30c46600cbe8856708261a6cb5396ed0ef6199427c80ad0d5905361af877506be134402183d507a20e6c31d814d11ca099cb1a94868c770a4414c80f301da01ba1cfd6350515072e21c863f0c161174b8e86392966188c34d9237038e0a3c145804503950d7ea1886250c7e525c237414d829a51a218ec23d2365072e04e877a823f4be429492ce818f09cc1474043823e000402183ff018e41940e581fb95da01c453d41cb80862ff2063c729008717c406381cb023e2bec00080430d8e1afc36192f104d64af4093835e818f17c41cf81cb023e0c7409889090c6a2bec0fd918b0d7e1b0c8c980c7166e129c24e9185275a4622063c63b08ba12bc26680c7168518ee57d91850de214448ca95b523190e7e0e58b5886930b8495d41cb8be2072c0028131023e000483280430d8e1afc36192f10e3609ac30992bd0e0e049c1af83490e6601c42d18a8086930d242d18c0c86bf43f400282e512b64bcc36f9558869343f408e8732839717c42b78909023e04c4000873303f63524808411f823e0ffc0e581f90e52010a0e5c11f07fe2ff41af8729023f047c57d8131039627fc1a4835fa5de52ccbea4349823e15bc399411f8396047c1a489ff06be2d721a4c11f039607ecb538042823f17c409881cb03f6010c1a48299073e04ac85c811f15810e7e05a853d2326199c59b4043a5de010c8c743498ade0d221a8c0ed0c750d260e581fb0692072c0fd93d10256364c1da819b23050d260988932839717c46078909051e4bbc021918f000a31bc56d8c6d187e0d443d983b5073e076c95e8857119e0d2460f81cb18c21c64b578409050a49544e1826725e1072e0e582e52b010d466368c0f0dde31c49798665141e4bc2140c2812eb50d2e92892e504ce462a1a2c34506a22be41a58af686a30d8c1a88d0a8f5745b4134919e8e472b8c0388a7086430c843914783a0d61d1e90391948e5b2514a7d431d863a57ccaac471ba31e4bc4133826b24aa20fc95e431d8e3617c43968b2b0e8d08b618e822d2af208bc0a0987c8e8f4bbc02194b52fa91cb6be492f32f924bbc021918f0e2a049c87e82e5181d1c8e391901e8e3717c438d97d700851c6e2f887150e361cb44c187470c7d1cb62f88b2b0e591dde4cb91828e972b8c5f6807719111d1e8c792bd04d61b0c978472da31e4af417092f28e4f042415c471faaee59d238dc6f32022416483582e119210a461f7828f85220a3a24fc49f090d1c56000863e8c93192437ec0f1011913de27b88bc8ba3458c2e8914e8c9319241bb46f785c25e22368c96d23391b3e01c960312911b26273978a8c9303c41ba82f708d61b0c31986350d8e1afcb0080592c0622041478649308e1306155877f0f2e274412b974d09811b16bf097dc8d7b1a0414c46b5a68a5fcc8e446ad956213846f846978e162cca347c4d1014919fe2b78ad68cfb471428e91cc870f43848689107069e4422148c00105210c961928387039d19d644f88de8cc334248b7465785561bdc07a4653801a066c7c34649896a169e01c85a68c830b7c368462f8332064c0e7458f87da042491144538bb64d2a084c10908a5124613397f28877005c309435d887624ec299849086af163c21b434586ba0d5c1a28b028c5b194c4e646018d1e39d22f8c1ff149a0d861b083672ac50d861b08c42878f0f1c1dd8d1a8bc71e0ca9345d987c25f122ebd6ed0d35172e1e887be8a7b60a4be2434d95d6608c5fb402380460d3227dd79f0a7a13ea2dec6291601120638b871913a2120422140238046326c1a88ae68b5f0c5451283108b232a5c6e084e11ba91636a0d94ca8aef1a3c26942b7856e2b422adc79701e915260db89ee8a87274424445138026527a277c67d0f4a270a1e1c2e12fe50e8e0ed84ee85530aa41d1408187860202286c62d27cd0aa61da82a889fb14b44ea44bd8f6a12f2125c367049513e62ed84fc84330bbc47d41f183e208620f7c21303dd13ce0ea89bc89df1584a8f44d58ade1ad2125c5690495132eb9085e2898f4a1c9b6923927220d3c9c144bb85be0b848814395872a601a256c4ad094e229a256d2dd09324b9224fc523093d121e24389d310ed121e9a993570a66446a23cc48708f1127e2948a2a8937144429590fa892725f4ad1448ba6364bfc29a910a87370e6c24544918a3627a49a84487890e129425492ce891f2654625448d86ca0d8c5a3439b87360d8c1b48d92891730fc637836715b511de3d6847689135c8438f4487a5ca4b1c25592e2890b2c2c4e04479a5ea4b3425392e288a704340e7444da26214d49cc443fae5e376221ed53702b510eea5589e7297a24ea21bc10b07950ffeb7e8af12ac632f21e2c7150c2503fe64b80ff190d020604083c5197d0e463dc8772871b483c8ce823920e50bd602095b8808f) (q (ReplayFast.packedGroup 6 0x484b1e800110ea02e400983cb0d520a3caba862508c253541ae4741800a555400086a90f7a1afc148828f0e8215ec25a85c9013e06e405c828b002626942c5c5450b151d06aaa87bd000215cc25a85c9013e06e405c828b0026154c4d2471ba9261a12375d6d725f21d4497a46d3877a2b1a2d1c447212915d632387aa88e7276487a89d7220510eeae08a092c690f1634e887480f71394536400580f615fc002435fa81e103a12bc981128501ee03d86a90dc615e2082c71b18a501eea1d82910d861aa423086350c661b1c35f84450f8a000444086ab020a0e8414789390af201ec3a2870f04220f14383864304ae15d4361807b0d7e1aa42bc86c70002220414883c5042215143b686ab0e8a190c12b824708f20af41848c53096a196c21d95bd2189095ec0184052fa2129c3e48031006e404203dc6c30d5215e414886c70d7e091403d8bfd197208ec000811707f2215c46787c50d5611cc10a8cec80f70a3c14886c30d521b1c35f80011102095c2d1828b06be071c490823f08f2314c25a807b0c59168e1488881015212b436942578d86600c2028257000209fcbc2883f13b6279410840a98cb602a44c283c48aeb30045f985a31591095e01482bf0e8e099c12b443ba44a4b3a1a7d18722c2462c8a6834f2311095e2979190820b1aa42bc86c30c6a18cc36384450f8a000444086ab087604143a2870f0ede11cc3748c0117e660f45344105ad5e10ec14886c30d8e1afc3558245020a1bac516410585220914147800111020c5418781050dbe0aec11f874104ae55ec2ba443b851e0a4436186a90d8e1afc00088810296027413f843b047e1964108854d0a8a1e4c3b986fb0d0911cec0184052fa2129c239457585221aac37d857517fa1baec0184052fa2129c23997010f0515d637d81010629052e2ba86eb02951f26c0184052fa217f4b0894748f8b157c35447c1837e070403547ab8bfe22d410442e5a0d60b947fd47a1922a14123cec91316011dee2468b188e7f4a3c8c282cf25a11c6e3ce8a6c8e2f571c10244ad895a4b3c96292c688e7600c20286730bfa11ca388c90d148a2c8c1d38b12857f45848f08239207508a69e5822902860afc137470397fe300c3318bf68d531aa420680048d53001432ed8890531172e34e800110ea2a121cfc227051d0c8621a806a808718944fe40058b96010ca188625280a18fc1cf800508de083419045cb8d86010a2a7c6c30531010e021863f073e001402180010de60e548324043a8760e7c002854f0c4e172c021854f045a0e7c00282bd0d56000432e8395051e4194978918f24aa09cc01785ff0412191c403880b1046503402282510ce2024424b80bc8cbb11141ca918f25961e54bf945f9aaea0a3a2e5c3950e050d5e1ab81ce8a9f0e7c002832186422ff22a1c4d301b653ea286c0b312e90e7e0028728867323c411f432186425f520a6c19b017d047e30594b2807f274419e4005807e18fc0a6803f023e0014259853c823f00fc31f84dd000b00fc08f80430736001205dc6a9067100162688005231e4bc438d80bb0e0609acb1a88f10b964af201fd43b007e08b408f86c3073602ea151c39f054609ac1339262873f1eac8eb403f8a1a047c021828f007e0e7a19cc0dd051500fe02286110d3e000444086c7243e57cc305823f0c4600fc38d88d9054a150c19e833901aa026c04e81b70f410e7e147869f0a1a000408f800500860af490f85f9056e23641cf84032d5e153cbc28625051602944fe45f98d861e542fc439f856e236420189050a9e0e7a2fcd065231e5f5496595bd08aa4b822a7d6af038e516c38b833c8a1b047c02182bd0a1a000435f854f04ea2204022828f11b20a9406a828b013a00ac137806a8a9f18cc31a86c30d7e1b1c02182bd023e1434000888108de0a3c46c96af0982516c145948b22de110c00784b52ced1436832918f24025f5401792ef088a1b0c97892e12f26201c40787c3041e51d49658275275a4b54af092da89370a2c147411fa876047a21dc001110217b4388877f04c1047e08f869a845b09f4147411f823e1b1c21d82910d7e244c36186090002220459582450c661c3c11f82110e32126c11693cb0cba4eb4237449b823e0a44000888116561afc363843b0c12091438782110e32244c319823f12121b0c0219803051e236428680290bf2197418493ad0935143638c809d04fe153c237849b0a1a1e4a2a7c881008a1dcc05c80870c5d126e23784050a9e126a2ebc4b5013e259221dcb2b023e1afc36382910bae010c31a86330d361cfc36f86bf0d8e0a44000888111b2230ca0187190876142a371d6af11b1175e148811f0002220402186c70d7e2cac34d86350c66175c1e2823f0dc61cfe188835f061d175e595811f0d861afc36382910bda1dec309862d0e7e175c22e87ad88f212d4bd6477b823e2cac31a869b0d861afc00080430f2e1dec237854f10f91dee2f6888104ea01149d6841d0cba02749fd85572ada528cbc183108de3004cb4345b1801e16c2377c9d10671137626e94308dd709a413591608d5b2ce43328b3c8c770a3c14c80ed051517e60b68239107116661488101ae1e57bc081810113122a122bac6eb2325159e148835e88bf5adc6bc441382120aea1afc19b008228f409480ed01e61a320e5c04930a1047e31f811f029b) (ReplayFast.packedGroup 6 0x4ad41338251023e18fc9528445123a4abc15e821684a30a3c3138251037a4ad4a1d9181005e09f4924864704ce1aac9578915254a182c13a863d08ce4ac41ba8d3931125a82128c627051e09f492482732c06415c12881bd25690946a1d9181253208f4490802f0bfe099c3238205100e203c411820f118a0944954809112460bd487883112c55248ea1d9181005e12bc95792a508aa51d2490d43b23024a74187928d04ca2fb2093c19b06a2049a48ec3770be24a6248ac5fd094e11541af4911b05e4a9a486d5ab2549241e01c969b281203bc48847df850621ca362d0a90d8a08e486b46ad80a608e43564717811a001233cd24f12b24b5a2b1c07314d5156e2ff871689a7099464243398f7218243af86790d76264c19c442d920e10b20acc0010119038e55a8b8309a6296c5b0807116f20d8c0ed80e3170204dc2ad81590fde215c1fc87b5170d156e07185631701134e5bc80e3170200045c287b716c20d8c3c58857119e61745c340e3970e1f7c5c287bd01c62dec2b985c4885b15cc21685030ab6134a3efc7df16ea1c345bc83670f16215c46780e316f615cc32789c917111f7e5bc83670f16216c44180e316f615ccb77981b083e2dfcb1c840d14b50bee85185352001038e2b887df16f21ed41b380e305f62e22071c0e3170a13a4a8e8a5a81c7076c1fc885b0fca215c3f7800114b601cc07188c685f72de43da81db06ce0fe417d88568fbf24343ef8a5a921b15c40008b8516f21ade1b386b68fbf2de4074c1d900e615c43da836730c203a2210c0c927da10843ef4907885a1e443cf85732d8511a6234940306e5097e12f86129087520c4214905a59a5fcc8c849038c0e5492480c99d182523fe6bb81db166d128e9a3933709464d1247dc4ab154123ce04686a88e3f184c193892e8d5b00bc72f466b865608ba22fc45f0cd61ab2381c71f0e0509c6abc827091cf5ab48a748e595f6076c68b4101816a040212fc65904bd237e2598774886b237c8cb431b886a0c6a46fd2092f8641b2356c6671b310eb600089df00021ab21d5d71919750c6e136976c85530aa41d583ad0635236e67f8cbe91a718a4aac47818f021c82221c53f2b16110a466cca71c29221e4438c5291871a1486b82370d8919be337940a917b26c4a3248b788ce614a034c1f300d200aa45accef0b5a2e0a459d2572322099c97a48a7a50a099c8e648a58c2a622a262c5db0989227e14289ea8f9b1f342ae40ffaede2f92040c08101fd0cc667b840281ff0cc407f488d8b5e0f7a445c27301890eb665283ad16f10eae1d5831a83a307441de83bb17d122261488a0c910f37b462543a5999e25046754117822e0e940ec8a8c8c5b1b1c31643a5822e2c720d6c3a5077a30ca071c1ad01c52216133925a878f029c25a4331878e0cc243ec5a919dd037e04c80de9067146c96447938f2631c2388c2ff298115de0ee958f01c50a7614e846e874f1c4403883a6897720cc25d82d705a6476a217c42f0aed217e4a7891a893f157c24f436193fe0d823e2c7c510bd0e8e1b383a28513195414441f783ee262a43bc8810002285a43ac1df13e521ce0f98a30861b077c18643838f3e0e0a431c4552fbd217e20589e68f8b102c4f44483a80a0a2a140c2810f8910c606b848285970b2c2ef949887830b74097928c81af10c406b41b199d606c453d43ab87820aa41d58b9c90870a04309483ba77e4b4241cd18b2fe64b1a416c3b925850c6618c8b7c8f8b059430946618cc202ea389c713199d1416a9f837082175e0c282850b0a7e0a0c085431b8552343c18d8c8685130a24a83471394f6139c675433b8bce1c4c19d47778f8a4b9a25dd1a105b64ca216ec4bb105a1ddc16e90ba8eef0b5c16a90c889771ddc171c4bb232a0b8c85c43498692280c16b82db23390d265018349231520ce9e092be905b0b6416982db222919fe33f8c630ac62b7a33fc5610cfd0e9e5478a5d15120e9c533482b8a32149498e46a5885e1a9426640dba2de55e406d481ba27e4ea4290939c85973c740b782ca900714cc401481980265b2a1abc5470a8a0d5a06bc0d709a5120e01580d70905156e0dc93f887330aac2ad839884e314fc138481795162a641258a9490131d7c3b28a3285a31d7c3b2891c85930b24885931b05a24a6a364c031006a3fda06dc4cf099a036cbf442cba9323c742f3895e85930b2487782e3255d0b2616482cb226916463648590900714bc88246c98d922a7c26c8aac81af035c46d47ffa14608e491940258f2200923f6c70d1d411f768d5921b0472420a2f4c5e906e91f664789430867f09bc19f46b78d6e1e2a3e4c7d90f921f723f3c7e70b5a16ac62c47e796e216a45b347ddb0e646d23ecd1db239e46c229dc9d10a751b861ce978307320e5c37096d48b1316241ba47d797ce167c5f140a7821e029a3e4c52f0a2e474a3bdd575279602ea37bc94d2bad1b4636886f7239a0b8c85f448d86ca2b121c9c48d1b0a0da43bd435f86be19c20b2c659072605943ae431986325ea45d647c5a58e147496f47938b5a2daa03dc07b18a51dce5038dd88edf1894a6a475184ce43923a0c91915091b4e3a086d315711d061dd89be8b9730dc6238c5715a615cc1d18c50800b1b0c0024121a216129c88940058242000405f9555000904863a0869d000a1ef4a1d95550b96))) (q (ReplayFast.packedGroup 6 0x432413390e70582118489295e109ca437407093e48a7b134c89080310b7d0cae04b914709a6448489a84a70c221634804943b0a7a4322107c20f08c20b02107d135224a0cac2c69009012e451c2699121094e18442fe82c72f42099c10790e7123a251c86e453daf420b1e11c823d058d139604b914709a6448425386110b1a402402a943b2192002c33582c7a1ba0b1c88142e7889639a43e988ca858306bc31f4097a98e16342699121226a1844864900905ce440c11e809709ca5994ade8861057a0b74160886d00fe134c89081af228a14f4258912b0bb253941c290e7117e5e0c89e45d989a64484c2f93eb21ce22fc89e453d8d161a24afa8827017d13962699121094a451204bd13520121394070809689cb038486482e7220640242699121226a18440d786a908c2449402a88190cd50b9e1739008812f06bc04b85d885cf06bc2699121226a184430282c721ba14f40298239092e0b9cb3e44d3a92e451c27284d30b1a4024c29845d224a015422281af041a43244bb820f05ce50a23aec4670d511396c2984670b1a1aa2269c58d30a6119c354858d201208348648239058e4372107c2671266439a0d7d1350656163480481af224200c436191470c2251d44358811094e17f42698205115a24ba0d7c001035e439c0229677013a134c257912b017244d4aaa8275224a0a2425c8c5c835f44d426986c3228e191c2c6900900021aac10690c9005e25dc1338951040a29a424e880f09ca44ac5fe820f17ea06bc3de89372899134e2c6900909a6440c11e832a89a7163480482c721ba08e4195d43b21910b1e2c6900903e6189c147827d050a134c87386ab0d8e1b0c89a91470c8e50ec864802f115a200448a82c72242182c3bf832b06e9134e26983790b1a402474c827d050a439c3ae807f06f64454490914730de432401788012269248631381bc89a7134ca02914689a70a3c32f858d201209cc13e90e70c8e50ec864802f12ee099c1278823100e248410442c784fa439c14182850cee189c1398e990eba50ec864893b222a0c4c16384d292771634804943b219200bc74c862f037a0f5c8a38977057a191c133820928e2093a400c2670c8e19dc74c8379051e0a14141875d00fe0dec49d84a922891d761918e671002006c3ae86c7296524ee2ff8e99222a18bc1eb83dd057a1d14a7882088c5b18b42684937888a119c89a9475224124ce017822d051e437413982391cd2204c4038921040d24be804840b21ba001411c8927ab7a248615e8376915b099c11690e68c2311542dfc58d2011025e308912108aa12c48958497298e4324b32800b10c24374b0388ad21ce449404b85be9223129c89a458d8b1a00f4864458dab56448489a80f10b1a125c24c890d22551636078808d122212dcad591210c0a00dc89a91252aea111ca80840f0b1a4372488d5ab2242181401b91352cfe449422389112256126425c840f10c21f0c43695e11da643747a390e6922356ac89091351242027c48849218c92108c8a395ab224244d4b3f9125088e2474b0190dc923b440c01b8605081e218440981f9046e5e84ade88af04ce0af416e82c1062e439c15a807e9223125c2538e3f228d243601c886690770b0403f4819892e1264a1e912a8f4f2a0c26f8d2c8b7f21b43e18055097216fc21346eb8dd620ec97b46eb8dd64ba428e92cc8dd74efc28c92c88d770a64147869f0515183e37592c3257e1d3496042d18c1e0ce4168464b90325dfc2bf970f00b601640f0893c8bd71e9c3c8879f0d76192a267c27f051d13366678a7b09b63352144c4cd0512133a0b8c0ed131205c42f546a18b521a823a9c28f0ea60954155879f0f325ca20d6c1ad2cf119ae11e8a2283df1e5c3c781ef0cd50d963da83651d9d1d4e010801104aa252222cc6152bb90bae175813087b7182431b425186460dd210bc63f296a0012093c603005e0b6c11e820680ff01fc09380e107b64a9410b890d254d085ea1d918104a2415c017821723ea08e409380e100a64abc03f83db254a5324958845900fa1f543e1860b1241049e0938911254d0f6ea1d9181042e47d4957825120ae1154302805304722474b3e412780fe049c95294c92562182c1289057255e113ca1d9181005e085c8fa875325320f6c3ea87c3124357849d692a88ea7525c95a92b3042e47d4a1d918104a2415c11c807f14764a743ba826b0ea6300a41ec6c30a79049e1289057255e113c10b91f52876460411c807f1e462484ade96652f420af443087c3024e532caf0929d096e4aa4135883d2569244610b91f504a2415ca1d9181047201fc9578f2312224a9422a89212b7a5e8415e8127253a09ac2a792b4922301fc486c60b08ba622a128c90d042e47d4a1d9181122208dc128491180fe03c4490943b23022444b32886110261f0c01d92af042e47d4bd08923254e578473492a904e60f64149924904ce1b0c95a492381e21194c17491180764abc222844712212486957891d894a4aca03fd0f100fe415c07895ab254a14ac9fe92b080ff43c4957821723ea50ec8c0823900a6247424b8921254a115403f4921a56643c429388b725612476878891d254a105c23392b10a4e4aca48ed0f10a624aca03fc60500fe0474ade408d88ca0232128c6492531085e10b960320ad085e147827d249250ec8c08627037a) (q (ReplayFast.packedGroup 6 0xa44209462d852218b2325c2910c950b4614882d086730a4419c475785221f7a080c29102011d56148884286a30a441a8471f85221c7a192c291064901be148806e8ea30a4444f435b85220d6a140c29105010d5e14883568e830a443ec43ef85220fba39dc2910f411cc6148879c8e5b0a444c640a9852202a20b2c29102c9154e14885528e4f0a4439340438522010a084c29102110dce14883728dbf0a444f0462f852218ba21bc291086d091614882448da70a444d3424d85220932366c29110e51a361488a108d130a444ae42578522095a341c29113d919fe14889448ceb0a4442f466b85222622044c291011118de14889308c270a4448543cb85220f2a2c5c2911249150e148891e8a730a4448c45298522244a26bc29111e10846148821089730a4436f44b785221ea224cc2910f351246148873a88af0a44346443d8522184a0e7c291039d109e14889e287f70a443dc873711e10fa6148818f024a065404443e791de00121f0d5f316010f661f487d6876714c424843b185b6025a0abc3b102ad012e0ed804a82af038c0ab88da870f1e5c398431f962e01c461b431389ae000444d42e783a65b7a144c29114661d84388422386ce5dca0d0c291120d0486294852b012d035e06b8222823f50ec18940dbaaea0f64144408d8d3a55d42a1405780ae441430595dd00ae4414885812122120234305811f08d6119c22e8ffd220e12e406d81a1311252ca0d0ca9f18ba01c45a1412180ae441430593ac811b015c8828045023e0234065c4af10cd023602b91052b5602341fd910b008a0c7c889811f22121274065844508ce1174883838709724fec144965718b9032e02b9853220902362c5805781963ff4b0180cb1ffa00f4868808d220e187c02b82e72176048443087c307ce14e488595e1221206840658f751ff9068688781a1221a0c7c889910b094e14241d997f3084e0af4ada43b3863e444c133858121c1048601b831f0242444a046c0cb1ffa047c04642e781963ff422286fc824351d488540cb819610f207cc06d0d51032e065811f0531032e065910f08ae07e4018806d063e444c2fe86ab0d7e1b1c88586a9094e51d4432940d0526438412f83fb124d032e0fc803100da0c7c88985fd0242442c22a947510ca503407c86ab0d7e1b1c065823d07f643cc12f90e10527099c9e2425f852231ec13e801903de097a065c6c70d7e048418f91132b7a5e8415e826721c202741238097039a26cc06589ac848f0a4412340f981f244420e2c4610c7d03e618f911322161154018947510ca503409081f900da17f408f81c507f60a4c313827d288e438404b82670e9a03e20e2c31f2226442c22a803128ea218440981210bfa102c08f97a104ce43840e28461220e0a4c9f2827305ce43420e2c3b30c12071431b83e121a2186cb0480532cd51246297809682430c7c09044278816224208fc31f2226047c24b910b094e573c882411fa216038438a80f11ffa1114a1d90bb023e441400590d100020c7c8898627084e118488380550cd643cc2048251288e438433a8490884f189c00094471121047e38a80f11ffa50ec85d802f088a0384233845d221e441c02a811f21a20fec30f807d0faa1f0c21395e10931047e000811e893312dc45091088767200c04b431fa92e0c7c361863e863f0a4418f854f01e23ff400080e1088a4414a1d90bb001643444cc83b30d4e20243b8443da87642ea18fc54f220a0c7c884849922150c7e0008497287904660be8359023210f418f445188a21d5a328c7fb112511ee23d872c8c230174134c0f1296101de13497ba80eb2a4403a807714a517660008adc8a370c5c1ba4295a0ee42b43a790aa835f06bc14a85330a364e822dfc1d71a7d13f624384fd093e14c49d4458da80a18ea2c0d48b07b215ac4ee43c9904620d436683c887fb0ff42c0458b841a4412134c26904d62212134d16504d2465a11ac2352395083e8998751217d00b610790bf005a406a29ec0ab031e09bc4c443ed87da1c6439d44518ef21e021d2c3a500021332213c05508a2109a1d6c497075a0004abf44f18bfa24a21f5c3eb1415035e25388fa803b007406b41658f1a0592277c29109e101860308754807f000401f40b9808202e426ec195052224f2114c1f30451130634f84c0849319fc124425783e621d20fac3eb04ad02a60fa80a882170fb408543ef8b16154a1afc5fd06bd0dce0ef87ca81af003c06b42c385221d020b2c79902c905ae369816a8563129c2528499270d095619f837282e30a6401fc0f10c0e0ac4a92803f04aa05c431f88df09b900fe0b88255007e54b40fa86a90c0e54942778374807f00fc0b8836d0d5100fe12a81f512061a0c34c828f0ca207d413e8377007d095632897c4828b0514c054171b0be0b0c14783ef0e7205c43dd87d882e30a3c12a80f107de194429e86072f8a18e405981708a7b19440fa857904da02ccbe244f782860dd2158c651056254b43af876509cb23c40de44d385ee1aa2195d6d919d50b1e453939a85832b5c56c8ae1156613dc567420f805e00cc80041af852a206a04bd43b2192083c8a18097228e134c89081af0b1a402422b82c705825e8445690dd0532038400542c189a6448404b8911228d083e1959135012e451c26991210c2214f4a3a88610f86083c89581af2876) (ReplayFast.packedGroup 6 0x9ac87981bd1ff600e407880ef2d3618da2d1c42308160ae486f8577ac0e00140b842b9881650ec85c82b904ce099488090f3084606f47fd42b9a87642e401b840b0ac24404253864706be0ae42394561a172108c7fd84550ac25e8411c8921219d158625290fe85731114223876f21ed06f623990ff00da1aa487a8617217218140188609042e43e42228461094a103c87b886110d621944098811281a0ae486f85610c4e52cc0de86ab052644022b0d0f50c0a01b48678005059a1344133961922010ae6036822d219e001411c84d1056b59c4734425b8bfa103c87f84a921f1004e16e807f057a0e14b1a809d056a17b412d82b92d461c9c009813b0cd623f2293c2bd0dfe0734095809683fb18940fe42e58a4e0b641724527a0224cbc7fb432b86563312227c44f08aa168a07dc22d01f50f6e23083da80d3010422b806889cb4e5c3a7939888a32814570836718890e061a088d907025abc2288f75000a119c2bd44518d8e51341cd439f800218d4305871687270e4c2db43818d8e0d04000838111e651742bf438191b20a3c11396010c6a189c363834111b21afc00088810d5211841c087190a4e19ba1c0c6c728ba0d042bc86a886d31aa42338004834f553c1cd40f5801e00641cf848881d31ee486c84e5288501ce5e580e901ea00045308abb03b201cc5e2856916ce01c4a6187ef10ae34fc5d640f580e62f145e58561179203a45e58073178a1c2c51788d510ba2eb4074878b157503a61b48bca80e72f1c5e58bad0f6a15dc5cc8719028611445dc8abb0ae2076c1b383f910ae214c3f7881d108e173c00087bd14c201cc07488c709be069c5e1869d087a1cac5b38241042614fc07a829b17420c641c045cf88a218fa2bbc45115762f2c3868bb90ae20d542bb8bc9145e235442e878b175915de5e585770f6a2eb22bbcbcb000228645304451978e1144530842d178603245d68bcb15760d9c3da857708a22aec530807116cd11465e38abb00022f242b98ce9179a11445d6442189be1082228c1db17960d9cbd18857119e1bb42b7893516cd05de3d78177119e114439088e30f0e1ac20bbc7af118223840bb436995760da45b345b9807a1aa22dbcc3918be2b541d18c5a8b6b18bc37881e5039e14e41c78a2102f5163e174887e8aa300bcbd8444fa6924cd4227908c8763428c3a690a085b30b641d844a381ae128a293c017087914463d38d1c85a30b4437f44fd813a55a207fc0ff178d0696177837682db05b40d244eba11229dc84242f38db60bcc380425b84fe096a250c0ed06e5127e3af87650e81100600088810801121e07886a880c71d7c3b283390e81007e031801e88eb018c9f141b380c606ca22cc7670ec210f2215c7392c3510960cd8774859f4bdc8c882cf25290cee3a88374858b127c24384fd076644fa11fc69f067618ac00240998c1214a411f406380c61ae404c84610ede163a066c0391245018e03185270ff9018e418806301321b342c74099858a1b2a031c42510620104031842b032a4f4a031c58f0db252640668881020e010416280990056018c365442b8b1e1b64a4c80cd085606fc04d80b88857163c36c9499058a073c2a885231f010336083804127a6194c0c7819504f603340a081ce884b14443ac42c5858a116441786b90a461ff2166c02f04720812162c58f0c121094402842b10e221ec23a84eb058a1d6422c882f0b1e03c4aed82cd0fd612842db442589d6163c162875908b220bc018844b084a1f0c43095db059a16d223ac459105e16e440280310896109443887c310f6218423a45b988b220bc32588310a621ff2275c46d09d516de48687d089d711142c782c50eb211644178805006210943e195db10c213ac2dac7eb0bfa103c25587fc89d7163c272c7650ebe139223ac5b90b6a125c20785cf0bfa11d43f584b10fa1116627584590b1d13ae222846b008a163c30a88050b6e525c9ec93ad10e21fac24b84eb0fa10b163b886b90e2201142c782c52a521d24402844510f21f1c2db47118e2220ba3b8c50f0ff91d262c787fd0c2a16e4a4b93ad0fd651ec3e847118a2e1ff2325c46d01e2192a215c42b0b1e59743f844d789ae18f2366c82f08ba2292275c87b09d516de2dc85b72b41137602d805909b9163e3fe87490b1e14bc41794c90a4a1ae2215c5b90b6e10aa2c7c533106110962dc85b700aa112c21244a1894213aa1a2c0f10106077c1a080ed016202ac354834511b209bcb5784890b1e1e3c01585c900d611842be4345815602c40768083068a18bc13788d8868b0d0405580b1016a03b40ef8001106e189c366825710520d14a238314868b0e7c1a242898e221d9c14445498a921bfa38fc1dd307d1af62308467011a11b40024597844e1184bb444ff805613fc2cb454991a60b463dc8246859b1dac00682d0835f0e1438f41658f76152422c8164828f051c0d797ff012d059616686bd0c16547444087bb0ee21a043b689870b8a172431394c903720dd410686bb02ca0c422a4c4670b890b3630587712a3a22043dd86810eea52a44c385c90c4e152203fc9f50f02025c166807e8f030b3c47b4771aa3a0a6235ec7bb2a9e1dc41eb87390eda547435e4771aa3a1af43ba453d81c6075c0ea8a74828f06bc40d80970a3244da00fc1470292007a148c2910a79139614884e48827))))) (q (q (q (ReplayFast.packedGroup 6 0xefc2d694cc853758f43c28c5e8393058403a417795be28dc5b7407598260efca9b85e080bf017c03a8aea80bf017c59e86ed167501d659d805f167a01d459c8665162e35ec1de817680bf2cdc3dd94b900ea2ce402f8a5282c700fc2a74075966e2b4c0008a53162e077459d80753112157c2b9869706c901d658b8d7b00ea000452981dd167634fc2bb828e80eb000452981dd167634fc42d87e510ae233c40e8ad30f7a0724592807510a2090459882130d3a5554039856d0abe0d940b187070e162c1c21e942f166614fc39b8b110536240459e456d8c9e15b459e41c996762bacaaa8073077607245998573311115de42d87e510ae2074569800114a62c9403a885104822cc410986608aeb0154acd4549832e105a288c09d2ebd13c6010809d129108d62368368830308d40c0826b2a21137630185ff273513363d28458899303c405f41f7807213f4b1484dd03ed12ceb3b814d0545126690d88af2659111ea01829c866718cc19944078d7e0262065d4d5013e0004b0b80cb058906f63548407037a12cc2bb903b04ca41643b583e4880f41ac35481bd09665fec83341bdaba6416c83381bd080e14c47fd440792360534020905903ee099481d41bd800200fc345903b04ca41643b581bc85cb1b0c834800120b6001483084472076129c35f86ab0de250ec8088029006e15d415e8407275e0b92223cca318f503be00c800f01de03c4b4d8498884732ec0008a748843179c2ef9451147109fe08f837683ef0034a52809d031e06540fb802b109609fc22b405d80ba508a167c625059d101e15e8548878b14bc83c435f81765d721a1c6930d2a341219ac57f165603e216bd6f705ab04ac009429382565bdc1ff8012850b0b5c16a809681f303e483282852b564b2a142c0f920ca03c414c86bf0d8e1aac07c90650b72463c01b828525e217f4205879501e24b8401c892325aa111ca3a8865281a0a4c92a809d09fa036cb2b833504d64af4077868c866b51d4432940d0d5603e483280f111024bbc1af84f1198a190c96d86332c6a529c4d286dd0efd0a1607c842320c90766258943c827713341e287128267101c41940c38c16132203fc28500ca19dc0e381b70c4e07cc09d94fb04661a7c0a1833500fe183410686c704221a2406187310d0901fe3138343059e157c032813b04660cbc0a181b70cee0004142807f026631ec361808d0b26535418885110de62b8c5388c8f191232340ec84208a2300041a5952f0a21164e3138065027608cc19a82110d8e0d0c0a181b70cee53ec34f82850026071c0f986350e1e119c34487312fcd0d0e09d80010cee06dc0df86130d5104ee33b84d30c7e119c313828500ca19dc11994470c52050c09d871a850b019433b862729f608cc308828502860cd435494c90686164c31494990dd5164e03286270466050c30886770d5206dc36385c90af10d0e31381f30c1215e4a5987bd0616030c39842cf88c25a920cbd5ab0eb901fe313806504660cbca7d82bd0cee0a142a48197026201fa0cbc2bd00ca53ec1428549032e189c119832f0cee071c0db93d10b164654024873f0a5e0b3a0cbc62700ca08cc197813b028653ec15e8677038e06dc0fc82850a9201fc2c580490dd6154c36382bd27a2234c0cb86eb06861f220cbc629293106460c88197039d039e0ee80c901ce54322b1c0370d9100d601a80332d2501d654880750ac62b4a227c44f2f0115865c9812b00ad155e055826f0c5d15560879704898f1fa42bc445d98a611562d48c70878709340cc872c871700cc13582df2bd50e0e178968886870b6c41d4113933e57c2088c11330a6119c30595cd015a4eb4235845d008a040408880010d5210e431c94b303da0ba41c542bba4064bd48c897c120cd044ec2984670576197408942bba92e182cae693ad02162204c29846708ba011469c82bb2ebe02741c185552bde1bdc08f42bb815e252c2ab85ed2ada5e0ca51811e8227042c30595cd275a614c235846708ba011408980af0d52220414781ed02221d6c05c4113a876042c30595cd11be125ca4b93ad1102614c235846708ba1114022979d02260aec1ec859927f6328c08f89171cce5a842634113a7a6044a15dc2bb0b2a0d0c31387c08577273c2c985b10227142408f4111823e051c08897830dca1424a728d390575042e440985308d6119c022860b2d36042c9fd96f1053218cc36386a9130e0ba439e83dc8217042c440985308d6119c022828f01aa18bc14c86330d525a640f6809d0d75042e06580452d362204c29846b08ce182c01086f12c2e06641478299004218cc354875706ea257c17481ed0d5e042c08942f78d4a296431c40cb808a032a0d6c1ad2ce659e2166d31905731d3498b425b8de24fec4a441bd8ace0eca009d0f9002643d4ad58171916e1aa2009d43b2172096c88084231ff6004c355840b0ac206f4879826502e2437a12dc4a704b63fec22a80130d560ae4a1d90b8857317f47fd88cb10d6204420581bd21e609ac1e182cd012e433c30494b284b7004c35582f68027168c009910128761582009c2b921be168c253943b217200dc0098ffb08aa2454bd08643047211f486740138572437ca1d90b9006e129c2d18039124643dc223825b2fe6219415e8013281a19cc3a286fe8b470ae486f809d0816168c880943b2172) (ReplayFast.packedGroup 6 0x874a8e81eb026200fc32f883d016a02cc09583c100ae08540688482848f00040e48185001a07ac3b282470c5217da0c2c24b039200040ec94e50ed6525c1e981eb2c261d8c3b480f1007e03cc07683eb06ba5d4c28384372f061864be38433030a02cc4ab424b83921dac0f59613292e0f5c0d38472842b2394000892d2c860d0cbcc41eb83921e940e9c03f000216320e4c0010d4d05d62cc835c82831a6c07c41358282143207bcaef01ee338467883a3197503de5778ceb1976076c07b954f19e604d41d083b90752324c6568cf106ce15bc3768ea10e1a32841558a4b081210a209ac0f72a9e33cc3d881db07ee215c4678cf106ce15bc10a40f781c603dc6798cbb0756304c42d87f90b5a533407140f799e2038c08d856f01ee32841aa81c90fde215c2df8cba81ef33ac3dd8cf1026a03dc64980e302ea32ec0f585a103a6339a0f5cba709a905d639c96eb2dd2212421e8175050d074e67587bb026a03dc64987370f4a10f20e4c35505cd04d60718719194233c409a8355197616fc42b87ef056503de67582bd01ee32841a3837105ad03de07b81c9197503de15e85610e321eec07181d319760f5c1ac83f10e7203dc42d843d19ce220c348817929a211c4a8e8a7d017e58f466b80c9098612fc20f84df2dde331a0aad3bd045a10cc1eb8299071e1b1c3a8836e820f125c05f40e984ae0554aa7859d18ce05bc9e680e903be0a3c06881cf15b630fc03a8909074631842a3814303d503a6b6893cd2a9e069c07485130c920a6414787b90d3e0fbc48480f881d3553c56d81a72da24f3414c828f0f721a7c07483d5181e0ddc08e80130d52041c1f7415584ae1154111849708ba01d42d4800104ae31d45708c450b3a31ac0aa8c65049613b4627424b8ade138c35b41558ad21c2c0ed836704965aa408a83a102a9095e24b87e70b56095a13dcb6907462d9212bcb6b092e547405f422985920bac36841eb91b20dd407c416d800217646208b6d2e9631d209dc4d10a75048e1eb81eb07bd0366166931a81ab0ddc0cd800d031e010409180d5016a02ac13d81ed0ce9035614c80d50082036423480d501b20dd40cd800d032a34e40a1853907d103661bb8001031e065425b80412c1e035418180d90d86595c34d8425057a0004a1d96570336003402084b302da0fa404f809d02760b2c412416d800261540b640d982460c0c0c781950082583c0cd800d015e04941f4867f01b105b60b6811108dd05b666586f3052903663618111096a16040ea828e81ab035412e8299033600340c78195015603c41bb812507d20dd433f976881ab13dc0c78195039e010406c810701aa0a3a06cc18f032a073c0cd800d01b21d6c147407782da01dc11c95bc81b30364447855c81b30364230857e81b30104b07850501b202ac111d555053103660cd800d031e0654020826d024a073c33580d93085082e3c785c883d752a446e41d58d3e252207ac0f50995016e0cc805b0d51073639c839083930edc1da80e2833f1e341c3418582820c8206bc2b101ad05de0f583fc82d303c4a09415f850a0b8a073c5db01cd004600884f0827b18941ed4139806e154200ec1db0445006e00d801c80cf019c1144137801e0c6a08cc0ab04ad03ee222833081cf179c21740b986ae109a02dc0f10d19016607881a08033016402d8019017102861ef83dd07120c4203dc07b189501d663780a118ae01d408c82988143310c0738c7701f6310c03a80e715be076c6398c77014204da073cc4318de553c5b780e7188631bcaa78b6f03ae028403a8c730f6e0fdc42d813914de16aca224139aa3a31ba09bc6630b52178ca6740a180ea31cc63780a1189a13a42718a6f18ae0466a8e80b506c9028609c80a116de2b7c08d811900ea04e4050836515be2dbc08d83a1188631cca71885b0ff20f4409b8c3118ae16aca5f40a18742310c03a8c730f6e31bcaa78adf18ee076c1fb8855117602841e78c011862160c350859f18ae31a405a829b14dd02866378adf0742310c39980a109da318a09ccc4318de04e4399813d2a9e17c41bb8c770dfe0734416413d8e66310c5b783b7025605dc02b413980ea31cc637813916de0d9409b8c5709ce13645378c5f2f1e33a209bcc6f15be046c621807518e61edca8e95910c9e29bc0da855f0ae613846318c5f026e58f409e8c6911b205842d096eb184613ca09cc07518e631bc4b981e10272315ca2e8791016e05a42188c5f09c202d45374139988631bcaa78c7700ea31cc24b86630b521a2c60083bd264d01d663780752aaa2dba08cc5f106ee0b5203ac17d000202fc03a8c6e81f70ef460040e78776300203acb6f000229bc4b987bd00ea16b42d0952f18ee31a40da8c430d02067c0b294d111ea082c20c963d074211c436c8c5f01ce137c1998c4c80eb2dbc56f811b0f7a01d40ae815f02c230c463487432a5e17140db855f1886046463b85272e5e1ccc1a088d92df20aac19b80fb0ef904660008681033e0e841e881190e6501d65b78adf02361ef40008a6f03aa04e4634952f0b8a06d42af8c4300ea31dc340819f11ea082c1d086e909ea0624328853682732dbc56f811b000229bc0ea81c918ee1a040b28c43096a11c40c287f5113a22ac3bc8139180107265b78adf0392310a1b2cc7718862dbc609885b0ff22b7c63b8c4316de)) (q (ReplayFast.packedGroup 6 0x52611e80750292087456781bd1856098a0a4c367029230f461d8b65112e30920dec21d0b422b62099c135088a00c424b8013037a04cc45941bd826624120dbcf75000a039c341954707aa328a09ec6bf0d8e1cc407388810c66091c24886c305a20bfcaa3413580620f8412b84b5013e00c431f81cd051d041e44082990e1e0842073c031051254740738001027a182438095610af217d436c8501026a1f32073c0e7000204f407880310c12579431f8439288e18a4a5984d1004a09d430084b5016602b424a8007020e1cdc2bc976d09fd041ea8e85790a9a09b4266800c81cf069400080e704ae00c43049623001a02cc05682892a8e52cc12a40e7800200c430482ef05fe003405994472966188c056833f06e900c6018863f00625354262862701ce0bbc2f440e780625354313829a806300c42de86330062039c44081bc8063039c018888106721c3c1c88633017e0f54ab082468063041c073888100621184233806309a20a5caba8591289e128a083c0e7006206dcaa78106836f15cc07388810c1208fc2de86fb2c6e57fc1ba825d2a5e1b5c36a8ef3036e0c2c21040e781ce5474144c0010b7909d6a8e823e848b4f1c85041b1945242820bbd0830292445a073c025000200c42338609296605dc1cd8478806335ec122803108c2157c30486e901ce0004b8e8e750362375a073c0e708da0294122855f0dd2017c47f827500e20c7c543807484eb2a645438a8a848b0914073846d088a15cca8e954f00be35ec0c28073014a046c0388816847f11b423386090b7a1becb1b87bd047e14a2122c5bd0d5618cc43b81bdabfe091a0bac267057d039e07381750b7906c647f8a871b2105d607382890c1252cc495825702ea05de0d2858882eb017caa7954500e60c6413a40e784ae1afc31988e90d8e0264ab082ff0c120914042d547092100c6a1d8461006255d441e860911d2039c0d880852e3a39d414b4085810a1af2073c8e9006211b430483410d7a52cca2397cb0c46039c03a81c7067a3072018cd7b107a11b42308467088a18240d881bd014a4b1c96980310bfa103c0ba886110d64b64408864505624aec17992910c2e05dc116834b055105de8c5881323fe5f440bb829f10d10aa696380310bfa103c432940d05510ac6322943b258e00c42fe840f10ca50348c5826b05530fd433888390e8a1aac15e94c0837b23a40428609088a11b449594b3051250ec2338105037a234c15e8287217e14c48e44287afe656f4135838c837b445c8d59337268a0e2c97f4085925611b423386ab0d7e1b1c31980990c860c0401680852356558415e82ff0f5609ac97f40858bfa24ac2368445005a103c432940d010a1d1439841b188da119c22292e5268e50ec49591cb22665994435881103621afc36396232876472cb32886b10224c6416f86412b7a060412f944a836350ec8e5860929660a24a25931905be21a20bac467258e4fc492884450bfa232ca1d944f112a462a082c4d1289d02963548175020a577c0524105800241842af86090dd2152410b82e5000a1af4aaa8213020a16ec12088210e4905d63148b0102ea1aa4af280a50c12511c31184792e3a41a422c90592876404414c826b2a3a333a0bac6c30183127c1f240a5814a50ec80884b5037a210403183e4814b4184833905b0c1212c483480a50a46145c29880f920c6004c36c95db2a96528c0808217083215cc23f8881066606c2052d43b2022197c304802904d6251c32d948b20b2085c1b480a505e618a42e04039888a00e431386c329aa00e43138001088a018406086772d765dd447940c18eea00e400080c1194653ec3dc80bf088a52d430586bf243e11f41548287087a05d42da42a991ea175c3b64287842a0234143877a818300e431384452976535403080c105470e0403f40c18c5e1dd201cc039088a030415141cd8d860004440921f0f721824123876f09ae0fec25a957512c903063618001243e0ddc0e6963505621aec0dc959101820dd20e6c3d103990a8e01c8f75088a0a8a01cc6bf00710a8ec29800480730a8c01c86c305510ac63128001051e0d7c35d42a98f7200043b694a90eea20fc35486bb13e20dd2151c039088a487c0008881048e1894c29840280731b0c3dc8445243e000444094092b5600e4c1882a30c12091c26b83fb12ca12d4a0b42a380021b0c0d0877485373dd420a8004852b56ac35442878e323a3a142c573081909d608d8056824304849dc41ef887a0cec0f742578d86074c14c424b81aa04aa0e9c1d3004a5d9203dc07b0002221a123c6c7080d00862a195c50042520c35d410d838206d422b810d023d05d6aba863f31121124313827529aa55540ba40ef807203bca11421d95721234559416d81aa529208ec29918821764636807509f605b4aa78c75043a30441bb86ff023a004c0cd967a843b091c6108c6d02da087461797230f1a52e210ecc6d00ea05b4aa78c750dda176427d81db0e5e0ea410e8476848f31b403a816d2a9e31d437685d90ade13ec0ed87ec82db31b403a951d02d9087607480b518a90856abc808c83d7035454241d9ac6a0a8a0e4c72901f106166bd85ca807f05ec335402583d60ddc0f581c9030a091ca4b8025007e069c0ef80b101da162c239403fa92e00fc09582a90dc20d72012c00103b206140e48247004a) (q (ReplayFast.packedGroup 6 0xc43780e8812b025400180e9000e044412580e9ab56532435440c7a1420a3483940958006083400195ab051e000c01680952fa2007c13e8257010a00bc24980c701d2494411e904481d317ec305827304ce08244038823118a03a411e93ad212d03a600992d90a5a12bcae980f8818f182cbe894b5217e007c233852d238d02560018093810a0242010c4b905d20e1401081ae812304441bb408b80020d0403f8283022218bc0aa4079810a0604088862f0245007e042801e80bb400485f823921a900ee3c492ba805f0964972401fa39a428c11e92e6801314b485f40038012007c0018649258d000e001926b287646ac11b822d2435007e0048075010a4d2400f92c70e3a3dd49a1401f8c9200260049347287646ac04293490c06420c017801f0bca186c3128627265a2eac90d87dd00ba00ec13992c7035639a4135881325fe201c4378979222d007ea1d91ab210600bc0049347010a4d2400f86ab0d7e1b1c03c808b24360014029828f04e6024497f886f222e25e440388130a36087a048c60304d61d3c0d585d30ab5022e001822d24d501e6841800324d650ec8d5823d0fba097c963401f800649aca1d86390bba11f43ee9083000649ac31c85dd08fa486c029943b235600bc0049347010a4d24301805d04e6007c31f8075088a01e40d586ad0c3e15bc0a74079800649ac23e921b00a60214a1d91ab04d64bfcb1a886f05320e1407085592f7d007e31c85dd00ba09cc841800324d611f490d80530bbe00249a3943b235602149a48603258e007c16d81272686201c406871d02a2204c464884506d6059c11083172542175437a80e70e9e0e0c97f405d80065824935401fa1064b1c00f863e8077486c841943b2356049c4038813000649ac15a932c803f50ec8d580852692049c40787db100e204c017844508c201d4996835309310026001816324d5000e0018257268d000ea1d91ab00ba031c0049083003e4bfc078803b258e0b4c0db864704ce17fc3a780791046094c001809104122034405884f281a0f34045817d092e543a03cc74f109a22c41e6808b02fa125c264403b8012420c06380d50075007e2b380c68013031c02e8647287646ac13385ff1eae00bc07492c7047a0814403880f10461f6c12980090122024c04a810725fe066cb0b80e301c2007c03c4107a87646ac133805d01d2031c04292c7287646ac169802f0bfe08f4102880d109e4d243a783cd02fa0802074d43b235600bc063864704ce17fc43792ff01d20af4176830304124a849a483c9100d03a60db80c710de4bfc06a8041287646ac017864711460b844038107025e4a82063d11700ba191ca1d91ab04ce02149a488a9100e208c063824e80bb50ec8d5826706f206f404281a5258e0174074934127d6575c0bb823d046e420cb01921a82ef0c5ca1d831523564d2488b88a9101a21144038813258e0b6c10b836b12a605dc0e6934301e206842318498842f50ec18a9349258e1c749a1820302ee2b22101c46d00b103a69a48521222d017602081a5258e50ec8d580e9047a08dc841805d24350806020934927a64d1428c934081d350ec8d58267010a4d240d292c705b6080c405940d037a191c10082f125fe51cc0749344840350ec8d58267010a4d240d292c705b62fb20d2c1bd2c1602149a481bd06f250ec8d58267222e22a410081a52bae14849a041a5900e20d4a1d81a50c921f72100d117010a4d240de83790a424d04aeb8075062e50ec8d58267010a4d24454880b281a191c0de83790a424d049f582e925fe08043d9837d100e20d4aeb81a52436192484188131eae557430e870908e90736b018176837b021495081bd222e4d242999344837b0dec2b392fe836f02149a441a5862e0c8c49f92a0829f4d0c230932c803f053c00f41498a6a428a09ec07115e504ee1d6805e826b000410d410784ca0f2201dc03b0b62508a073d3b902424d24296911681835fbc3a340bd8e462fb204cc0450179021604c80070062000436186c70d7e220429480c10666021435480e7096a196c083413381de052a083c5130d9e0a3a073c031000e1aa400085a6810b0214060c001000e00c447940998062001c2694085832e001e003860900025c74268862929660694b11800d06ea04ec0df80010c761704b1a40078c12095cb118007053218cc00682470bda021437d40078c1218f400398530dfa182431e86250062100ca1d86210c46588c04c80c10c9e2caa060d21f04ae076446e863e8133193c6624063890211ba01ac035217900c6073888100621824aef80992bb6018c25a95df020e04cc073888101321b6432d83330531026609984612bbe041c0188099018212d406d89a4813304cc0738881006218cc09a80630bd61b0433d8098826b04cc31980e7110204d42f68246826b04cc31995df020e00c430494a7096904ce7ba86092bbe085ca6a8031020e487c31f82570266114c17f82190ede160425a41338c42188c46e9634820f04d40738133288e16f43118106826704d436186bf0d8e1cc407388810c66091c24882d102660c24aa341339eea04d409e86bf0d8e1cc407388810c66091c24887070e8a0b4415e86c30e6a00c420c86430d56111424b855f036e0fb442485790e765554a1d8085074204cc20d814909d659943028865281a19b4853851f200d) (ReplayFast.packedGroup 6 0x24ac0644033806641cc02596232145012e299909e80670334106901b04ae42841d0826b17e600cc0638c0302aa2ff2019c099041a406c12b90a104d62b241a0878b10ae1fbc01985ff05be081c403883517da0e84177905301b2426c2c385150095036656481150db2046c07181df0aaa0672066c0f10006033406c807517fa2fd45648bf30ade0e8c84e857317f5036606c907304ae50ec850826b2035036604c80d90cce095c85040d9857a56f480d8307060a0bea066c0f10be20ddc83040a9852204aa051ca6521410266051800101ee047427d805d004a18fa02ec09500ba02a41bb943b03020bfc04c40a9a8720d2a02ec28f04fa0174a1c86a280bb0a3c13e80d1000219241bb83752876021426886390c4a5da4079963500ba13bc155827e8147000407b811d09f6183403cc0f10c0e02542ef85dd010a026423e96352fa2512c1bb837514960aac02e838d0ad6047c1358f4b0cf9017607897d1012a21bc02e80a300f102660c0834b058e21bc0de40918162155a01dc0850ee9008e0ac803b004611b41c081c8807b32e46768cef1a7e215c46786ed097a327a01dc03d2c061b8c01d403d807a580c0ac823501f100f60ac803b0c66008c361846b0c6a119401e8381051e24e436386bf026602a43d6403b82b2008c2368381028100b61898018804755540b4402183c2193200cc023003250ec3618001010a00840c08123013a08a4016840b0132044404a88df01b23052016c02300320004a1d8021024602143618003303e01e4042826b0915008601186490042008c04280010006042c1bb40218032008c01086c310de50ec10780850a6a0b1a010c02310de50ec01686c70d7e02143618001099e08b441f80210422024400188bd00761114066840f092e039cafa81cf0f890336a1d802310de5bd4016886b102201e4103805d014714d43ff4079a39a01c629a90be80b7472c9cd944b03d100ee011808510de024400181210d7e008c00086c7099e008411685e88047008c00c943b0d860004042805b03020d2401d812709fa0c54aaa8c0e8077016c01d839f010a008c36180050d520114ae988df022203640b3405b807603bc002836930a500ee01d801928761b0c116818080770064b01943b0d86000411686a9069600c435f862707020b1c0308ca30b3208cc107817d00f214d40014023803250ec3618095010a008c1a582c7070216640de402380460254205822d01de0012011c6c3003250ec0c0809508160004011803b000a00bc1358c7b23160e046514023803250ec04286c30302025420581271eea048200cc0850002220436180190046507438786f2804700640118071000204f453f40198046021436180190682016c3ba800114fe03943f18859051e32fc0ee80cd07e1016e00c8341004600041d0805b14fe32fc07281dd0145016e03880950816041c042800111021b0ca0e870f00b20bea00cd43b00e20254011840b010a000400c810700b6124c05f812f19a60f54645412f88161b0c00084a3121a091200cd43b00e2008c04286c300021dd41a48c97197e0c54579836320c20064b00405b80e20254205810700021b0c25a809f025e080c02d9568825f427c2989000820f1b0c000961709f20532011c6c3010a03640388001004604bcc4481fb01de0ec206cc10701b104be01186c3010a01c40978f75076104be00081fb2aaa16b407140c9829e04bc6014071851e00045348bf303ba01d43da839507f21c7c42b885b019222643f28bf901ca55d420f8bfd15921bcc2a0842d17f5008ea1d800100460524042803900e2553c05f8377092e059415e86b482930e54971407180721ee400088810d8633143198635130d008e147943b00e20ffc1a080850702008c2cc85ae80e302140b58cb9029255543618cbf07422fcc3558423000201c4a0980c682932fcc04a86ab0846021434f80012aaa038ca22881f00e2039412087e104261fdc008815b2ad20522038c07115cd05ae000816b02fe2ff453d8cef0f6206ec0388aec82ff1b1c042943b0002074404a840b2aaa038c29e83f110b61fe4a22815b031254e4343816114e6192453c8743067605fa0e8c00114d2300c0ee87b107ee216ca22821a82d705ac5fe9555022505ae0b580cd84761b0c1d0808500020744aaa8cef0432031c066957483a3038c0e885bf077e216c4b18a7e82d700040b58a7b14fe0efc10dd55501c505ae038821b2aaa05aa10dc0850d86041c67741bb997229ec0dd83f2843332e453d85c719a9085e06a8598840b112c2ba4081862a0202100c56f01f107de2bc814083c314d428e912c839f1e3c2a28552839b08dc81b41cb802603c420285350f0506f629a820e80db0254205806d08225b020dbc0030a2e14bc1d9938f2b66113a0d7d7970d6506b65fe866518e106ae5fe866718a50696adf811e8343021445e417d837e0cbc188843282ef11842bf846103c2063c021818f03c2152c0e7828f01a2088a0b3d3d5069230520b1d79d0255053e074814e82ab0594ae98ce882a3131c1ba414f84ae1dd2097c12f0006119c001809501d2095c0a7815112560a520a8c10705724c6a0a7c74526324e4c083815105f2053cad6856b0359053e9c9814f272d05469cb87cf029f143c9c6412f8396000a093c0f103ed048e12b816d0301041e4bd84e481d3)))) (q (q (ReplayFast.packedGroup 6 0x4fc4da80fb056d013601d81e3008a121cae980ad04161222024c03b0b4a011c34c8416808f5abc19e857b03cd00ee46c803781de00dc05a808503c603b40378472807303c401c96c500aa19e201bc715004a111401b847900ea017c0c282008073000c07880e1244a218c014400981e226ec0044037800218fc24395e5006e15cc314808503c603b436f803903360d7201cc1e30002121c314863f0ae603b436f95e5010a16644614037810a00dc1a281ff11b20c54152970e806f03c40a280010c7e0094c018085090e57942b984450c5200cc0f18405007200dc15e82dd025a4a3201cc26b01da1b7c3e440378006129c297890480670214019906b039a4092019d207018100beb57857c804300bc0109013010a0694098402f8042404c02380850386008410690128043008401783c520d900be0fc949720f600cc047809d010a41f401c9079006e00bc0f590588073573c042811120fa02d483c8351006f14cc02b4033808a182c839808520fa10742ff84af20f241c43a680eb1172204437488a90222015ca6487cf105500be0248341005e02140b1402f809259441c094f48043021483e400b8d8600ec0058001017e0ebc00580010042008c05f40218016000405f86a9051e574c0028283054618ba005c00b30a61b0c0428775004221bc147800b283a20fc3dc88f50bae12d4aba80bb0c62032c224835c8043002c04286c30eea000401c802102160adc08384728043002c3618085283a1dd439c80590d521ee447a88b70d8600142eb808d042a0374167862f07ad002e361800111021c3c042941c80134b3c07880e120d25ab49024003a87600cc0058007239a000c04a803700e1000ea1d809904ae00cc8e5800300421994622951d187d000ea1d80030066095c04c91cb004200bc56d400383b600cc005825706820264a1d807506ee1e2c8e5885b000606ac05a94df233a0bfc43791cd00121ada001c0010c7e0a3c07882730016095c019943b2396026401086650cce406c1ba83e301c2111402680032ec61734027805122ae06cc194815d0cd501360aa82850491012e08d8182806f085c00540338016001c019811100c100ce00582570132000c0198497006e12ac3338841009a5d4406b804b013e031c125404d801600cc01b800309560354025c00b000e113201bc0030016095c003939b006e0354c0e4037801600cc24b81f9051e09cc01b83750016095c07890a12462014ca25963101e6001c18b821f1026201c02d95ef019100de005803301e6125cba89631000e095c9cd8003068201fc477853901926072019c00b04ae001c26e8003006e012c207886b102200cc026824b10de0af40338208809b002c001804b0066020c12b800709ba00dc207886b102207e402682090016095c1a0807900b9019e0fc8257030208b40fc825701e20a1ca25406186ee002a026c00b01e603b400382bd045220541b6832501220f5a019c00b01e603b412b800709ba038401995bd2cfa5ab415e804d049608a440a81f106da0c8c1928327061a0f5a00fc04108ae0a44094400b81de000c07886a900da002c03e803100ce0184225801f26c90186005862700c203c4354803100fa03bc00180e50c0a028c036943b01c20364a13804d02321662033d57901a208c4079804100d2019c29c407d814600cc07886a90062007c84f400b81e2002c84f800b014600cc07886a90062007e07886a901de007a005c04b0015007e22280f100021b9c0db400b81de000c0728605014603c435480cd01c2002c018923305b6509c28e804d01d22eaa005c0ef000603943028037014601b407886a9003e033404c800101c2002c02997c311d6125c03e82bd068e199c3ea812b1026069c0bb88af0d164d9a072c0f101de000ca1d86a90062473429791c8814701b406683450b3101b6036801f019a02641ca8d7b0096199c15b802501c901b603680f10d52007c066951d01660d8446c80ad14aa03d2036c3e5003e033404c800101ca01b40668395016a033400f80e5013219942288365003e03341b18d9a80db1c0c1b1806d08be0d32036c6672d19007ea1d80ef0006033407880e1010a1aa447c80ed01b2007c0d3834501ce0f9485091cb2736068410281a926ce0134312846106e6110200fc0f100da007cbe8406d81322b245598acf15b60eec0eb81af005f1994a8e8ae0803f000420480f301da23e407886a901de000c066809904ae007c01781a1072a199c051805f015a02cc07b81c500d903de02685350056115c10740a381e25f4411680a280db03bc00180e100da23b2077c0f102e103a6ad7922c81cf069c05a813a81cb03c40d840d9857a124cb098348819b1c5404292e7032e000c29792e2804303342af8021081a2bb2010c0d9051e0e54010856f1979008604a800101ee17cc349856f19b218fc06880010f46021431496a103c6008206cc395000203dc03a8bfd17e62b240f181db0d6e062c2af85710ad21a4c9fc8bf517f6140c5fc40cd800203dc066807517e61adc56440cd800203dc0668ced15da1adc65c40cd800218fc14780d1072a00040428629050a078c04a802188161b7c3bb802101aa01ba064c041052209bc44440c7824a5d3a025c001088a18fa019c0f10066418415b80cd032e00ce12b90a1019a083480d840b00664004074907304d6) (q (ReplayFast.packedGroup 6 0x5d4400e9635051e095ca1d8111034218fc22282bd004a00841a0800301e203840ab803300ae268c05d843519f60e9429584a7006e0762019c00906ee0dd400a80f301da001cba8801d02ae0a3c08880010c7e00340108257068203c402080c91112027c0a1916f0b3600dc14e401d8556047c41484ef072d0056004837506ee0ba400e8033002a0a3a019c01d015a02cc004837705fe0ba41ba80250042095c14780830d3219ac01994a9067e089c286810f00120bfc17e81470afe116c2634033804a00241bb8375003a020c34c866b07a20bfc17e8257078e0d7200ec00906ee00cc1e887a506ea000401f801d0cd60ca431d948b29a10076019800906ee1e941e8803f0e6e0a3c17f82fd07420dd401096bf000600040ae9697008a01243a8835d014e347c6c880ff0df200ec00e885b0ff2012a024c00906ee1e94000868f0c7500fe07982a1009214e401f4049851e00241ba8001065218ec00884d104c100ce004837705fe044401080010f7e00241bb82ff05fa0ba407980ed06ba0b142c4861901710096010804904f200cc0128001023a008461f8adb16d631c43db818d2f5e303c1e88c2c8067000c010804917fa5d44000961f01a601ec08e804d187e2b6c5b587b702a60634bd780f3051e319c6078c2d0f4600ca026c02118a60126010800915b62daca6f81010236015cb11804904ae52a402481010042537c56d8b6b0236015c1478273018a02b4059800906ee0dd40f683d113de19ac13b822702e66042024c02118e2009601087450f260084b5f802504861d14000811d00120d040898745187e2ff40d694d911a100963a2802100120d04b5f8c3f16d60efc468885b0ff254e40c48c2d02ba0584633874314360e72010d51d004a0034a5c878d0f1e078c206800904ae50ec07680490e2a01bc1bb8375009a0684010865702ad008615e844501e2038402b8435004214c4909404d81e2574c022845b015a5da4153402181e2008412b800301c2013425284a7264d0136ade88e680930024012943b0b32001c4d1404780ea09243768097023609ea012c715081a009400483df051e272c1748375002a574c1ae82a100020a143149492802b09cc06280ed01661a64335801513b6235a01cc007001100ce1ce856b055607d2014c37700110096ac18008803f02ac078813709410026a1d871501e21aa423085f90092007c00180010072587c0238009081200e40018001003e587c02380090df203cc0e9802901da00cc02680fe8013074c38a8197095a0094004404780020412012c0f10e2a065c3548031013a072c38a844503a6009407886a90062038417a84bb057500e607880ed016a03cc38a86a900de065c0188472801300a407886a90e2a11840cb844503a600241a781750071002607886a90062074c38a8197117a600c0044029803e0e5401480e301e603b40268aec805302d407886a90e2a118400f80030b0a0e92012c04900520e8400680f10d5200c400f80012876013c31f95e509a218a401284790eea183c023805b029603b404e963501e6016405887f30f7e021c029405b803e33ba02cc0f10d5200c401483a1004a1dd400f877301e21aa4018802907421dd402c84b4808f03c435480010c7e1184012943b00520e8406d814b008d016605680b3287600a41d080f10d5200c424a959327a6020202ad6350caa10ea029c0ab016a10ac09a860f08f2349c669830f05560a040a5404fa8760e8400680f10d5200c400082bd02be4eec02080a90c525a22014c029003e000c02383a5016a038c576839b01da03cc026404781e21aa438a84611cea011c0189633003e22d443e80b5199d011e07886a9003e000c00080250c0e170c023832a8053074c0768029009e000c00f80012c3e02d45b58adb01e60124026404f81e21aa438a84610b0900a601487148067189c076943b02320d1405a80b100ca0f0c0a54029a876065c02780f1005212d402480333016251c0a540338092065ca1d804f005202d407886a9006200cc029812b08e5014e0008197015a03c43548031295218a405980b501e650ec07683d101ea104c18893d30dd500ce000862909a2065c25a80ad016602d4041943b01e2007c029849507ba1efc02a8619006614bc2024055a85e05e4043866a80a702d407886a908c203b400f979b07b1013e00180f10952129423c831d211500a604180f3003e000c0008d7b009e00a401d80ab016203c435484610abe007c00180010c5223fc6c896a90e0e1c2c6e4826d0aba1554335402981e21aa4230943b006217bc06d957502de052c014847b03361d1c028c5330025013e6bd805f01e603b4039804d823601bc0094049803e0e6a023c0010dce07f4300403b919a375a01bc55f0006000407f8d91087e1be200fd43b003d009e07680b10aae068a00fc71501da007c0008025006e547405680b5020202140138293081217c41ef814a804f02cca8e801f03e6078c1888315021200ac013867e806f021407886a9000215cc07681e3006e18a436f403781e21aa42b9846101e21aa4ae9800300020a3caba86eb1af613ec26c8392803f00ec02381e3006e111402680ed004a0684027801f010a012200fc0ed0ca6007a027d6af0dbe14242f685df0bea1bba024c0f101c21f2485490d705b25f0a023c03700765abc07880470092) (ReplayFast.packedGroup 5 0x1a7c354804501860162007c335001e07da019c04720b600cc83590670096532429280f8809741ac0289066808f102c052905b20d614bc833403daa5e18fa01ac79f039d00ce00380a4806350ec4d1400f8d8618cc018855f08ce11b42b98005006a01fc01989f7045e08cc007804b04fa20dc01e814b0c5e00da019c4610c6a18cc0194035806215cc23086350c661214019c66f0e32011a018c6a90047008c0b4401b8036001c01a803300620b1201ac093003700cc34e801b2c021aa2019c6c3004e1af2018c69d0072006c13482170d51009e01886350c6600e40138377006a15e40198545023e0126bc18047802e084201ac377004e00c401c85730a12047c019c011004e1afc01a8033051d00d63de85732aaa00fc2a9403388c224e401384670c6a18cc2bc85450422005c2eb8210804f0ddc01884671eea00e485486bf06ea00e4a1d80270d8e1b4c02e86430062047c0058467117a0af423086350c6611147ba834100321fa426397f1064e0aac21e862d002e196417b8033006a243c0278225094e127490c4035888a1b140c24033806a1aac24b9555008e012467d85d100ee1eaa013c00b0062118431a863305d2009c030828f06ea131caaa83dd00a607bc01940618f7a0542027d7c30472136c2db4047808e0b0201cc217007218cc7ba94c9000a16641518041032a063c29c875706b500e610b8f7529920014313863d0c1a00c42bd857f009e00e4020955502c5013eaaa812a8073189c178940b11de5aec4fb81910b6100d62b18139006900b60e3828313dd004600f828f009e0ddc17483752c4600e42d980210d8e044400881c7050603742c7802d0886061a008c01f051e1a7c3178329065a0042027c01f2aaa0082008c04f00221d52000c00102d9005600a806280bf000405e405d802a0cca02dc0010a210166000825a80af000406f4053802a067a027c0010d750136000975e8097000408b404980020e9a01fc0010de100ee00082c28073000448d40378002328a019c015098100ae00a877e8053005407e4017802a005a013c0150cd1009600a826e8043000405f401f80020a62006c00103c9002600a802a80031c540068001001202c4055824d003b07b400ac88b051d003600680150002002406a943b005200e44d1811f003e14242bc8146802b103400a80010012035400680f106ea0a3c2cb8026802b00240008375016202aca5c8791049a03b4147837f04dd000e003835c80030024078800106ee0dd400a800d000e18fc08880030d320a3c335810d0a1a089cbb484610b320b12001c009000e005412b877500021344004837706ea005407980ed000e))) (q (ReplayFast.packedGroup 4 0xc4147811f01760aacb1a4003800208ac000800b0d7e1b1c01f83dd000650bc01a95928007001400080392be600fc285800280030a3c002800d0002001c437808b058900360009889000a19dc006800f04a20012007c005000e047c007400d81aa003401d400f800a001c125985305890006000800986ee0012000c005000e000408882fd05890006002837706ea001c00487530556047c0208001003a0e62004c005000e0ddc08883753112002c009811f001e010406a8001036a06fc0e0809b020605ec0ea800911121c14138806a8027001c17682c4801f001c1bb811106ea50ec29f811f0aca03540068d6b00864844247400580265554007828f0d520014017827d050600ca017c467005d00ce34f86a901860a2a002c013001e0a3ca1d86a90d86001413e8283010a00e41c082a3006618bcbf882dd0296017a007c00f2aaa004a007c8d90016003a009c04d008e00fc3548599001601140258013019d013601b805b18f60012025c00b0d5250ec2cc8037007e011c02280130d86052c025808501420f9c010804d1a620f64459404b810a2232009c28f0d3e004c3de8573010a119c2a997e6808b0a3c0238033006e1664a1d800b0d860114002827d010a23bc44685af02960b743a540478b3250ec00588d90be202142d74045851e) (q (ReplayFast.packedGroup 3 0xc31986350036002c35f86c7006e0f7414e87190055002600480050002000c31a801b0d8602bc05b802706ea0094237800d096a064c0cc862f0112015c00a802c801b00141ba8377001202dc05780d5000e00c408f80290d8e0a3c19382ad00aa0752004c005000e000400186c30012035401382c4801300240028011000e000400186330c6a006c36182a12ea2009c1ba970f053a047ca0187190091000e04980048003000445b80030042003400c80032aaa0c4a001c00f0d7e000c00280010072001c361837706ea00c425a811f0556522c24d400f837200f42bf8000801b000c0028001243e00e4003837706ea) (ReplayFast.packedGroup 2 0xf800100461924000c009000a0004001801b0d86009c1ba800700824f4c2d88446800f000431a800506ee0dd4003800b023e0abc20082ad064e1b0c0138009000618cc00d86c70422005c1e59709006e0a72005c001000a0dd436180270012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37079 : (runProg 6 (evenMask 217) (s37079,get4 s37079 0) p37079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h110 h116 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z6741 u104 104),(R u1 Z3 1)⟩,⟨Z885,Z4554,Z7338,Z885⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5858 u48 48) u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z166,Z3680,Z6840,Z166⟩,⟨(R u88 Z1159 88),(R Z4815 u96 96),(R (R Z7470 u104 104) u110 110),(R u88 Z1159 88)⟩,⟨Z1900,(R (R Z5323 u48 48) u86 86),Z1900,Z1900⟩,⟨Z2793,(R Z6144 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z434 65),Z3980,Z7116,(R u65 Z434 65)⟩,⟨Z1329,(R Z4979 u76 76),Z7692,Z1329⟩,⟨Z2125,(R Z5439 u48 48),Z2125,Z2125⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6322 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z690,(R (R Z4270 u86 86) u96 96),Z7226,Z690⟩,⟨Z1470,(R Z5082 u86 86),Z7807,Z1470⟩,⟨Z2300,(R Z5727 u96 96),Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z6587 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3515,(R Z6760 u110 110),(R u65 Z28 65)⟩,⟨Z940,Z4632,Z7360,Z940⟩,⟨Z1770,(R Z5244 u84 84),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5911,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R Z6867 u104 104),(R u65 Z232 65)⟩,⟨Z1256,(R Z4890 u48 48),(R Z7590 u104 104),Z1256⟩,⟨Z1930,(R Z5349 u86 86),Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z6174,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z480,(R Z4070 u76 76),Z7136,Z480⟩,⟨Z1366,(R (R (R Z5010 u76 76) u96 96) u124 124),Z7722,Z1366⟩,⟨(R u42 Z2146 42),Z5551,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3093 u52 52),Z6443,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z727 15),Z4336,(R Z7244 u110 110),(R u15 Z727 15)⟩,⟨Z1500,Z5129,Z7836,Z1500⟩,⟨(R u42 Z2355 42),Z5762,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3258 127),Z6627,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3572,Z6784,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z4716 u48 48) u124 124),Z7411,(R (R Z995 u24 24) u52 52)⟩,⟨Z1815,(R (R Z5265 u84 84) u96 96),Z1815,Z1815⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z5991,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3828,Z7047,(R (R u70 Z298 70) u86 86)⟩,⟨Z1290,(R (R Z4917 u48 48) u76 76),Z7641,Z1290⟩,⟨Z2002,(R Z5374 u86 86),Z2002,Z2002⟩,⟨(R u116 Z2896 116),Z6214,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4118 u76 76),Z7165,(R u79 Z556 79)⟩,⟨Z1394,(R Z5031 u76 76),(R Z7748 u104 104),Z1394⟩,⟨Z2214,Z5597,Z2214,Z2214⟩,⟨(R u127 Z3165 127),(R Z6518 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4440,(R Z7268 u110 110),(R u79 Z748 79)⟩,⟨Z1517,(R Z5155 u124 124),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5792 u48 48),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6656,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z6822 u104 104),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),Z4759,(R Z7437 u104 104),(R Z1074 u86 86)⟩,⟨(R u116 Z1852 116),(R (R Z5299 u48 48) u84 84),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2762,Z6110,Z2762,Z2762⟩⟩,⟨⟨Z353,Z3876,Z7071,Z353⟩,⟨Z1306,(R (R Z4936 u76 76) u84 84),(R Z7668 u104 104),Z1306⟩,⟨Z2040,(R Z5405 u86 86),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6262,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,Z7190,(R u15 Z622 15)⟩,⟨Z1410,(R (R Z5057 u84 84) u86 86),Z7774,Z1410⟩,⟨(R u42 Z2245 42),(R Z5676 u48 48),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3210,Z6548,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),(R Z4506 u124 124),Z7295,(R u79 Z788 79)⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z5825,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,Z6687,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z6747,(R u1 Z8 1)⟩,⟨Z889,Z4588,Z7343,Z889⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5218 u48 48) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5862 u124 124),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3691,(R Z6844 u110 110),(R Z190 u84 84)⟩,⟨Z1171,Z4848,Z7481,Z1171⟩,⟨Z1911,(R Z5330 u86 86),Z1911,Z1911⟩,⟨(R Z2802 u86 86),Z6150,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),Z4016,Z7120,(R u65 Z446 65)⟩,⟨Z1333,(R Z4983 u76 76),(R Z7698 u104 104),Z1333⟩,⟨(R Z2133 u106 106),Z5509,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6334 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4290 u86 86),Z7230,(R Z695 u6 6)⟩,⟨Z1480,(R Z5087 u86 86),(R Z7814 u110 110),Z1480⟩,⟨Z2319,(R Z5738 u96 96),Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z6600,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z6768,(R u65 Z32 65)⟩,⟨Z961,Z4648,(R Z7370 u104 104),Z961⟩,⟨Z1789,(R Z5249 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2632 113),(R Z5938 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z6873,(R u65 Z239 65)⟩,⟨Z1261,(R Z4896 u124 124),Z7611,Z1261⟩,⟨Z1938,(R Z5354 u86 86),Z1938,Z1938⟩,⟨(R u127 Z2852 127),Z6186,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4080 u76 76) u96 96),(R Z7148 u110 110),(R (R Z507 u76 76) u106 106)⟩,⟨Z1375,(R Z5016 u76 76),(R Z7729 u110 110),Z1375⟩,⟨(R u42 Z2150 42),Z5560,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3097 u52 52),Z6474,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z732 15),Z4358,Z7249,(R u15 Z732 15)⟩,⟨Z1504,Z5137,(R Z7845 u110 110),Z1504⟩,⟨(R u42 Z2365 42),Z5767,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3263 127),(R Z6634 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z6788,(R u65 Z70 65)⟩,⟨Z1027,Z4726,Z7422,Z1027⟩,⟨Z1820,(R Z5269 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2719 49),Z6006,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z7052,(R u15 Z309 15)⟩,⟨Z1294,(R (R (R Z4921 u76 76) u84 84) u86 86),Z7646,Z1294⟩,⟨Z2019,(R (R Z5380 u86 86) u124 124),Z2019,Z2019⟩,⟨Z2912,(R Z6220 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z579,Z4130,Z7173,Z579⟩,⟨Z1398,(R Z5035 u76 76),(R Z7753 u104 104),Z1398⟩,⟨Z2223,(R (R Z5606 u96 96) u124 124),Z2223,Z2223⟩,⟨Z3191,Z6532,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z752 79),Z4466,(R (R Z7274 u104 104) u110 110),(R u79 Z752 79)⟩,⟨Z1521,Z5162,Z1521,Z1521⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5803 u48 48),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3322,Z6666,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z6827,(R u65 Z130 65)⟩,⟨Z1085,(R (R Z4768 u84 84) u86 86),Z7444,Z1085⟩,⟨Z1859,(R (R Z5305 u84 84) u124 124),Z1859,Z1859⟩,⟨Z2771,Z6126,Z2771,Z2771⟩⟩,⟨⟨(R Z378 u24 24),Z3881,Z7095,(R Z378 u24 24)⟩,⟨Z1315,(R (R Z4942 u76 76) u86 86),(R Z7674 u110 110),Z1315⟩,⟨Z2049,(R Z5411 u86 86),Z2049,Z2049⟩,⟨Z2965,Z6274,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z645 79),(R Z4194 u84 84),Z7194,(R u79 Z645 79)⟩,⟨Z1414,(R Z5067 u84 84),(R Z7781 u104 104),Z1414⟩,⟨Z2252,(R Z5694 u48 48),Z2252,Z2252⟩,⟨Z3218,(R Z6554 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4520 u96 96),Z7299,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5192 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5830 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z6696 u110 110),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z6752,(R u65 Z20 65)⟩,⟨(R Z915 u86 86),Z4604,Z7348,(R Z915 u86 86)⟩,⟨Z1750,(R Z5232 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2573 113),(R Z5866 u124 124),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3706,Z6851,Z194⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4859,(R Z7571 u104 104),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1920,(R (R Z5336 u48 48) u86 86),Z1920,Z1920⟩,⟨Z2806,(R Z6155 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z4046,(R Z7124 u110 110),(R u65 Z452 65)⟩,⟨Z1338,(R Z4993 u76 76),(R Z7708 u110 110),Z1338⟩,⟨(R u42 Z2138 42),(R Z5530 u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3056 127),Z6410,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z703,(R Z4302 u86 86),(R Z7234 u110 110),Z703⟩,⟨Z1490,(R Z5104 u96 96),(R (R Z7823 u104 104) u110 110),Z1490⟩,⟨Z2341,(R (R Z5747 u48 48) u96 96),Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z6611,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z6772 u104 104),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4688 u124 124),(R Z7381 u104 104),(R Z966 u84 84)⟩,⟨Z1798,(R (R Z5256 u84 84) u124 124),Z1798,Z1798⟩,⟨(R u113 Z2636 113),Z5962,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3810,Z6883,(R u70 Z284 70)⟩,⟨Z1268,(R Z4900 u48 48),Z7626,Z1268⟩,⟨(R u70 Z1960 70),(R (R Z5363 u86 86) u96 96),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6194,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4090 u76 76),(R (R Z7154 u104 104) u110 110),(R (R Z511 u76 76) u106 106)⟩,⟨Z1382,(R Z5021 u76 76),(R Z7737 u110 110),Z1382⟩,⟨(R u42 Z2154 42),(R Z5575 u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3140 63),Z6486,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4406 u48 48),(R Z7253 u110 110),(R u15 Z739 15)⟩,⟨Z1509,(R Z5142 u96 96),Z1509,Z1509⟩,⟨(R Z2372 u48 48),Z5782,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3268 63),(R (R Z6640 u104 104) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z6807,(R u1 Z90 1)⟩,⟨Z1046,(R (R Z4735 u76 76) u86 86),(R Z7427 u104 104),Z1046⟩,⟨Z1827,(R Z5279 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2733 113),(R Z6015 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,Z7057,(R u79 Z334 79)⟩,⟨Z1298,(R (R Z4927 u76 76) u84 84),Z7651,Z1298⟩,⟨(R Z2027 u104 104),(R (R Z5388 u86 86) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),Z6231,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z585,(R Z4148 u96 96),Z7178,Z585⟩,⟨Z1402,(R (R Z5045 u76 76) u124 124),Z7758,Z1402⟩,⟨Z2230,(R (R Z5648 u48 48) u124 124),Z2230,Z2230⟩,⟨Z3196,Z6538,Z3196,Z3196⟩⟩,⟨⟨Z758,Z4478,Z7281,Z758⟩,⟨Z1533,Z5167,Z1533,Z1533⟩,⟨(R u49 Z2511 49),(R Z5809 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z6671,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3645,Z6831,Z158⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4785 u86 86),Z7451,(R (R Z1102 u6 6) u24 24)⟩,⟨Z1871,(R (R Z5309 u48 48) u84 84),Z1871,Z1871⟩,⟨Z2776,Z6131,Z2776,Z2776⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3885,Z7106,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1320,(R (R (R Z4950 u76 76) u86 86) u124 124),Z7680,Z1320⟩,⟨(R Z2054 u48 48),(R (R Z5415 u86 86) u124 124),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u42 Z2981 42),Z6286,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4238 u48 48) u84 84),Z7200,(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5072 u84 84),(R Z7792 u110 110),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2262,(R Z5716 u96 96),Z2262,Z2262⟩,⟨(R Z3226 u110 110),Z6563,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4536 u96 96),Z7306,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1627 u24 24),(R (R Z5196 u84 84) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),(R Z5834 u48 48),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z6710,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z6756,(R u65 Z24 65)⟩,⟨Z924,(R Z4614 u124 124),Z7354,Z924⟩,⟨Z1761,(R (R Z5236 u84 84) u96 96),Z1761,Z1761⟩,⟨(R u113 Z2577 113),(R (R Z5871 u48 48) u124 124),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3719,Z6861,(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4874 u124 124),Z7577,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1925,(R Z5340 u86 86),Z1925,Z1925⟩,⟨(R u127 Z2834 127),Z6166,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z471,(R (R Z4054 u76 76) u84 84),Z7131,Z471⟩,⟨Z1343,(R (R Z5004 u76 76) u96 96),(R Z7716 u104 104),Z1343⟩,⟨(R u42 Z2142 42),(R (R Z5540 u96 96) u124 124),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3063 127),Z6430,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4322,Z7239,(R u70 Z711 70)⟩,⟨Z1495,Z5118,(R (R Z7829 u104 104) u110 110),Z1495⟩,⟨(R Z2345 u110 110),(R Z5751 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3254 127),Z6622,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3559,Z6780,(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,Z4708,(R Z7388 u110 110),Z973⟩,⟨Z1809,(R (R Z5260 u84 84) u96 96),Z1809,Z1809⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z5970,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3817,Z7041,(R (R u70 Z294 70) u86 86)⟩,⟨Z1286,(R (R Z4910 u76 76) u96 96),Z7635,Z1286⟩,⟨Z1978,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1978,Z1978⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6206 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4102 u76 76),(R Z7159 u110 110),(R u15 Z531 15)⟩,⟨Z1389,(R Z5026 u76 76),Z7742,Z1389⟩,⟨Z2189,(R Z5584 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6504,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4422,Z7260,(R u79 Z744 79)⟩,⟨Z1513,Z5148,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5786 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6651 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z6818,(R u65 Z115 65)⟩,⟨Z1069,(R (R Z4747 u48 48) u76 76),Z7432,Z1069⟩,⟨Z1836,(R Z5284 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2744 113),Z6027,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,Z7063,(R u79 Z343 79)⟩,⟨Z1302,(R (R Z4932 u76 76) u84 84),(R Z7660 u104 104),Z1302⟩,⟨Z2033,(R (R Z5395 u86 86) u124 124),Z2033,Z2033⟩,⟨(R u113 Z2946 113),Z6250,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z590,Z4168,Z7183,Z590⟩,⟨Z1406,(R (R (R Z5052 u48 48) u76 76) u124 124),(R Z7764 u110 110),Z1406⟩,⟨Z2238,(R Z5657 u96 96),Z2238,Z2238⟩,⟨Z3200,(R Z6543 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z763 15),Z4496,(R Z7288 u110 110),(R u15 Z763 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5178,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),(R Z5813 u48 48),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6676 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z162,Z3663,(R Z6835 u110 110),Z162⟩,⟨(R Z1153 u24 24),(R Z4794 u86 86),Z7459,(R Z1153 u24 24)⟩,⟨Z1894,(R Z5314 u86 86),Z1894,Z1894⟩,⟨Z2781,Z6138,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z3927,(R Z7111 u104 104),(R u1 Z415 1)⟩,⟨Z1324,(R (R Z4968 u76 76) u96 96),Z7687,Z1324⟩,⟨(R u42 Z2087 42),Z5419,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3009,Z6310,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z660 79),(R Z4258 u86 86),Z7217,(R u79 Z660 79)⟩,⟨Z1447,(R (R Z5077 u86 86) u96 96),(R (R Z7799 u104 104) u110 110),Z1447⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5722 u96 96),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3232 63),(R Z6575 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z864,(R Z4544 u96 96),Z7333,Z864⟩,⟨(R Z1631 u24 24),(R (R Z5200 u84 84) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z5854,Z2541,Z2541⟩,⟨Z3456,Z6733,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z6742,(R u1 Z4 1)⟩,⟨Z886,Z4570,(R Z7339 u110 110),Z886⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5207 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z5859 u48 48),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z167,Z3686,(R Z6841 u104 104),Z167⟩,⟨(R u88 Z1161 88),(R Z4822 u48 48),(R Z7472 u104 104),(R u88 Z1161 88)⟩,⟨Z1901,(R Z5327 u86 86),Z1901,Z1901⟩,⟨Z2796,Z6146,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z437 65),Z4002,Z7117,(R u65 Z437 65)⟩,⟨Z1330,(R (R Z4980 u76 76) u96 96),(R Z7693 u110 110),Z1330⟩,⟨Z2128,(R Z5477 u48 48),Z2128,Z2128⟩,⟨(R Z3016 u106 106),Z6328,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4272 u86 86) u96 96),Z7227,(R Z692 u6 6)⟩,⟨Z1471,(R (R Z5084 u48 48) u86 86),(R Z7808 u110 110),Z1471⟩,⟨Z2312,(R (R Z5728 u48 48) u96 96),Z2312,Z2312⟩,⟨(R u63 Z3238 63),(R Z6588 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z6762,(R u65 Z29 65)⟩,⟨Z941,(R Z4634 u48 48),Z7361,Z941⟩,⟨Z1786,(R (R Z5245 u84 84) u124 124),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5915,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z6868 u104 104),(R u65 Z233 65)⟩,⟨Z1257,(R Z4892 u124 124),Z7595,Z1257⟩,⟨Z1932,(R (R Z5350 u86 86) u124 124),Z1932,Z1932⟩,⟨(R u127 Z2847 127),Z6175,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z491,(R Z4072 u76 76),Z7139,Z491⟩,⟨Z1369,(R (R Z5011 u76 76) u96 96),Z7725,Z1369⟩,⟨(R u42 Z2147 42),(R Z5555 u48 48),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3094,Z6446,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z728 15),Z4350,Z7246,(R u15 Z728 15)⟩,⟨Z1501,Z5132,(R Z7838 u110 110),Z1501⟩,⟨Z2356,Z5763,Z2356,Z2356⟩,⟨(R u127 Z3259 127),Z6628,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,Z6785,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1023,(R Z4718 u48 48),Z7412,Z1023⟩,⟨Z1817,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1817,Z1817⟩,⟨Z2700,Z5995,Z2700,Z2700⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3829,Z7048,(R (R u70 Z299 70) u86 86)⟩,⟨Z1291,(R Z4918 u76 76),Z7642,Z1291⟩,⟨Z2003,(R Z5377 u86 86),Z2003,Z2003⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6215,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4120 u76 76),Z7166,(R u79 Z557 79)⟩,⟨Z1395,(R (R Z5032 u48 48) u76 76),(R Z7749 u104 104),Z1395⟩,⟨Z2217,(R Z5598 u96 96),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z6519 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4450,Z7270,(R u79 Z749 79)⟩,⟨Z1518,Z5157,Z1518,Z1518⟩,⟨Z2499,(R Z5794 u124 124),Z2499,Z2499⟩,⟨Z3318,(R Z6658 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z6823,(R u65 Z127 65)⟩,⟨Z1075,Z4760,Z7439,Z1075⟩,⟨Z1853,(R (R Z5301 u84 84) u124 124),Z1853,Z1853⟩,⟨Z2767,Z6111,Z2767,Z2767⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3877,Z7072,(R (R Z374 u6 6) u24 24)⟩,⟨Z1307,(R (R Z4938 u76 76) u86 86),(R (R Z7669 u104 104) u110 110),Z1307⟩,⟨Z2042,(R (R Z5406 u86 86) u124 124),Z2042,Z2042⟩,⟨(R u113 Z2956 113),(R Z6266 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4184 u124 124),Z7191,(R u15 Z632 15)⟩,⟨Z1411,(R Z5059 u84 84),(R Z7777 u104 104),Z1411⟩,⟨(R u42 Z2246 42),(R Z5678 u124 124),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3212,Z6550,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z793 79),Z4510,Z7296,(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5183 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z5826 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,Z6688,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z6748,(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4592,Z7344,(R (R Z912 u84 84) u86 86)⟩,⟨Z1712,(R Z5223 u84 84),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5863 u48 48),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3694,Z6846,(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,(R Z4850 u96 96),(R Z7484 u110 110),Z1181⟩,⟨Z1912,(R Z5331 u86 86),Z1912,Z1912⟩,⟨(R Z2803 u86 86),Z6151,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4034 u48 48),(R Z7121 u104 104),(R u65 Z447 65)⟩,⟨Z1334,(R (R Z4987 u48 48) u76 76),Z7700,Z1334⟩,⟨(R Z2134 u106 106),(R Z5510 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6335 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4294 u86 86),(R Z7231 u104 104),(R Z696 u6 6)⟩,⟨Z1481,Z5088,(R Z7818 u104 104),Z1481⟩,⟨Z2338,(R (R Z5739 u48 48) u96 96),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z6603 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z6769,(R u65 Z34 65)⟩,⟨Z962,Z4676,Z7375,Z962⟩,⟨Z1791,(R Z5253 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R Z5939 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3763,Z6876,(R u70 Z275 70)⟩,⟨Z1262,Z4897,(R Z7613 u104 104),Z1262⟩,⟨Z1941,(R (R Z5359 u48 48) u86 86),Z1941,Z1941⟩,⟨Z2859,Z6190,Z2859,Z2859⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4082 u76 76),Z7151,(R (R Z508 u76 76) u106 106)⟩,⟨Z1376,(R (R Z5017 u48 48) u76 76),Z7732,Z1376⟩,⟨(R u42 Z2151 42),Z5561,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3124,Z6476,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z734 15),Z4366,(R Z7250 u104 104),(R u15 Z734 15)⟩,⟨Z1505,(R Z5138 u96 96),(R Z7851 u110 110),Z1505⟩,⟨(R u42 Z2366 42),(R Z5775 u48 48),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3264,(R Z6635 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z6789 u110 110),(R u65 Z71 65)⟩,⟨Z1038,Z4728,Z7423,Z1038⟩,⟨Z1822,(R (R Z5273 u48 48) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2727 113),Z6007,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7053,(R u15 Z320 15)⟩,⟨Z1295,(R (R Z4923 u76 76) u84 84),Z7647,Z1295⟩,⟨Z2022,(R Z5381 u86 86),Z2022,Z2022⟩,⟨(R u49 Z2920 49),Z6226,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z580,Z4138,Z7175,Z580⟩,⟨Z1399,(R Z5042 u76 76),Z7754,Z1399⟩,⟨Z2224,(R Z5621 u48 48),Z2224,Z2224⟩,⟨Z3192,Z6534,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z753 79),Z4468,(R Z7276 u104 104),(R u79 Z753 79)⟩,⟨Z1522,(R Z5163 u124 124),Z1522,Z1522⟩,⟨(R Z2505 u104 104),(R Z5805 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3323,Z6667,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z6828,Z139⟩,⟨Z1094,(R Z4775 u84 84),(R Z7446 u104 104),Z1094⟩,⟨(R u116 Z1860 116),(R Z5306 u84 84),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2773,Z6127,Z2773,Z2773⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3882,Z7096,(R (R Z379 u6 6) u24 24)⟩,⟨Z1316,(R (R Z4943 u76 76) u86 86),Z7676,Z1316⟩,⟨(R Z2051 u48 48),(R (R Z5412 u48 48) u86 86),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2966,Z6275,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z646 79),(R Z4206 u84 84),(R Z7195 u104 104),(R u79 Z646 79)⟩,⟨Z1418,(R (R Z5069 u48 48) u84 84),Z7786,Z1418⟩,⟨(R u42 Z2256 42),(R Z5704 u48 48),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3221,(R Z6555 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4524 u96 96),(R Z7300 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5193 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z5831,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,(R Z6698 u110 110),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z6753,(R u65 Z21 65)⟩,⟨Z917,(R Z4606 u48 48),(R Z7349 u110 110),Z917⟩,⟨Z1751,(R (R Z5233 u84 84) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2574 113),Z5867,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3715,Z6854,(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4864 u48 48),Z7573,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1922,(R Z5337 u86 86),Z1922,Z1922⟩,⟨(R u63 Z2814 63),(R Z6156 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z455,Z4048,Z7126,Z455⟩,⟨Z1339,(R Z5001 u76 76),Z7710,Z1339⟩,⟨(R u42 Z2139 42),Z5531,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3057 127),Z6411,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4306 u86 86) u124 124),Z7236,(R u70 Z705 70)⟩,⟨Z1491,Z5112,(R Z7825 u104 104),Z1491⟩,⟨(R Z2342 u110 110),(R (R (R Z5748 u48 48) u96 96) u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3251 127),Z6612,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z6774,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4692,(R Z7382 u104 104),(R Z967 u84 84)⟩,⟨Z1799,(R Z5257 u84 84),Z1799,Z1799⟩,⟨(R u116 Z2679 116),Z5963,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u70 Z286 70),Z3811,Z7037,(R u70 Z286 70)⟩,⟨Z1282,(R (R Z4904 u76 76) u84 84),(R Z7629 u110 110),Z1282⟩,⟨(R u70 Z1969 70),(R (R Z5364 u86 86) u96 96),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6195,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z512,(R Z4092 u76 76),(R Z7156 u104 104),Z512⟩,⟨Z1383,(R Z5023 u76 76),Z7739,Z1383⟩,⟨(R u42 Z2155 42),(R Z5579 u124 124),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3151 127),Z6494,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4408 u48 48),Z7255,(R u15 Z741 15)⟩,⟨Z1510,(R (R Z5144 u48 48) u96 96),Z1510,Z1510⟩,⟨Z2401,(R Z5783 u48 48),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z6646 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z6811 u104 104),(R u1 Z91 1)⟩,⟨Z1048,(R Z4742 u76 76),Z7428,Z1048⟩,⟨Z1829,(R (R Z5281 u48 48) u84 84),Z1829,Z1829⟩,⟨(R u113 Z2738 113),(R Z6016 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,Z7058,(R u79 Z335 79)⟩,⟨Z1299,(R (R Z4928 u76 76) u84 84),(R Z7653 u104 104),Z1299⟩,⟨(R Z2028 u104 104),(R Z5389 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z6234,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z587,Z4152,Z7179,Z587⟩,⟨Z1403,(R Z5046 u76 76),(R Z7759 u110 110),Z1403⟩,⟨Z2235,(R Z5653 u96 96),Z2235,Z2235⟩,⟨Z3197,Z6539,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z759 15),Z4482,Z7282,(R u15 Z759 15)⟩,⟨Z1536,(R Z5168 u48 48),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z5810,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z6672,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3649,(R Z6832 u104 104),Z159⟩,⟨Z1129,(R Z4787 u86 86),Z7452,Z1129⟩,⟨Z1873,(R (R Z5310 u84 84) u124 124),Z1873,Z1873⟩,⟨Z2777,Z6132,Z2777,Z2777⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3886,Z7107,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1321,(R (R Z4951 u76 76) u86 86),Z7681,Z1321⟩,⟨(R Z2056 u48 48),(R Z5416 u86 86),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u42 Z2984 42),Z6290,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4246 u84 84) u124 124),Z7201,(R u79 Z657 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5074 u86 86),(R Z7793 u110 110),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2273,(R Z5717 u96 96),Z2273,Z2273⟩,⟨(R Z3227 u110 110),Z6566,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4538 u48 48) u96 96),Z7330,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1628 u24 24),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z5836,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3446,Z6711,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R Z6757 u104 104),(R u65 Z25 65)⟩,⟨Z934,(R Z4616 u124 124),(R Z7355 u104 104),Z934⟩,⟨(R Z1762 u106 106),(R Z5237 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,Z5883,Z2594,Z2594⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3722,(R Z6863 u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1235,Z4877,(R Z7581 u104 104),Z1235⟩,⟨Z1926,(R (R Z5341 u86 86) u96 96),Z1926,Z1926⟩,⟨(R u127 Z2837 127),Z6167,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4058 u76 76) u86 86),Z7132,(R u42 Z472 42)⟩,⟨Z1355,(R (R Z5006 u76 76) u96 96),(R Z7717 u104 104),Z1355⟩,⟨(R u42 Z2143 42),(R Z5541 u96 96),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3068 u124 124),Z6431,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4326 u96 96),Z7240,(R u70 Z714 70)⟩,⟨Z1496,Z5121,(R Z7832 u104 104),Z1496⟩,⟨Z2347,(R (R Z5752 u96 96) u124 124),Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z6623,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,Z6781,(R u65 Z63 65)⟩,⟨Z978,(R Z4710 u48 48),Z7390,Z978⟩,⟨Z1812,(R (R Z5262 u84 84) u96 96),Z1812,Z1812⟩,⟨(R u116 (R Z2696 u84 84) 116),Z5982,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u70 Z295 70),Z3823,Z7042,(R u70 Z295 70)⟩,⟨Z1287,(R Z4912 u76 76),(R Z7636 u104 104),Z1287⟩,⟨Z1980,(R (R Z5370 u86 86) u96 96),Z1980,Z1980⟩,⟨(R u116 Z2886 116),Z6210,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4106 u48 48) u76 76),Z7161,(R u79 Z550 79)⟩,⟨Z1390,(R (R Z5027 u76 76) u124 124),(R Z7744 u110 110),Z1390⟩,⟨Z2191,(R Z5586 u124 124),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R Z6508 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4426 u96 96),Z7263,(R u79 Z745 79)⟩,⟨Z1514,Z5149,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5788 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6652 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z6819,(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R Z4752 u86 86),Z7434,(R Z1070 u86 86)⟩,⟨Z1846,(R Z5286 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2745 113),Z6102,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,Z7066,(R u79 Z344 79)⟩,⟨Z1303,(R (R (R Z4933 u48 48) u76 76) u84 84),Z7662,Z1303⟩,⟨Z2034,(R Z5396 u86 86),Z2034,Z2034⟩,⟨(R u113 Z2947 113),Z6254,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z591,Z4172,Z7186,Z591⟩,⟨Z1407,(R (R Z5053 u48 48) u76 76),(R Z7765 u110 110),Z1407⟩,⟨Z2240,(R (R Z5659 u48 48) u96 96),Z2240,Z2240⟩,⟨Z3201,(R Z6544 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z764 15),(R Z4498 u48 48),(R Z7289 u110 110),(R u15 Z764 15)⟩,⟨(R Z1549 u96 96),(R Z5179 u48 48),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2525 113),(R Z5816 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z6682,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z163,Z3665,Z6837,Z163⟩,⟨(R Z1154 u24 24),(R (R Z4795 u48 48) u86 86),Z7463,(R Z1154 u24 24)⟩,⟨Z1896,(R Z5315 u86 86),Z1896,Z1896⟩,⟨Z2782,Z6140,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z420 1),(R Z3931 u96 96),Z7112,(R u1 Z420 1)⟩,⟨Z1325,(R (R Z4975 u48 48) u76 76),Z7688,Z1325⟩,⟨Z2109,(R Z5429 u124 124),Z2109,Z2109⟩,⟨(R (R Z3012 u106 106) u124 124),Z6311,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z669,(R Z4262 u86 86),(R Z7220 u104 104),Z669⟩,⟨Z1452,(R Z5078 u86 86),(R Z7801 u104 104),Z1452⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5723 u96 96) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3233 63),Z6580,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z875,(R (R Z4548 u96 96) u124 124),Z7334,Z875⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5202 u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5855 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z6736,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R Z6744 u110 110),(R u1 Z5 1)⟩,⟨Z887,(R Z4574 u48 48),Z7341,Z887⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5211 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z5860 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3689,Z6842,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R Z4824 u124 124),(R Z7473 u104 104),(R u88 Z1162 88)⟩,⟨Z1905,(R Z5328 u86 86),Z1905,Z1905⟩,⟨Z2800,Z6147,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z440 65),(R Z4008 u96 96),Z7118,(R u65 Z440 65)⟩,⟨Z1331,(R Z4981 u76 76),Z7695,Z1331⟩,⟨(R Z2130 u106 106),(R Z5484 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6330,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4280 u86 86),Z7228,(R Z693 u6 6)⟩,⟨Z1478,(R Z5085 u86 86),Z7810,Z1478⟩,⟨Z2316,(R (R Z5730 u96 96) u124 124),Z2316,Z2316⟩,⟨(R u63 Z3239 63),Z6595,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z6763,(R u65 Z30 65)⟩,⟨Z943,(R Z4636 u48 48),(R Z7363 u104 104),Z943⟩,⟨Z1787,(R (R Z5247 u84 84) u96 96),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5931,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R Z6870 u110 110),(R u65 Z237 65)⟩,⟨Z1259,Z4893,Z7596,Z1259⟩,⟨Z1935,(R (R Z5352 u86 86) u96 96),Z1935,Z1935⟩,⟨(R u127 Z2849 127),Z6182,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z502,(R Z4074 u76 76),Z7144,Z502⟩,⟨Z1370,(R Z5012 u76 76),Z7726,Z1370⟩,⟨(R u42 Z2148 42),(R Z5557 u124 124),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R Z3095 u52 52),Z6454,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4354 u48 48),Z7247,(R u15 Z730 15)⟩,⟨Z1502,(R Z5134 u48 48),(R Z7839 u110 110),Z1502⟩,⟨Z2357,(R Z5764 u48 48),Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R Z6631 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3585,(R Z6786 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1025,(R Z4720 u48 48),Z7413,Z1025⟩,⟨Z1818,(R (R Z5267 u84 84) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R Z6002 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3830,(R Z7049 u110 110),Z300⟩,⟨Z1292,(R (R Z4919 u76 76) u124 124),Z7644,Z1292⟩,⟨Z2015,(R (R Z5378 u48 48) u86 86),Z2015,Z2015⟩,⟨(R u88 Z2900 88),(R Z6218 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4122 u84 84),(R Z7169 u110 110),(R Z562 u76 76)⟩,⟨Z1396,(R Z5033 u76 76),(R (R Z7750 u104 104) u110 110),Z1396⟩,⟨Z2218,(R Z5600 u96 96),Z2218,Z2218⟩,⟨Z3177,(R Z6520 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R Z4454 u48 48),(R Z7272 u104 104),(R u79 Z750 79)⟩,⟨Z1519,Z5159,Z1519,Z1519⟩,⟨(R (R Z2501 u104 104) u110 110),Z5795,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3319,(R Z6659 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z6824,(R u65 Z128 65)⟩,⟨Z1081,Z4762,(R Z7440 u110 110),Z1081⟩,⟨(R u116 Z1854 116),(R Z5302 u84 84),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2768,Z6118,Z2768,Z2768⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3879,(R Z7075 u104 104),(R (R Z376 u6 6) u24 24)⟩,⟨Z1308,(R (R Z4939 u76 76) u86 86),(R Z7671 u104 104),Z1308⟩,⟨Z2043,(R (R Z5408 u48 48) u86 86),Z2043,Z2043⟩,⟨(R u113 Z2958 113),(R Z6267 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4186,Z7192,(R u15 Z634 15)⟩,⟨Z1412,(R (R Z5062 u84 84) u96 96),(R (R Z7778 u104 104) u110 110),Z1412⟩,⟨Z2250,Z5679,Z2250,Z2250⟩,⟨Z3214,Z6551,Z3214,Z3214⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4512,Z7297,(R (R Z810 u76 76) u96 96)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5187 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z5827,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R Z6694 u110 110),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z6749,(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4600,Z7345,(R (R Z913 u84 84) u86 86)⟩,⟨(R u42 Z1723 42),(R (R Z5224 u84 84) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z5864 u48 48) u124 124),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3696,Z6847,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z4855 u48 48) u96 96),Z7567,(R u88 Z1218 88)⟩,⟨Z1918,(R Z5332 u86 86),Z1918,Z1918⟩,⟨(R Z2804 u86 86),Z6152,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4036 u48 48),Z7122,(R u65 Z449 65)⟩,⟨Z1335,(R (R Z4989 u76 76) u124 124),Z7703,Z1335⟩,⟨Z2135,Z5520,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6336 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4298 u48 48) u86 86),Z7232,(R Z697 u6 6)⟩,⟨Z1482,Z5102,(R Z7821 u104 104),Z1482⟩,⟨Z2339,(R Z5742 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z6604 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z6770,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4678 u48 48),(R Z7377 u104 104),(R Z964 u84 84)⟩,⟨Z1796,(R (R Z5254 u48 48) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2634 113),Z5947,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3765,Z6877,(R u70 Z277 70)⟩,⟨Z1264,(R Z4898 u48 48),(R Z7616 u104 104),Z1264⟩,⟨Z1956,(R Z5360 u86 86),Z1956,Z1956⟩,⟨Z2862,Z6191,Z2862,Z2862⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4086 u76 76),(R Z7152 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1377,(R (R Z5019 u76 76) u124 124),(R Z7734 u104 104),Z1377⟩,⟨(R u42 Z2152 42),(R Z5562 u48 48),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3127 63),(R Z6478 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4368,Z7251,(R u15 Z735 15)⟩,⟨Z1506,(R Z5139 u96 96),Z1506,Z1506⟩,⟨(R u42 Z2367 42),(R Z5779 u48 48),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3265 63),(R Z6636 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z6791,Z88⟩,⟨Z1044,(R Z4732 u124 124),Z7424,Z1044⟩,⟨Z1823,(R (R Z5275 u84 84) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2731 113),Z6010,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,Z7055,(R u79 Z328 79)⟩,⟨Z1296,(R (R Z4924 u76 76) u84 84),(R Z7648 u110 110),Z1296⟩,⟨(R Z2024 u104 104),(R Z5384 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),Z6227,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z581,Z4142,Z7176,Z581⟩,⟨Z1400,(R (R Z5043 u48 48) u76 76),(R Z7755 u110 110),Z1400⟩,⟨Z2225,(R Z5628 u48 48),Z2225,Z2225⟩,⟨Z3194,Z6535,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z754 79),(R Z4470 u96 96),(R Z7277 u104 104),(R u79 Z754 79)⟩,⟨Z1525,Z5164,Z1525,Z1525⟩,⟨(R u49 Z2509 49),Z5806,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6668,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z6829,Z141⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z4780 u48 48) u84 84),Z7448,(R (R Z1097 u6 6) u24 24)⟩,⟨(R u116 Z1864 116),(R (R Z5307 u48 48) u84 84),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2774,Z6128,Z2774,Z2774⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3883,Z7097,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1317,(R (R (R Z4948 u48 48) u76 76) u86 86),Z7677,Z1317⟩,⟨(R Z2052 u48 48),(R (R (R Z5413 u48 48) u86 86) u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u42 Z2977 42),(R Z6278 u110 110),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4212 u84 84) u96 96),Z7197,(R u79 Z647 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5070 u84 84),(R Z7787 u110 110),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u42 Z2257 42),(R Z5712 u96 96),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3224 u110 110),(R Z6556 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4530 u96 96),Z7302,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5194 u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z5832 u48 48),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R Z6699 u110 110),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z6754,(R u65 Z22 65)⟩,⟨Z922,(R Z4608 u48 48),Z7351,Z922⟩,⟨(R Z1759 u106 106),(R Z5234 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2575 113),(R (R Z5869 u48 48) u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3716,Z6855,(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4870,(R Z7574 u110 110),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1923,(R (R Z5338 u86 86) u124 124),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6162,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z459,(R Z4050 u76 76),Z7127,Z459⟩,⟨Z1340,(R (R Z5002 u76 76) u96 96),(R Z7713 u104 104),Z1340⟩,⟨(R u42 Z2140 42),(R Z5534 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3061 127),Z6420,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4310 u86 86),Z7237,(R u70 Z708 70)⟩,⟨Z1493,(R Z5113 u124 124),(R Z7826 u104 104),Z1493⟩,⟨(R Z2343 u110 110),(R (R Z5749 u48 48) u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3252 127),(R Z6615 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z6777,(R u1 Z44 1)⟩,⟨Z969,(R Z4694 u48 48),Z7386,Z969⟩,⟨Z1800,(R (R Z5258 u84 84) u96 96),Z1800,Z1800⟩,⟨(R u116 Z2685 116),Z5964,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u70 Z288 70),Z3813,Z7038,(R u70 Z288 70)⟩,⟨Z1283,(R (R Z4905 u76 76) u86 86),Z7632,Z1283⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5365 u86 86) u96 96),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2883 u24 24),Z6199,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4098 u76 76),(R Z7157 u104 104),(R u15 Z518 15)⟩,⟨Z1387,(R Z5024 u76 76),Z7740,Z1387⟩,⟨(R u42 Z2156 42),(R (R Z5582 u48 48) u124 124),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3152 127),Z6495,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4416 u124 124),Z7256,(R u79 Z742 79)⟩,⟨Z1511,(R (R Z5146 u96 96) u124 124),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5784 u48 48) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6647 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z6816,(R u1 Z92 1)⟩,⟨Z1063,(R Z4743 u76 76),Z7429,Z1063⟩,⟨Z1831,(R Z5282 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2739 113),Z6022,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R Z7061 u104 104),(R u79 Z340 79)⟩,⟨Z1300,(R (R Z4929 u76 76) u84 84),Z7655,Z1300⟩,⟨Z2029,(R (R Z5393 u48 48) u86 86),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6242,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z588,Z4158,Z7180,Z588⟩,⟨Z1404,(R (R Z5047 u48 48) u76 76),Z7761,Z1404⟩,⟨Z2236,(R Z5654 u96 96),Z2236,Z2236⟩,⟨Z3198,Z6540,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z760 15),Z4484,(R Z7283 u110 110),(R u15 Z760 15)⟩,⟨Z1545,Z5169,Z1545,Z1545⟩,⟨(R u49 Z2515 49),(R Z5811 u48 48),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R Z6674 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3651,Z6833,Z160⟩,⟨Z1141,(R (R Z4788 u86 86) u96 96),(R Z7454 u104 104),Z1141⟩,⟨Z1892,(R Z5311 u84 84),Z1892,Z1892⟩,⟨Z2778,Z6135,Z2778,Z2778⟩⟩,⟨⟨Z406,Z3903,Z7108,Z406⟩,⟨Z1322,(R (R Z4955 u76 76) u96 96),(R Z7683 u110 110),Z1322⟩,⟨Z2083,(R (R Z5417 u86 86) u124 124),Z2083,Z2083⟩,⟨Z2987,Z6291,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z658 79),(R Z4250 u84 84),Z7215,(R u79 Z658 79)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5075 u86 86),(R Z7797 u104 104),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5719 u96 96),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3228 u110 110),Z6567,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4540 u48 48) u96 96),Z7331,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1629,(R (R Z5198 u84 84) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2538 113),(R Z5837 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z6712,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,Z6758,(R u65 Z26 65)⟩,⟨Z935,Z4620,Z7356,Z935⟩,⟨(R Z1763 u106 106),(R Z5238 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2607 49),Z5903,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,(R Z6864 u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1236,Z4878,Z7587,Z1236⟩,⟨Z1927,(R Z5343 u86 86),Z1927,Z1927⟩,⟨(R u127 Z2840 127),Z6168,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4060 u76 76) u86 86),(R Z7133 u110 110),(R u42 Z475 42)⟩,⟨Z1356,(R (R (R Z5008 u48 48) u76 76) u96 96),Z7718,Z1356⟩,⟨(R u42 Z2144 42),(R Z5547 u48 48),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3087,(R Z6434 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R Z720 u110 110),(R Z4328 u96 96),(R Z7241 u104 104),(R Z720 u110 110)⟩,⟨Z1497,(R Z5127 u96 96),(R Z7833 u110 110),Z1497⟩,⟨(R u42 Z2353 42),(R Z5757 u48 48),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3256 127),Z6624,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,Z6782,(R u65 Z64 65)⟩,⟨Z984,(R Z4712 u48 48),(R Z7393 u110 110),Z984⟩,⟨Z1813,(R (R Z5263 u84 84) u96 96),Z1813,Z1813⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z5986,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3826,Z7043,(R (R u70 Z296 70) u86 86)⟩,⟨Z1288,(R Z4913 u76 76),Z7638,Z1288⟩,⟨Z1989,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1989,Z1989⟩,⟨(R u88 Z2889 88),Z6211,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4108 u48 48) u76 76),Z7162,(R u79 Z551 79)⟩,⟨Z1392,(R Z5028 u76 76),Z7746,Z1392⟩,⟨Z2197,(R Z5587 u96 96),Z2197,Z2197⟩,⟨(R u127 Z3163 127),Z6512,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4428 u96 96),(R Z7265 u104 104),(R u79 Z746 79)⟩,⟨Z1515,Z5152,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5790,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6654,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z6820,(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),Z4756,Z7435,(R Z1071 u86 86)⟩,⟨(R u116 Z1847 116),(R (R Z5288 u48 48) u84 84),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2750,Z6103,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),Z3874,Z7067,(R u79 Z346 79)⟩,⟨Z1304,(R (R Z4934 u76 76) u84 84),Z7665,Z1304⟩,⟨Z2036,(R Z5403 u86 86),Z2036,Z2036⟩,⟨(R u113 Z2952 113),Z6255,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,(R Z4174 u48 48),Z7187,Z618⟩,⟨Z1408,(R (R Z5054 u76 76) u124 124),Z7768,Z1408⟩,⟨Z2241,(R Z5662 u96 96),Z2241,Z2241⟩,⟨Z3203,Z6546,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z766 15),(R Z4500 u48 48),Z7292,(R u15 Z766 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5180,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2526 113),Z5823,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6683,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3666,Z6838,Z164⟩,⟨(R u88 Z1156 88),(R Z4796 u86 86),Z7466,(R u88 Z1156 88)⟩,⟨Z1897,(R Z5317 u86 86),Z1897,Z1897⟩,⟨Z2787,(R Z6142 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z423 1),Z3955,Z7113,(R u1 Z423 1)⟩,⟨Z1326,(R Z4976 u76 76),Z7689,Z1326⟩,⟨Z2121,Z5430,Z2121,Z2121⟩,⟨(R Z3013 u124 124),Z6314,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z671,(R Z4266 u86 86),(R Z7223 u110 110),Z671⟩,⟨Z1456,(R Z5079 u86 86),(R Z7802 u104 104),Z1456⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5724 u96 96),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3234 63),Z6583,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z876,(R Z4550 u96 96),Z7335,Z876⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z5856,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z6737,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z6746,(R u1 Z7 1)⟩,⟨Z888,(R Z4582 u124 124),Z7342,Z888⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5212 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5861,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3690,Z6843,(R Z189 u76 76)⟩,⟨Z1168,(R Z4838 u96 96),(R Z7479 u110 110),Z1168⟩,⟨Z1906,(R (R Z5329 u86 86) u96 96),Z1906,Z1906⟩,⟨(R Z2801 u86 86),Z6148,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z441 65),Z4014,Z7119,(R u65 Z441 65)⟩,⟨Z1332,(R Z4982 u76 76),Z7696,Z1332⟩,⟨(R Z2131 u106 106),(R Z5499 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6331,Z3018,Z3018⟩⟩,⟨⟨Z694,(R Z4282 u86 86),Z7229,Z694⟩,⟨Z1479,(R (R Z5086 u86 86) u124 124),(R Z7813 u110 110),Z1479⟩,⟨Z2318,(R Z5731 u96 96),Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6599,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z6764,(R u65 Z31 65)⟩,⟨Z960,(R Z4642 u124 124),Z7368,Z960⟩,⟨Z1788,(R Z5248 u84 84),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5935,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,Z6872,(R u65 Z238 65)⟩,⟨Z1260,(R Z4894 u48 48),Z7604,Z1260⟩,⟨Z1936,(R Z5353 u86 86),Z1936,Z1936⟩,⟨(R u127 Z2850 127),Z6184,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4078 u76 76) u96 96),Z7146,(R Z506 u76 76)⟩,⟨Z1371,(R Z5013 u76 76),(R Z7728 u110 110),Z1371⟩,⟨(R u42 Z2149 42),Z5558,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z3096 u52 52),Z6470,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4356 u48 48),Z7248,(R u15 Z731 15)⟩,⟨Z1503,Z5135,(R Z7844 u110 110),Z1503⟩,⟨Z2358,(R Z5766 u124 124),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z6632 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z6787,(R u65 Z69 65)⟩,⟨Z1026,(R Z4724 u124 124),(R Z7416 u104 104),Z1026⟩,⟨Z1819,(R Z5268 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2707 49),(R Z6003 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,Z7051,(R u15 Z308 15)⟩,⟨Z1293,(R Z4920 u76 76),(R Z7645 u104 104),Z1293⟩,⟨Z2016,(R Z5379 u86 86),Z2016,Z2016⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6219 u110 110),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z573,(R Z4126 u86 86),Z7172,Z573⟩,⟨Z1397,(R (R Z5034 u76 76) u124 124),(R Z7752 u104 104),Z1397⟩,⟨Z2219,(R (R Z5604 u48 48) u96 96),Z2219,Z2219⟩,⟨Z3186,Z6531,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z751 79),(R Z4456 u48 48),(R Z7273 u104 104),(R u79 Z751 79)⟩,⟨Z1520,(R Z5161 u48 48),Z1520,Z1520⟩,⟨(R (R Z2502 u104 104) u110 110),Z5802,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3320,(R Z6660 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z6825 u110 110),(R u65 Z129 65)⟩,⟨Z1083,Z4767,Z7442,Z1083⟩,⟨(R u116 Z1858 116),(R (R Z5303 u48 48) u84 84),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2769,Z6122,Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3880,Z7081,(R (R Z377 u6 6) u24 24)⟩,⟨Z1314,(R (R (R Z4941 u76 76) u86 86) u96 96),(R Z7672 u104 104),Z1314⟩,⟨Z2046,(R Z5409 u86 86),Z2046,Z2046⟩,⟨Z2961,Z6270,Z2961,Z2961⟩⟩,⟨⟨Z643,Z4188,Z7193,Z643⟩,⟨Z1413,(R Z5064 u84 84),(R Z7780 u104 104),Z1413⟩,⟨Z2251,(R Z5683 u48 48),Z2251,Z2251⟩,⟨Z3216,Z6552,Z3216,Z3216⟩⟩,⟨⟨Z811,(R Z4516 u96 96),Z7298,Z811⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5189 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5828 u48 48),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z6695 u110 110),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z6751,(R u65 Z19 65)⟩,⟨(R Z914 u84 84),Z4602,(R Z7346 u104 104),(R Z914 u84 84)⟩,⟨Z1735,(R (R Z5231 u48 48) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2572 113),(R Z5865 u48 48),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3701,(R Z6849 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4858 u96 96),Z7568,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1919,(R Z5334 u86 86),Z1919,Z1919⟩,⟨(R Z2805 u86 86),(R Z6154 u110 110),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z450 65),Z4038,Z7123,(R u65 Z450 65)⟩,⟨Z1336,(R (R Z4991 u76 76) u96 96),Z7707,Z1336⟩,⟨(R u42 Z2137 42),(R Z5521 u96 96),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3037 63),Z6342,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4300 u48 48) u86 86),Z7233,(R u70 Z702 70)⟩,⟨Z1483,Z5103,(R Z7822 u104 104),Z1483⟩,⟨Z2340,(R (R Z5743 u48 48) u96 96),Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z6608,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,Z6771,(R u1 Z38 1)⟩,⟨(R Z965 u84 84),(R Z4680 u48 48),(R (R Z7379 u104 104) u110 110),(R Z965 u84 84)⟩,⟨Z1797,(R Z5255 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2635 113),Z5959,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3774,(R Z6879 u110 110),(R u70 Z282 70)⟩,⟨Z1265,(R (R Z4899 u48 48) u124 124),(R Z7617 u104 104),Z1265⟩,⟨(R u70 Z1957 70),(R Z5362 u86 86),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2873,Z6193,Z2873,Z2873⟩⟩,⟨⟨(R Z510 u106 106),(R Z4088 u76 76),(R Z7153 u104 104),(R Z510 u106 106)⟩,⟨Z1381,(R Z5020 u76 76),Z7736,Z1381⟩,⟨(R u42 Z2153 42),(R Z5564 u124 124),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3128 63),(R Z6480 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4370,Z7252,(R u15 Z737 15)⟩,⟨Z1508,(R Z5140 u96 96),Z1508,Z1508⟩,⟨Z2368,(R Z5781 u124 124),Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R (R Z6639 u104 104) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,Z6792,(R u1 Z89 1)⟩,⟨Z1045,(R Z4733 u76 76),Z7425,Z1045⟩,⟨Z1825,(R Z5276 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2732 113),Z6011,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,Z7056,(R u79 Z331 79)⟩,⟨Z1297,(R (R (R Z4926 u76 76) u84 84) u96 96),Z7650,Z1297⟩,⟨(R Z2025 u104 104),(R (R Z5386 u48 48) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),Z6230,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z582,(R Z4146 u96 96),Z7177,Z582⟩,⟨Z1401,(R Z5044 u76 76),Z7757,Z1401⟩,⟨Z2229,(R Z5643 u48 48),Z2229,Z2229⟩,⟨Z3195,Z6536,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z757 79),(R Z4472 u96 96),(R Z7279 u110 110),(R u79 Z757 79)⟩,⟨Z1532,Z5166,Z1532,Z1532⟩,⟨(R u49 Z2510 49),(R Z5807 u48 48),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z6670,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z149,Z3644,Z6830,Z149⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4782 u84 84) u124 124),(R Z7449 u110 110),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z1866 u104 104),(R (R (R Z5308 u48 48) u84 84) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2775,Z6130,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z390 70),Z3884,(R Z7100 u104 104),(R u70 Z390 70)⟩,⟨Z1318,(R (R Z4949 u76 76) u86 86),(R Z7678 u110 110),Z1318⟩,⟨Z2053,(R (R Z5414 u48 48) u86 86),Z2053,Z2053⟩,⟨Z2978,(R Z6280 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z648 79),(R Z4218 u84 84),(R Z7198 u110 110),(R u79 Z648 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5071 u84 84) u124 124),Z7789,(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u42 Z2258 42),(R (R Z5715 u96 96) u124 124),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3225,Z6562,Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4532 u96 96),Z7305,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5195 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z5833 u48 48) u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z6700 u110 110),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z6755,(R u65 Z23 65)⟩,⟨Z923,Z4610,Z7353,Z923⟩,⟨(R Z1760 u106 106),(R Z5235 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2576 113),(R Z5870 u48 48),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,(R Z6856 u104 104),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4872 u48 48),Z7576,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1924,(R Z5339 u86 86),Z1924,Z1924⟩,⟨(R u63 Z2826 63),Z6163,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z462,(R Z4052 u76 76),(R Z7130 u104 104),Z462⟩,⟨Z1341,(R (R Z5003 u76 76) u96 96),(R (R Z7714 u104 104) u110 110),Z1341⟩,⟨(R u42 Z2141 42),(R (R Z5538 u48 48) u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),Z6428,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z709,Z4314,Z7238,Z709⟩,⟨Z1494,Z5114,(R (R Z7828 u104 104) u110 110),Z1494⟩,⟨(R Z2344 u110 110),(R (R Z5750 u96 96) u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3253 127),(R Z6616 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,Z6778,(R u1 Z45 1)⟩,⟨Z972,(R Z4696 u48 48),Z7387,Z972⟩,⟨Z1808,(R (R Z5259 u84 84) u96 96),Z1808,Z1808⟩,⟨(R (R u116 Z2694 116) u124 124),Z5966,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u70 Z291 70),Z3816,Z7040,(R u70 Z291 70)⟩,⟨Z1285,(R Z4909 u76 76),Z7633,Z1285⟩,⟨Z1977,(R (R Z5367 u86 86) u96 96),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u52 52),Z6204,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4100 u76 76),Z7158,(R u15 Z519 15)⟩,⟨Z1388,(R (R Z5025 u48 48) u76 76),(R Z7741 u104 104),Z1388⟩,⟨(R u42 Z2159 42),(R Z5583 u48 48),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3153 127),Z6496,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4419,(R Z7258 u104 104),(R u79 Z743 79)⟩,⟨Z1512,(R Z5147 u96 96),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5785 u48 48),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6648 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z6817,(R u1 Z104 1)⟩,⟨Z1064,(R Z4745 u76 76),(R Z7430 u110 110),Z1064⟩,⟨Z1833,(R (R Z5283 u84 84) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2743 113),Z6023,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,Z7062,(R u79 Z341 79)⟩,⟨Z1301,(R (R Z4931 u76 76) u84 84),Z7658,Z1301⟩,⟨Z2031,(R Z5394 u86 86),Z2031,Z2031⟩,⟨(R u113 Z2943 113),Z6246,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z589,Z4160,(R Z7181 u104 104),Z589⟩,⟨Z1405,(R (R Z5051 u48 48) u76 76),Z7762,Z1405⟩,⟨Z2237,(R Z5655 u96 96),Z2237,Z2237⟩,⟨Z3199,(R Z6541 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z761 15),Z4490,Z7285,(R u15 Z761 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5170 u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),(R (R Z5812 u48 48) u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R Z6675 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z6834,Z161⟩,⟨Z1142,(R Z4789 u86 86),Z7456,Z1142⟩,⟨Z1893,(R (R Z5312 u84 84) u124 124),Z1893,Z1893⟩,⟨Z2779,Z6136,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),Z3923,Z7109,(R u1 Z414 1)⟩,⟨Z1323,(R Z4966 u76 76),(R Z7684 u110 110),Z1323⟩,⟨(R u42 Z2084 42),Z5418,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2998,Z6307,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z659 79),(R Z4254 u86 86),Z7216,(R u79 Z659 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5076 u86 86),(R Z7798 u104 104),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5721 u48 48) u96 96),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3229 u110 110),Z6568,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4542 u96 96),Z7332,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1630 u24 24),(R (R Z5199 u84 84) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),(R Z5853 u48 48),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z6731,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3514,Z6759,(R u65 Z27 65)⟩,⟨Z938,Z4628,Z7357,Z938⟩,⟨Z1765,(R (R Z5243 u48 48) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z5907,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,(R (R Z6865 u104 104) u110 110),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1239,(R Z4879 u48 48),Z7588,Z1239⟩,⟨Z1929,(R (R Z5348 u48 48) u86 86),Z1929,Z1929⟩,⟨(R u127 Z2841 127),Z6170,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4062 u76 76),Z7135,(R u42 Z478 42)⟩,⟨Z1364,(R (R Z5009 u76 76) u96 96),(R Z7719 u110 110),Z1364⟩,⟨(R u42 Z2145 42),(R Z5549 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3092 u52 52),(R Z6436 u110 110),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z726 15),Z4334,Z7243,(R u15 Z726 15)⟩,⟨Z1499,Z5128,Z7835,Z1499⟩,⟨(R u42 Z2354 42),(R Z5759 u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3257 127),Z6626,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z6783,(R u65 Z65 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4714 u48 48) u124 124),Z7397,(R (R Z992 u24 24) u52 52)⟩,⟨Z1814,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1814,Z1814⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z5990,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3827,(R Z7046 u104 104),(R (R u70 Z297 70) u86 86)⟩,⟨Z1289,(R Z4915 u76 76),(R Z7639 u110 110),Z1289⟩,⟨Z2001,(R (R Z5372 u86 86) u96 96),Z2001,Z2001⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6212,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4116 u76 76) u124 124),(R Z7163 u110 110),(R u79 Z555 79)⟩,⟨Z1393,(R Z5030 u76 76),Z7747,Z1393⟩,⟨Z2212,(R Z5596 u124 124),Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z6514,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4436,Z7267,(R u79 Z747 79)⟩,⟨Z1516,(R Z5153 u48 48),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5791,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6655,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z6821,(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R Z4757 u96 96),Z7436,(R Z1072 u86 86)⟩,⟨Z1848,(R (R Z5290 u84 84) u124 124),Z1848,Z1848⟩,⟨Z2753,Z6106,Z2753,Z2753⟩⟩,⟨⟨Z349,Z3875,Z7070,Z349⟩,⟨Z1305,(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z7667 u104 104),Z1305⟩,⟨Z2037,(R (R Z5404 u48 48) u86 86),Z2037,Z2037⟩,⟨(R u113 Z2953 113),Z6258,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4176 u48 48),Z7189,(R u15 Z621 15)⟩,⟨Z1409,(R Z5055 u76 76),(R Z7769 u104 104),Z1409⟩,⟨Z2242,Z5671,Z2242,Z2242⟩,⟨Z3208,Z6547,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z786 79),Z4502,Z7294,(R u79 Z786 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5181 u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2527 113),(R Z5824 u48 48),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z6686,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z165,Z3670,Z6839,Z165⟩,⟨(R u88 Z1158 88),(R Z4798 u86 86),(R Z7469 u104 104),(R u88 Z1158 88)⟩,⟨Z1899,(R Z5318 u86 86),Z1899,Z1899⟩,⟨Z2790,(R Z6143 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z426 1),(R Z3959 u48 48),(R Z7114 u110 110),(R u1 Z426 1)⟩,⟨Z1327,(R (R Z4977 u76 76) u124 124),(R Z7690 u104 104),Z1327⟩,⟨Z2122,(R Z5432 u96 96),Z2122,Z2122⟩,⟨(R (R Z3014 u106 106) u124 124),Z6318,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z683,(R Z4267 u86 86),Z7225,Z683⟩,⟨Z1464,(R Z5080 u86 86),(R Z7804 u110 110),Z1464⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5726 u96 96),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3235 63),Z6584,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z877,(R Z4552 u96 96),(R Z7336 u104 104),Z877⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5205 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z5857 u48 48),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z6738,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37079 ok37079)
