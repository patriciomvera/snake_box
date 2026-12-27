import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 81367887331348) (lf 57349)) (node (lf 30239724216359) (lf 112162668757016) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 927853685504589876) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 1004418175557320724) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812045835) (lf 113263389466702) (lf 101160975794218) (lf 1812045835)) (node (lf 31339638579221) (lf 8855220867485170778140) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 1135017069743407162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 122607492825138) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496389) (lf 7895990169053459496976) (lf 891813885987291192) (lf 15944596496389)) (node (lf 94905178124558541550665754) (lf 1080959575597105192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 981902379933450326) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 122610311200856) (lf 3195157) (lf 3195157))) (node (node (lf 51131384569877) (lf 8855419019271705673744) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 1117015860944044072) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441399517284) (lf 12818571352) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178821) (lf 1044909888126124040) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3219847) (lf 891794094777925652) (lf 1204363)) (node (lf 57728185999369) (lf 119860189937688) (lf 57728185999369) (lf 57728185999369)) (node (lf 1802388) (lf 9150566944242804670516) (lf 1802388) (lf 1802388)) (node (lf 113643749955258445145505848) (lf 105014501015590) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 79167521751056) (lf 945866977925742634) (lf 1171471)) (node (lf 31339772796967) (lf 918836589034422300) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305037) (lf 9298276008120105762874) (lf 15101305037) (lf 15101305037)) (node (lf 1958111) (lf 12818350140) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 9150395787665754980368) (lf 101162855268408) (lf 1237015)) (node (lf 11658630518499585720348) (lf 1080963973643681832) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7986798663) (lf 981897982155374670) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 127558315049064) (lf 3440927) (lf 3440927))) (node (node (lf 270359) (lf 1008892084880637976) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 9150449847353957941294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 1004411577682149384) (lf 16040943791) (lf 16040943791)) (node (lf 3178833) (lf 4563746828) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 13690495000) (lf 1044916484659019796) (lf 2617319431)) (node (lf 16040452263) (lf 1117005965339246616) (lf 16040452263) (lf 16040452263)) (node (lf 999917328870719638) (lf 8265006136212335362102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 122607894986794) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892968591) (lf 6420169578360718196752) (lf 8117396152626348228658) (lf 13892968591)) (node (lf 31339772813353) (lf 927851484870721564) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 7896134310629814681664) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 122609103093828) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759285257) (lf 8264979093723850162192) (lf 127551134302268) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 1080969471201902632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 1135030265090900064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 8560036922513145774088) (lf 3440943) (lf 3440943))) (node (node (lf 1826971) (lf 136347495235608) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 122607894986764) (lf 1990771) (lf 1990771)) (node (lf 3293529) (lf 101159633616908) (lf 3293529) (lf 3293529)))) (node (node (node (lf 22541666164743) (lf 113262784528424) (lf 1044926379994873894) (lf 22541666164743)) (node (lf 92487031319405306755432466) (lf 819740897712603164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398212635) (lf 8265123229802647207990) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 7785406506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422773267) (lf 837748699420753936) (lf 1044932977064869938) (lf 3422773267)) (node (lf 66524816023593) (lf 8265069172313467502620) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 9150666030031676768320) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 122608834773062) (lf 3293443) (lf 3293443))) (node (node (lf 10537361547) (lf 1080973871396290576) (lf 120954064437336) (lf 10537361547)) (node (lf 1459221259480481796) (lf 136353133035560) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621449416) (lf 9150666037728258162766) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359035) (lf 828737102790721544) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 927840484519739416) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 9297996781644673400884) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 14966161420) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3195235) (lf 7785185292) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548869) (lf 3178869) (lf 81371645427732) (lf 548869)) (node (lf 56628540137479) (lf 1135009369000722456) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698602707) (lf 1080976072835465268) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 1044957719029415956) (lf 2039929) (lf 2039929))) (node (node (lf 5033517067) (lf 123158994116704) (lf 101162854842410) (lf 5033517067)) (node (lf 64324987412501) (lf 918833290499489820) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 1080976073238118458) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 105015709040696) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931263069331474) (lf 9150368766067990708240) (lf 101162318069816) (lf 10182836931263069331474)) (node (lf 1126004372998078618) (lf 864790088797028392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 1135024767264325718) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 14966161496) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 9150666003643397701648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1135043453861691432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 1004384089891045384) (lf 7584211047) (lf 7584211047)) (node (lf 3293509) (lf 828743699054886924) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 3506557) (lf 81371645575188) (lf 1089541)) (node (lf 10920940896786378440712) (lf 138551887888408) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106587159) (lf 9150666023434607001652) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200477928) (lf 1004411579695415334) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5301723147) (lf 837748699420622864) (lf 111057922768938) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890863261) (lf 981894682815184960) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067577) (lf 122609640030268) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 900819990696345616) (lf 127550328700988) (lf 5838675991)) (node (lf 516155) (lf 112162668757032) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 1135020369486250062) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 828737101985054728) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 95660598951960) (lf 221199) (lf 221199)) (node (lf 113813212455051) (lf 1080973873409556526) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 105012488208392) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293521) (lf 7248101388) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4765048839) (lf 123158389325848) (lf 91266713206822) (lf 4765048839)) (node (lf 1974447) (lf 1117010363385823256) (lf 1974447) (lf 1974447)) (node (lf 66526963769431) (lf 112163609296950) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 14965833770) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973577) (lf 900805697044971536) (lf 891810587452342322) (lf 1140973577)) (node (lf 35737953558553) (lf 1080973872201596956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 9150512907644345892928) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 14965997636) (lf 17249018049) (lf 17249018049))) (node (node (lf 84626873552489231146975240) (lf 918839886764048400) (lf 115455969345604) (lf 84626873552489231146975240)) (node (lf 17248559289) (lf 113263120072744) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803303) (lf 8043744299713359953998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 74771354435592) (lf 3162419) (lf 3162419))) (node (node (lf 1564815) (lf 112161863352344) (lf 1564815) (lf 1564815)) (node (lf 14765629642) (lf 9150593962542034059310) (lf 14765629642) (lf 14765629642)) (node (lf 8255332435) (lf 12818350092) (lf 8255332435) (lf 8255332435)) (node (lf 3473755) (lf 101162317971468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 112163273687086) (lf 91267250290726) (lf 9740061023700435124228)) (node (lf 102816485367955) (lf 112160655343644) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357895706) (lf 9298239977124063477814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 122607492366386) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013707411) (lf 927820693310341136) (lf 990889781804892210) (lf 12013707411)) (node (lf 136901614297269) (lf 8265105201110486532124) (lf 136901614297269) (lf 136901614297269)) (node (lf 942183) (lf 117661436018774) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 122608835002438) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 963882480107700240) (lf 127551134335080) (lf 14698111123)) (node (lf 56630151012359) (lf 1080977167783411752) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315742795) (lf 9150566962934502342742) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 828737105475076104) (lf 3506491) (lf 3506491))) (node (node (lf 15100813469) (lf 1116991671687872536) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998050958) (lf 7896071253637961613364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250566708) (lf 860278798225293332) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3260777) (lf 115455969345548) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 801722103438393364) (lf 77978150488493595035746308)) (node (lf 100067236438150) (lf 963875879145439256) (lf 100067236438150) (lf 100067236438150)) (node (lf 14698569875) (lf 8265069185507607035956) (lf 14698569875) (lf 14698569875)) (node (lf 66528306077785) (lf 81371645861908) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944059559947) (lf 963883583041880142) (lf 127550328635434) (lf 15944059559947)) (node (lf 64325524299797) (lf 9297969746852769595420) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709890977997) (lf 8855364999165921312826) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 105015709204536) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626131) (lf 7084360451406527102992) (lf 909828287046959160) (lf 99516339626131)) (node (lf 68723839311931) (lf 1080962874132037672) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1135026966287581274) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 1044956066809110620) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 783712100156669976) (lf 121506840682645) (lf 121506840682645)) (node (lf 15570903238) (lf 8264961095818015064110) (lf 15570903238) (lf 15570903238)) (node (lf 7449960495) (lf 860288693024784392) (lf 7449960495) (lf 7449960495)) (node (lf 3227975) (lf 81371645247500) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 909808494495481876) (lf 1409392645)) (node (lf 1433647) (lf 123158993305624) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 900822192269770806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315186360) (lf 1044940128051331110) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731956875) (lf 927820693310210064) (lf 7248478250) (lf 9731956875)) (node (lf 135802102669479) (lf 7600923335263932383260) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 1135017070146060352) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 127558314950716) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 8043600150440423374864) (lf 108858899480636) (lf 14429642899)) (node (lf 1564859) (lf 1116994970222805032) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1117010369023246422) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 1044909887320064008) (lf 3424553) (lf 3424553))) (node (node (lf 1319067) (lf 105557411561496) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1008918478394753070) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211049) (lf 122605478772748) (lf 7584211049) (lf 7584211049)) (node (lf 3293523) (lf 97861098684428) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 109961632047132) (lf 828753595465138214) (lf 13355786375)) (node (lf 1974417) (lf 1080987063388209176) (lf 1974417) (lf 1974417)) (node (lf 1549304248956297302) (lf 1135017069474971702) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846119099) (lf 122609640030250) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715081) (lf 8043483056850111528976) (lf 1044932977064640562) (lf 10805715081)) (node (lf 66524279136281) (lf 963882480913006620) (lf 66524279136281) (lf 66524279136281)) (node (lf 8657838173) (lf 8855401031261475225664) (lf 8657838173) (lf 8657838173)) (node (lf 9482761497348356702400) (lf 12818677828) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 84628054252200188107210760) (lf 8265006115321614434320) (lf 127550597431364) (lf 84628054252200188107210760)) (node (lf 614467) (lf 131954818023464) (lf 614467) (lf 614467)) (node (lf 132506789388489) (lf 9298122896727891165262) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 74774575661064) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 1080959575597105176) (lf 2214830105) (lf 2214830105)) (node (lf 5302214671) (lf 7084369478396991160372) (lf 5302214671) (lf 5302214671)) (node (lf 16577880243) (lf 115461539381260) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 115454224334860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499205) (lf 1008913531129298998) (lf 97861098684458) (lf 110510650499205)) (node (lf 133603213598867) (lf 1008892084880736284) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 8265006138411358617658) (lf 138003542139083) (lf 138003542139083)) (node (lf 17181942010) (lf 1004418177570586674) (lf 17181942010) (lf 17181942010))) (node (node (lf 12013756563) (lf 1080943082922639376) (lf 891813885987225656) (lf 12013756563)) (node (lf 1116998273120780468) (lf 8855446047466539712540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925349) (lf 136353133691000) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 122609103437898) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 1135019265948090384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 1008923970718318632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 9150666042126304673878) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 990866690986704904) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453062800) (lf 927841584031383576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6510206993) (lf 9298023803242437673012) (lf 6510206993) (lf 6510206993)) (node (lf 7986798647) (lf 860288693830090772) (lf 7986798647) (lf 7986798647)) (node (lf 3178861) (lf 7785349132) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8560117993903508357140) (lf 1597573)) (node (lf 1035927981531652230) (lf 1135012667535654936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1802450) (lf 8855401024664405458996) (lf 1802450) (lf 1802450)) (node (lf 113643749955258445950943320) (lf 860285396503117862) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1206973497100812292) (lf 1117010368419266646) (lf 5906137130) (lf 1206973497100812292)) (node (lf 12148170901) (lf 8264961085922410414108) (lf 12148170901) (lf 12148170901)) (node (lf 16980353243) (lf 9298140900131284402234) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 105015709368376) (lf 2056383) (lf 2056383))) (node (node (lf 10537312389) (lf 7896017190651223769104) (lf 990893080339775544) (lf 10537312389)) (node (lf 35738221977629) (lf 109963377033256) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986815079) (lf 1117024662405972080) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 127556167499880) (lf 3490077) (lf 3490077))) (node (node (lf 120957017759898) (lf 109961631989784) (lf 120957017759898) (lf 120957017759898)) (node (lf 127556839325832) (lf 8264979110216524578862) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194347) (lf 74773166522376) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 91266713174028) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122437) (lf 112163273441296) (lf 1044916484390453268) (lf 1122437)) (node (lf 11142112669538808283150) (lf 963883575726948376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 9297996782744185028662) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 122606687518758) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222795) (lf 1080943082922508304) (lf 7785513002) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 8855301932278463594524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1008918479602712640) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 7785406524) (lf 8657969217) (lf 8657969217))) (node (node (lf 963870385950048390) (lf 7084387473004291375120) (lf 7248478268) (lf 963870385950048390)) (node (lf 35738222010401) (lf 927847081589604392) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908841) (lf 1117012568046501978) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 8559955857719852957704) (lf 3244331) (lf 3244331))) (node (node (lf 1826977) (lf 117653515862040) (lf 1826977) (lf 1826977)) (node (lf 8634058124478226456770) (lf 8265069182209072152622) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323242088) (lf 14965620748) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 1044932977064558604) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 828753598686363686) (lf 13355901063)) (node (lf 30240126951443) (lf 1135039055815114776) (lf 30240126951443) (lf 30240126951443)) (node (lf 1794139) (lf 1117004869988712502) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 127556167467050) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3422724115) (lf 9297861653864642740240) (lf 1044932977064706098) (lf 3422724115)) (node (lf 31339638497305) (lf 1117004868243882012) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709958095008) (lf 9298140903429819285568) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227907) (lf 7785406532) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 112163608985616) (lf 945866978328461386) (lf 3959660571)) (node (lf 1728707) (lf 117661435084840) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 9298140911126400680014) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 8117369107938839773192) (lf 3424567) (lf 3424567))) (node (node (lf 2214797329) (lf 837768490630152216) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 7084387492795500675124) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163082014898) (lf 122610311200780) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3490145) (lf 7248248844) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109960827576454) (lf 13691846851) (lf 101159096746026) (lf 109960827576454)) (node (lf 1089973376486105234) (lf 6862972507520915324956) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9224371956933029675210) (lf 112163609329722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17181941980) (lf 1044940128856637490) (lf 17181941980) (lf 17181941980))) (node (node (lf 1220629) (lf 6715398548333900709904) (lf 990893079265771576) (lf 1220629)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1008919579651211342) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 1044957723190165586) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 8855401004873196158992) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 1008926169741606952) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 9298240000213807661152) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 74774039003144) (lf 3473729) (lf 3473729))) (node (node (lf 1482885) (lf 1116992771199516696) (lf 1482885) (lf 1482885)) (node (lf 184724396556304) (lf 1008916279774150708) (lf 184724396556304) (lf 184724396556304)) (node (lf 16712130775) (lf 105013293121556) (lf 16712130775) (lf 16712130775)) (node (lf 3309933) (lf 747678906030800916) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 81368424202260) (lf 90117)) (node (lf 30239321546759) (lf 927843783054671896) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033618214931) (lf 963882482523619380) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 105013293285396) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885787659) (lf 117661435977814) (lf 990893079265738794) (lf 2885787659)) (node (lf 64325255864371) (lf 6862999529118679597084) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 927853685907243066) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 101159298105400) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 8043564121643404345360) (lf 909828284765208632) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 1116988373152940072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1089999768121016514) (lf 1008923977697722454) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227925) (lf 127558314950744) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569869) (lf 9298140877041540218896) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486173319) (lf 1135030259721961512) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868452) (lf 127558314950719) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195205) (lf 74774576201736) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3375485) (lf 81369766526996) (lf 1597579)) (node (lf 1333096278779019272) (lf 123158724870168) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1761367) (lf 8855446060660679245876) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 122606687060006) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140973575) (lf 783705503086870544) (lf 111056580591658) (lf 1140973575)) (node (lf 30239992635415) (lf 7896044218846057807900) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386013) (lf 112163609378880) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 14965833788) (lf 1958079) (lf 1958079))) (node (node (lf 1677910035) (lf 9297969740255699828752) (lf 108856349327420) (lf 1677910035)) (node (lf 11658900734477227950108) (lf 1116992771199516712) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6912794663) (lf 1008919579919646798) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 7785513055) (lf 3473695) (lf 3473695))) (node (node (lf 516129) (lf 1080949679992307736) (lf 516129) (lf 516129)) (node (lf 12175328519691862294538) (lf 112163609231406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 122604674023432) (lf 16040911055) (lf 16040911055)) (node (lf 3211601) (lf 111055640805388) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 13691805720) (lf 81371645968404) (lf 4764803079)) (node (lf 1071961176664227982) (lf 1135020364117164056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 8855301946572114755638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 12818284586) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600842263877932630150) (lf 6641530507245635469328) (lf 8560118010396182773810) (lf 7600842263877932630150)) (node (lf 31339772813337) (lf 963880281889751068) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 8043708263219759530048) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 115461539381316) (lf 17249050817) (lf 17249050817))) (node (node (lf 48929945329673) (lf 8855274904083629555728) (lf 7785513020) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 1116998268757737512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 1117024662674407536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 801715503818424328) (lf 3457327) (lf 3457327))) (node (node (lf 1237135) (lf 138546786926616) (lf 1237135) (lf 1237135)) (node (lf 14765629642) (lf 9150548926545760272430) (lf 14765629642) (lf 14765629642)) (node (lf 7852679251) (lf 12818284556) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 891813885987192844) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541666230281) (lf 123151745089571) (lf 91266713354278) (lf 22541666230281)) (node (lf 102816619602099) (lf 837755296490520604) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961290) (lf 9150593966940080570422) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 14966226986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 864770297587630096) (lf 97863783350322) (lf 5570453523)) (node (lf 66524816023577) (lf 8855364982673246896156) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 9298239982621621616704) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1004423676470984774) (lf 3318163) (lf 3318163))) (node (node (lf 12550643867) (lf 1117002668415320080) (lf 127550597431384) (lf 12550643867)) (node (lf 1459221259480481796) (lf 138552156323880) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 9298239990318203011150) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 828737104132898824) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 963869282075574296) (lf 6510092321) (lf 6510092321)) (node (lf 131405532684431) (lf 900825490670485556) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681396) (lf 12818743308) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3309923) (lf 108857557303308) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 90119) (lf 3195253) (lf 6789203541226405904404) (lf 90119)) (node (lf 88859811084653856798556166) (lf 109964048203800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309215443) (lf 1117004869854494772) (lf 16309215443) (lf 16309215443)) (node (lf 66528440393833) (lf 81371108728852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624270987) (lf 131955087138928) (lf 4563894314) (lf 13624270987)) (node (lf 33538930286613) (lf 8264952078723155656732) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 1117004870257147962) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 122607895085112) (lf 2105591) (lf 2105591))) (node (node (lf 10182836929063844724740) (lf 9297942718657935556624) (lf 101162854940728) (lf 10182836929063844724740)) (node (lf 137451705688218) (lf 109963242799144) (lf 137451705688218) (lf 137451705688218)) (node (lf 7047258181) (lf 1008926176720978010) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 12818743384) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 9298239956233342550032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 8264952088618760306734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 1004393985495842824) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 81367887151116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3539325) (lf 81371108769812) (lf 872488965)) (node (lf 1333122668064743432) (lf 113263388508184) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 65426915254343) (lf 9298239976024551850036) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410315186360) (lf 1004413778718703654) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154239495) (lf 864770297587499024) (lf 111058459639850) (lf 3154239495)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 1008916280579457088) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 6376063036) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838659591) (lf 918834389205827600) (lf 7248314428) (lf 5838659591)) (node (lf 516151) (lf 927843783054671912) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 981902380201885782) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 74770817318920) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 98959536488472) (lf 778267) (lf 778267)) (node (lf 129207314784459) (lf 1135017068938100782) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 74774576095240) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 7784972300) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597689991) (lf 131948912074776) (lf 91267250077734) (lf 9597689991)) (node (lf 16174669969) (lf 1008926169741606936) (lf 16174669969) (lf 16174669969)) (node (lf 53332287348761) (lf 963880283634581558) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 111055640977450) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140957193) (lf 918820095554453520) (lf 945853783786094642) (lf 1140957193)) (node (lf 66524816023607) (lf 1117002669220626460) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321753) (lf 9298086860234290741312) (lf 6510321753) (lf 6510321753)) (node (lf 17248952545) (lf 122610311200836) (lf 17248952545) (lf 17248952545))) (node (node (lf 84628054144109948558278664) (lf 7600923328666862616592) (lf 7248478276) (lf 84628054144109948558278664)) (node (lf 1153027620231119008) (lf 117661166649384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404873) (lf 8265105228598277226574) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227955) (lf 909801896485928968) (lf 3227955) (lf 3227955))) (node (node (lf 1826959) (lf 963865983540641816) (lf 1826959) (lf 1826959)) (node (lf 1802445) (lf 9298167915131978907694) (lf 1802445) (lf 1802445)) (node (lf 8255332403) (lf 6375899148) (lf 8255332403) (lf 8255332403)) (node (lf 3490139) (lf 101162854842380) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061028098951421958) (lf 837768491234181172) (lf 91266713583654) (lf 9740061028098951421958)) (node (lf 133603213615283) (lf 927827290380107804) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439179) (lf 900825491073138746) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 105015306387506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 963849490866176016) (lf 1044932977333436466) (lf 14161191059)) (node (lf 136902151184567) (lf 8855401011470265925660) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 119860459274330) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 1004418179181199434) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 1008918476381487120) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 1117005965339246632) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 9298140915524447191126) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 828737106011947016) (lf 3522875) (lf 3522875))) (node (node (lf 12953329809) (lf 864791188308672536) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998018190) (lf 8265006135112823734324) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 1004393986301149204) (lf 2023543) (lf 2023543)) (node (lf 3309929) (lf 120952453791756) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 801722104780570644) (lf 1106053)) (node (lf 126456052433063) (lf 1008911876090232856) (lf 126456052433063) (lf 126456052433063)) (node (lf 133605361377491) (lf 8855364995867386429492) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 122605479559188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944059559941) (lf 1008923977362178134) (lf 7248248874) (lf 15944059559941)) (node (lf 11363464596172608782356) (lf 6863008536317934354460) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 139103322218715) (lf 9298086856935755857978) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 122607895248952) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 900818891184701456) (lf 1044936275599753272) (lf 10537312403)) (node (lf 33539064504349) (lf 1135006070465789992) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908965) (lf 1080987069293920352) (lf 1908965) (lf 1908965)) (node (lf 3375389) (lf 1044957723861254236) (lf 3375389) (lf 3375389))) (node (node (lf 87971467575444) (lf 810733698323546136) (lf 87971467575444) (lf 87971467575444)) (node (lf 13490503816) (lf 8855256906177794457646) (lf 13490503816) (lf 13490503816)) (node (lf 7449927727) (lf 1004403881100640264) (lf 7449927727) (lf 7449927727)) (node (lf 3260743) (lf 828753594659684364) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 909808495837659156) (lf 4630618117)) (node (lf 25841409253391) (lf 131955086458904) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 918836590779252790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200363192) (lf 105014501408806) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 9731956871) (lf 963849490866044944) (lf 7785349162) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 7896071240443822080028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053652125) (lf 927853686309896256) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 12818677820) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 8855256889685120040976) (lf 111056580591676) (lf 12282159239)) (node (lf 1564855) (lf 1135009369000722472) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1135024767532761174) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 74774038544392) (lf 3457321) (lf 3457321))) (node (node (lf 1319063) (lf 13422100504) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1080976072432812078) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186217) (lf 105014500835340) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342675) (lf 945853783786012684) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 109961632309276) (lf 828753596807315494) (lf 11208351879)) (node (lf 131954281660560) (lf 1117015860944044056) (lf 131954281660560) (lf 131954281660560)) (node (lf 1549291054346977304) (lf 963882482657837110) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9298289549712696230074) (lf 12818513962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170760) (lf 8264843985735028801552) (lf 97863783120946) (lf 87970662170760)) (node (lf 35737953542185) (lf 981896879422521372) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321697) (lf 9150548936441364922432) (lf 6510321697) (lf 6510321697)) (node (lf 3162371) (lf 7248535620) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107194376) (lf 8855301925681393827856) (lf 127551134302276) (lf 84628054252200188107194376)) (node (lf 680003) (lf 136352864600104) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 8265123242996786741326) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424565) (lf 6789203534629336137736) (lf 3424565) (lf 3424565))) (node (node (lf 2214830097) (lf 1116988373152940056) (lf 2214830097) (lf 2214830097)) (node (lf 7449731143) (lf 900819993112264756) (lf 7449731143) (lf 7449731143)) (node (lf 16846315731) (lf 122609640030220) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 5906071564) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79174032212100) (lf 1116999922186387510) (lf 909824986230177834) (lf 79174032212100)) (node (lf 837769598330101906) (lf 1080949679992406044) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 121510733373595) (lf 8855301948771138011194) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946140) (lf 105015306551346) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14161240211) (lf 1116971880478474256) (lf 909828284765143096) (lf 14161240211)) (node (lf 136351858475188) (lf 9150593952646429409308) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 138552156946556) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 115461539430482) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 9150512881256066826256) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 1080981565829988392) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 9150593986731289870426) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 1044909887320457224) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 981884780365135896) (lf 319523) (lf 319523)) (node (lf 7583948817) (lf 112163609280564) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 1004403881905946644) (lf 7986667575) (lf 7986667575)) (node (lf 3195245) (lf 127550597431308) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 828743702544842772) (lf 1138823)) (node (lf 31338833174537) (lf 13691846680) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765670548) (lf 9150548929844295155764) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445950943288) (lf 1004400584578973734) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206980094371930122) (lf 1008926176385433690) (lf 7248314410) (lf 1206980094371930122)) (node (lf 12416622741) (lf 9297978754052024352796) (lf 12416622741) (lf 12416622741)) (node (lf 14832853149) (lf 8855446063959214129210) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 122607895412792) (lf 2023663) (lf 2023663))) (node (node (lf 12147990677) (lf 8043591143241168617488) (lf 990893080876646456) (lf 12147990677)) (node (lf 68723839311925) (lf 112162400288808) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 1135039060915486832) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 127558314983528) (lf 3522845) (lf 3522845))) (node (node (lf 120956816408724) (lf 112160655245336) (lf 120956816408724) (lf 120956816408724)) (node (lf 15570903176) (lf 9297996778346138517550) (lf 15570903176) (lf 15570903176)) (node (lf 16175194343) (lf 122604673794056) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 91267250044940) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1220741) (lf 107212852920344) (lf 81371108933652) (lf 1220741)) (node (lf 11142328850567594852366) (lf 981897974504865816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 900825490804703286) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 122607492284458) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 1116971880478343184) (lf 828760191998033970) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 9150449837458353291292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1080976073640771648) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 14966227004) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 900822189719633936) (lf 7785349180) (lf 13745439023113)) (node (lf 70922862567481) (lf 963875879145439272) (lf 70922862567481) (lf 70922862567481)) (node (lf 66528037642343) (lf 1135026966556016730) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260715) (lf 666607518889443336) (lf 3260715) (lf 3260715))) (node (node (lf 1269911) (lf 119852807553048) (lf 1269911) (lf 1269911)) (node (lf 8043708269824413548682) (lf 8855364992568851546158) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194345) (lf 105015306240012) (lf 16175194345) (lf 16175194345)) (node (lf 3490135) (lf 97863783038988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 105557411561507) (lf 91264028999718) (lf 13356032135)) (node (lf 92484965266054652776169490) (lf 1135043453861691416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133398278219) (lf 9150512902146787754038) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 12818677802) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5570207763) (lf 783705503087001616) (lf 97863783186482) (lf 5570207763)) (node (lf 66524279119913) (lf 1135019266753396764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214564941984) (lf 8855446067257749012544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3252619) (lf 14966227012) (lf 3252619) (lf 3252619))) (node (node (lf 6107144219) (lf 927851484065415184) (lf 111057922883658) (lf 6107144219)) (node (lf 178127595151426) (lf 119860458373160) (lf 178127595151426) (lf 178127595151426)) (node (lf 1080992019110461640) (lf 8855446074954330406990) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473719) (lf 8560090965708674318344) (lf 3473719) (lf 3473719))) (node (node (lf 4362346521) (lf 864790088797028376) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556239) (lf 900822192135553076) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867123) (lf 127550328922124) (lf 68727597867123) (lf 68727597867123)) (node (lf 3514795) (lf 7785119756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960827576452) (lf 117661167542358) (lf 101159633616938) (lf 109960827576452)) (node (lf 1089973376620322962) (lf 900815593455075356) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191345281055680184474) (lf 927851486883987514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 1044957721042681906) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 900815592649768976) (lf 1044936275599523896) (lf 15944596496403)) (node (lf 33539064487979) (lf 837765192095219752) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 1080977173689270350) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 122609640243282) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477261) (lf 9150548910053085855760) (lf 33537319477261) (lf 33537319477261)) (node (lf 118210990497927) (lf 1080983764853276712) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 14965833791) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 1044909887320686600) (lf 3506497) (lf 3506497))) (node (node (lf 1876149) (lf 1135007169977434136) (lf 1876149) (lf 1876149)) (node (lf 184725470298128) (lf 1080973873812209716) (lf 184725470298128) (lf 184725470298128)) (node (lf 16712130743) (lf 122605479165972) (lf 16712130743) (lf 16712130743)) (node (lf 3342701) (lf 747678907909849108) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 909808493555695636) (lf 155653)) (node (lf 56628540153895) (lf 1008908577555300376) (lf 56628540153895) (lf 56628540153895)) (node (lf 12470512451469747699730) (lf 981896881033134132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 122605479329812) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033271307) (lf 119860459233370) (lf 1044936275599491114) (lf 5033271307)) (node (lf 33538661834773) (lf 7084360458003596869660) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 963882482926272570) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 105015708975160) (lf 909407) (lf 909407))) (node (node (lf 83417800140907063963435012) (lf 8264925050528321617936) (lf 101160975892536) (lf 83417800140907063963435012)) (node (lf 104466155454618) (lf 819754091852234792) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 1080981571735781462) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 12818677848) (lf 3277077) (lf 3277077))) (node (node (lf 85837127537679366701088780) (lf 9150593946049359642640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 1117024657037197352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 105012487356424) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 81366679191564) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1044916484390223892) (lf 1597587)) (node (lf 1333122668064743462) (lf 131954818023448) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 48934106587207) (lf 9150593965840568942644) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 105014501081126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154255887) (lf 810727101253746704) (lf 990902974870536234) (lf 3154255887)) (node (lf 65424633159703) (lf 8264979100320919928860) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 927851487286640704) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 122608834625596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910023) (lf 6863008529720864587792) (lf 115454224400444) (lf 1677910023)) (node (lf 1564735) (lf 1135007169977434152) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1080977173957705806) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 14966227052) (lf 3490079) (lf 3490079))) (node (node (lf 778273) (lf 1116978477548142616) (lf 778273) (lf 778273)) (node (lf 120410416455883) (lf 963880283097710638) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 1044909887320743944) (lf 16040911023) (lf 16040911023)) (node (lf 3244369) (lf 5905924108) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 113262784528408) (lf 828753594659717158) (lf 2617368583)) (node (lf 1581231) (lf 1008923970718318616) (lf 1581231) (lf 1581231)) (node (lf 1108007568553853078) (lf 9150449851752004452406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 14965768234) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 6862891436130552741904) (lf 828760195756130354) (lf 1187857)) (node (lf 66524279136309) (lf 981894680399265820) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 8265069192104676802624) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 122609640030276) (lf 17249018097) (lf 17249018097))) (node (node (lf 48932092846101) (lf 9297996761853464100880) (lf 108857557303364) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 1135012667535654952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 1135039061183922288) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506479) (lf 828737101985300488) (lf 3506479) (lf 3506479))) (node (node (lf 1564823) (lf 864786790262095896) (lf 1564823) (lf 1564823)) (node (lf 14765629642) (lf 8265123225404600696878) (lf 14765629642) (lf 14765629642)) (node (lf 7852679219) (lf 6375833612) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 101160975794188) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79790579942186610048679940) (lf 131948911853603) (lf 91267250225190) (lf 79790579942186610048679940)) (node (lf 100617462112403) (lf 864776894657396764) (lf 100617462112403) (lf 100617462112403)) (node (lf 104575551798932480008470554) (lf 9298167919530025418806) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68726792364093) (lf 1004403883919212594) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 109960826781712) (lf 97864320221234) (lf 10134659219)) (node (lf 66524279021593) (lf 9150512887853136592924) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 9298276011418640646208) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 122608834936902) (lf 3326211) (lf 3326211))) (node (node (lf 14698127515) (lf 1135017066924834832) (lf 7785513048) (lf 14698127515)) (node (lf 1630279) (lf 981897974504865832) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 8265123247394833252438) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 8117396129536604045320) (lf 3440955) (lf 3440955))) (node (node (lf 10805813393) (lf 1008905279020367896) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 918839889179967540) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724918087124272316468) (lf 7785406476) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3178857) (lf 111056580591628) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155655) (lf 3228021) (lf 801722101559345172) (lf 155655)) (node (lf 88859811120682653817520134) (lf 112163071459352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 1135019268364009524) (lf 14430134419) (lf 14430134419)) (node (lf 70926621122665) (lf 81371108990996) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624369291) (lf 136353133650040) (lf 111055640952874) (lf 13624369291)) (node (lf 64325524332597) (lf 8855247889082935050268) (lf 64325524332597) (lf 64325524332597)) (node (lf 1567320846287716380) (lf 1135019268766662714) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 1004411580903374904) (lf 2105583) (lf 2105583))) (node (node (lf 10182836931262867980292) (lf 6715425569931664982032) (lf 891813888537444408) (lf 10182836931262867980292)) (node (lf 35738222026805) (lf 112162266054696) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 1080983770759037018) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 7785406552) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736230924) (lf 9298275985030361579536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 8855247898978539700270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 105012487602184) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 81369766199308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 81371645640724) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 117661435084824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106488855) (lf 9298276004821570879540) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200477880) (lf 122606687289382) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5301723143) (lf 109960826650640) (lf 120952453791786) (lf 5301723143)) (node (lf 101717107957911) (lf 900825489059872796) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353229) (lf 1080973874617516096) (lf 16980353229) (lf 16980353229)) (node (lf 8658067553) (lf 14965997628) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 7600878292670588829712) (lf 7785185340) (lf 5838921751)) (node (lf 516143) (lf 1008908577555300392) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1008923977966157910) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 74771354189832) (lf 3309863) (lf 3309863))) (node (node (lf 188431) (lf 100059182333976) (lf 188431) (lf 188431)) (node (lf 120410282221707) (lf 927853685101936686) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856946281) (lf 122604674252808) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227987) (lf 828760191729549324) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10134560903) (lf 131954482479128) (lf 801731997163995174) (lf 10134560903)) (node (lf 1581201) (lf 1117012562409111576) (lf 1581201) (lf 1581201)) (node (lf 66526426882073) (lf 1008916279908368438) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 111057050353706) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 7600761199080276983824) (lf 97862440943666) (lf 10035172900632860393480)) (node (lf 31339772715033) (lf 1135017067730141212) (lf 31339772715033) (lf 31339772715033)) (node (lf 70925010313305) (lf 8043744292016778559552) (lf 70925010313305) (lf 70925010313305)) (node (lf 17248952513) (lf 127550328922180) (lf 17248952513) (lf 17248952513))) (node (node (lf 84628054252200188107210772) (lf 7896071233846752313360) (lf 7785349188) (lf 84628054252200188107210772)) (node (lf 565315) (lf 119860189937704) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 8855401038958056620110) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277107) (lf 1044909887320309768) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627507527822) (lf 981880382318559256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 9150666020136072118318) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 14965833740) (lf 7718199347) (lf 7718199347)) (node (lf 3539291) (lf 4563894284) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740061028098951421956) (lf 1116999922052169780) (lf 91267250618406) (lf 9740061028098951421956)) (node (lf 133602810945683) (lf 963856087935942684) (lf 133602810945683) (lf 133602810945683)) (node (lf 138003542139091) (lf 918839889582620730) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 122607492431922) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 981863889644093456) (lf 97864320385074) (lf 12013723795)) (node (lf 136902151184565) (lf 9298122869240100470812) (lf 136902151184565) (lf 136902151184565)) (node (lf 106994141370981130044981282) (lf 123158994157664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 122609103208522) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 1080976070419546128) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 1135020364117164072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 8855446079352376918102) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 74771354583048) (lf 3178813) (lf 3178813))) (node (node (lf 15100813457) (lf 109963377033240) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 8855301945472603127860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 122605478952980) (lf 8121147479) (lf 8121147479)) (node (lf 3342697) (lf 127550328864780) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 828743699323617300) (lf 1138821)) (node (lf 126455515504774) (lf 1080969471201902616) (lf 126455515504774) (lf 126455515504774)) (node (lf 8929206034056095482002) (lf 9150512901047276126260) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305946681) (lf 105014500868134) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887580933094851559428) (lf 1080981571400237142) (lf 7785119786) (lf 9887580933094851559428)) (node (lf 12416622771) (lf 900819991501651996) (lf 12416622771) (lf 12416622771)) (node (lf 123709890977949) (lf 8265123232001670463546) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 1044936275599810616) (lf 2056431) (lf 2056431))) (node (node (lf 12147925139) (lf 918833289694183440) (lf 101162318233656) (lf 12147925139)) (node (lf 68723570860085) (lf 837769590141796392) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1117015866312949856) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 122610311331932) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 837755296490422296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127556839325832) (lf 7084387489496965791790) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 74771019038728) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 91263491948556) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 945837292856688660) (lf 4630683653)) (node (lf 61026049810471) (lf 136353133035544) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 8855274924974350483510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 122606687453222) (lf 2056315) (lf 2056315))) (node (node (lf 11745239183) (lf 981863889643962384) (lf 127550597431338) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 8043645193033766928412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9298167940976811278492) (lf 963882483328925760) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034753) (lf 14966161468) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 9150404794865009737744) (lf 120952453791804) (lf 14429642887)) (node (lf 1564847) (lf 109964048203816) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1008926176989413466) (lf 15503777959) (lf 15503777959)) (node (lf 3506473) (lf 74774575415304) (lf 3506473) (lf 3506473))) (node (node (lf 1319055) (lf 13690535960) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 1117004869451841582) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584194665) (lf 122606686879756) (lf 7584194665) (lf 7584194665)) (node (lf 3359063) (lf 97862440861708) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 112163273539612) (lf 8560118003799113007142) (lf 13355835527)) (node (lf 1466419) (lf 1135030259721961496) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510616) (lf 1008918478931623990) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 14965997610) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 8855139796094808195088) (lf 97864319991858) (lf 1204243)) (node (lf 35737953542169) (lf 1008918477186793500) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095537184) (lf 8265123235300205346880) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 14966161476) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 9150449830861283524624) (lf 7785513028) (lf 1269787)) (node (lf 1630403) (lf 138551887888424) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 8855419053356566134862) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 801715504489578504) (lf 3359031) (lf 3359031))) (node (node (lf 4362346525) (lf 1135002771930857496) (lf 4362346525) (lf 4362346525)) (node (lf 5302181903) (lf 8264961099116549947444) (lf 5302181903) (lf 5302181903)) (node (lf 16846315699) (lf 12818513932) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 120952453562380) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900799099506311300) (lf 112163273834560) (lf 97862440861738) (lf 900799099506311300)) (node (lf 1089973376620331187) (lf 1116978477548240924) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 138003407855819) (lf 9150449853951027707962) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946140) (lf 122607492595762) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14161436819) (lf 1134986279256391696) (lf 945857082320977976) (lf 14161436819)) (node (lf 136352328261814) (lf 9298167905236374257692) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876163) (lf 963883583377424462) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 122609640079442) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 9298086833846011674640) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 1117010363385823272) (lf 127007486189767) (lf 127007486189767)) (node (lf 137454927306954) (lf 9298239996915272777818) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408193) (lf 74774038937608) (lf 3408193) (lf 3408193))) (node (node (lf 352291) (lf 1008906378532012056) (lf 352291) (lf 352291)) (node (lf 7584096273) (lf 963880283500363828) (lf 7584096273) (lf 7584096273)) (node (lf 16712130803) (lf 105013293056020) (lf 16712130803) (lf 16712130803)) (node (lf 3244397) (lf 127551134302220) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 828743703081713684) (lf 1204359)) (node (lf 57728185999399) (lf 113263120072728) (lf 57728185999399) (lf 57728185999399)) (node (lf 1720468) (lf 8265123228703135580212) (lf 1720468) (lf 1720468)) (node (lf 113643749955258445950812216) (lf 860288695038050342) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1206980094170578948) (lf 1135043453861691459) (lf 7785185322) (lf 1206980094170578948)) (node (lf 101167217918100) (lf 7084387479601361141788) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103053766861) (lf 9298167921729048674362) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023647) (lf 122607895478328) (lf 2023647) (lf 2023647))) (node (node (lf 12147925125) (lf 8264952072126085890064) (lf 1044936275868319800) (lf 12147925125)) (node (lf 68723839311901) (lf 927841584031383592) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 1135043458961997944) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 127556167565416) (lf 3359007) (lf 3359007))) (node (node (lf 120957017759892) (lf 927827290380009496) (lf 120957017759892) (lf 120957017759892)) (node (lf 1663051) (lf 918839888777314350) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 74773166587912) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 101158828195852) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 107214597963800) (lf 81371645804564) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1008919572671741976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 918839889314185270) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 101159298072618) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 1134986279256260624) (lf 828760192534904882) (lf 11745222791)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1117004870659801152) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 108858027065412) (lf 17249050873) (lf 17249050873))) (node (node (lf 48929945346069) (lf 918836588229115920) (lf 1044956066809086012) (lf 48929945346069)) (node (lf 11806208975238779568160) (lf 981890277923356712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454243881) (lf 1080987069562355808) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309867) (lf 6789149491433807593480) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 123151745089560) (lf 1269903) (lf 1269903)) (node (lf 8634004080183119200394) (lf 9150512897748741242926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952553) (lf 122607492284428) (lf 17248952553) (lf 17248952553)) (node (lf 3211609) (lf 97864319909900) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7305658333200028598407) (lf 105557613084712) (lf 91265371176998) (lf 7305658333200028598407)) (node (lf 92487031319406406334308386) (lf 783712100156768284) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 67626206978131) (lf 8265105215404137693238) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926889558077) (lf 14966161450) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3422740499) (lf 810727101253877776) (lf 97864320057394) (lf 3422740499)) (node (lf 66524279119897) (lf 7896134290838605381660) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564941984) (lf 9150593972437638709312) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260675) (lf 1004413780866187334) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 981894679593959440) (lf 111058459754570) (lf 6107389979)) (node (lf 178125514752004) (lf 123158993305640) (lf 178125514752004) (lf 178125514752004)) (node (lf 1117020816129425608) (lf 9150593980134220103758) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506487) (lf 801715507710803976) (lf 3506487) (lf 3506487))) (node (node (lf 6509830169) (lf 109963242799128) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644899552838074382) (lf 918836590645035060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329415221) (lf 127558314950668) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539297) (lf 5906137100) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 131954818023459) (lf 891813885987192874) (lf 1138699)) (node (lf 1482805) (lf 918829991964557340) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1008916280176803898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 122607492759602) (lf 1056863) (lf 1056863))) (node (node (lf 29138736029715) (lf 918829991159250960) (lf 101162318004280) (lf 29138736029715)) (node (lf 32439015923739) (lf 864786790262095912) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 1117005970708299854) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 122609640308818) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 9298122862643030704144) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007083520135) (lf 1117012562409111592) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639371844329750628) (lf 12818571332) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522881) (lf 74774039166984) (lf 3522881) (lf 3522881))) (node (node (lf 15302295684) (lf 864793387331960856) (lf 15302295684) (lf 15302295684)) (node (lf 184725470445584) (lf 1117002670831239220) (lf 184725470445584) (lf 184725470445584)) (node (lf 16577880279) (lf 1004411578487455764) (lf 16577880279) (lf 16577880279)) (node (lf 3211631) (lf 747678909252026388) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 81371108556820) (lf 286725)) (node (lf 56628003266567) (lf 1116994970222805016) (lf 56628003266567) (lf 56628003266567)) (node (lf 12470512453668770955282) (lf 1008918478797406260) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 1044940126843371540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2885804043) (lf 123158993305635) (lf 101162317971498) (lf 2885804043)) (node (lf 64325524299827) (lf 900818891990007836) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555816989) (lf 1008918479200059450) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 122607895019576) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182728842672787832836) (lf 8855220860888101011472) (lf 1044936275599589432) (lf 10182728842672787832836)) (node (lf 137451705688242) (lf 837768490630152232) (lf 137451705688242) (lf 137451705688242)) (node (lf 7315726437) (lf 1117010368754810966) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 7248535640) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 9298167898639304491024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 1135039055815114792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 122604673400840) (lf 7584211051) (lf 7584211051)) (node (lf 3260741) (lf 801722100888010764) (lf 3260741) (lf 3260741)))) (node (node (node (lf 873778601320824964) (lf 3416479) (lf 81371108704276) (lf 873778601320824964)) (node (lf 1333122667058085896) (lf 136352864600088) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 65426915254355) (lf 9298167918430513791028) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956185273) (lf 122606687125542) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301739535) (lf 819734300642705424) (lf 1044946171204288554) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218701) (lf 963880284305670208) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105473) (lf 122609103093820) (lf 2105473) (lf 2105473))) (node (node (lf 3691192343) (lf 7084369458605781860368) (lf 5906137148) (lf 3691192343)) (node (lf 532543) (lf 864793387331960872) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 1117005970976735310) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 801715503818178568) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 1134992876326060056) (lf 221207) (lf 221207)) (node (lf 129206509478091) (lf 1008916279371497518) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 105012488142856) (lf 16040714415) (lf 16040714415)) (node (lf 3260753) (lf 127550328487948) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2617434119) (lf 117660831105048) (lf 909818389160345638) (lf 2617434119)) (node (lf 1433745) (lf 1080981565829988376) (lf 1433745) (lf 1433745)) (node (lf 9076798001593970114710) (lf 9298023804341949300790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 12818350122) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973581) (lf 7084252365015470014480) (lf 97861098766386) (lf 1140973581)) (node (lf 35737953558569) (lf 1008916278163537948) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 8855365002464456196160) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 6376063044) (lf 17249018081) (lf 17249018081))) (node (node (lf 48932092846089) (lf 900825488254566416) (lf 111056580591684) (lf 48932092846089)) (node (lf 12953526433) (lf 13691846696) (lf 12953526433) (lf 12953526433)) (node (lf 13282196222757368004648) (lf 1135043459230433400) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522863) (lf 74770817564680) (lf 3522863) (lf 3522863))) (node (node (lf 1826967) (lf 109962840096792) (lf 1826967) (lf 1826967)) (node (lf 1679562) (lf 8855446057362144362542) (lf 1679562) (lf 1679562)) (node (lf 7986896947) (lf 14965768204) (lf 7986896947) (lf 7986896947)) (node (lf 3440987) (lf 1044936275599491084) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9739988966106397196292) (lf 131948912074792) (lf 91266713419814) (lf 9739988966106397196292)) (node (lf 133602945179827) (lf 109961632088092) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961242) (lf 9150666024534118629430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 105015306321970) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 112159850037264) (lf 8560280139982768406578) (lf 10403094675)) (node (lf 106115288719541) (lf 8043744272225569259548) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 113263389507662) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 108859436556358) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 927853683088670736) (lf 120954064568412) (lf 12550627475)) (node (lf 56630687948871) (lf 1008919572671741992) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255283307) (lf 8855419057754612645974) (lf 8255283307) (lf 8255283307)) (node (lf 3473723) (lf 8560117987306438590472) (lf 3473723) (lf 3473723))) (node (node (lf 12953329821) (lf 1080962874132037656) (lf 12953329821) (lf 12953329821)) (node (lf 999912930287337614) (lf 7600923348458071916596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781798452) (lf 14966226956) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3211625) (lf 115454627168268) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3277173) (lf 801722102096216084) (lf 155659)) (node (lf 100617059360903) (lf 927847081589604376) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309248211) (lf 7896134304032744914996) (lf 16309248211) (lf 16309248211)) (node (lf 70926621122649) (lf 122605479493652) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 111061010333835) (lf 138552156905596) (lf 5906071594) (lf 111061010333835)) (node (lf 64325255864341) (lf 9150395794262824747036) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101305051) (lf 8265069188806141919290) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 945860937456959544) (lf 2105567) (lf 2105567))) (node (node (lf 10182836931263069331460) (lf 6862999522521609830416) (lf 909828285704781880) (lf 10182836931263069331460)) (node (lf 35738222026781) (lf 1008905279020367912) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1117012567778066522) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 14966227032) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 85764591550488) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147913) (lf 6863008546213539004462) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 1004400582565707784) (lf 7449960527) (lf 7449960527)) (node (lf 3211591) (lf 81371108376588) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 891794097328144404) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 119860458373144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215151174) (lf 7084387493895012302902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708339384) (lf 1004423674323501094) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5301985295) (lf 112159849906192) (lf 127550328864810) (lf 5301985295)) (node (lf 135802102669491) (lf 918839887569354780) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832738461) (lf 1117002671636545600) (lf 14832738461) (lf 14832738461)) (node (lf 8658067521) (lf 127556167467068) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 7896026197850478526480) (lf 1044943972181000252) (lf 12282159251)) (node (lf 1581247) (lf 1080966172666970152) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 1080981572004216918) (lf 16040911015) (lf 16040911015)) (node (lf 3375401) (lf 74772696367112) (lf 3375401) (lf 3375401))) (node (node (lf 86441664369572614215221262) (lf 102258474024984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206375243915) (lf 963882482120966190) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584211053) (lf 105013292728332) (lf 7584211053) (lf 7584211053)) (node (lf 3277139) (lf 97860561813516) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 136352529055768) (lf 828753594928267302) (lf 11208302727)) (node (lf 1974465) (lf 1135026961187029016) (lf 1974465) (lf 1974465)) (node (lf 66526963769369) (lf 1080973873946427446) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250171) (lf 122609103093802) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956873) (lf 7895909104260166680592) (lf 990889780730888242) (lf 9731956873)) (node (lf 66524279136297) (lf 927853683893977116) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555800609) (lf 8265105220901695832128) (lf 53332555800609) (lf 53332555800609)) (node (lf 17248821441) (lf 127558314950724) (lf 17248821441) (lf 17248821441))) (node (node (lf 84628054252196339615170568) (lf 8043645186436697161744) (lf 120953527566404) (lf 84628054252196339615170568)) (node (lf 581699) (lf 123158724870184) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 9150548944137946316878) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 74774038790152) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 1008901980485435416) (lf 1318945) (lf 1318945)) (node (lf 5302214727) (lf 9298239972726016966702) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 122608834625548) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 108856349261836) (lf 3244381) (lf 3244381)))) (node (node (node (lf 110510650499207) (lf 112163273752630) (lf 97860561813546) (lf 110510650499207)) (node (lf 133603213631667) (lf 981870486713860124) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 7600923351756606799930) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468946140) (lf 1004411580500721714) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14161207443) (lf 1008885487810969616) (lf 101159633649720) (lf 14161207443)) (node (lf 105565532897460) (lf 8855419025868775440412) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 131955087179888) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 122609103372362) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 1117004867438575632) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 981902372551442472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261412394) (lf 9298167937122211463254) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309885) (lf 74772696760328) (lf 3309885) (lf 3309885))) (node (node (lf 15101075617) (lf 112162400288792) (lf 15101075617) (lf 15101075617)) (node (lf 7584096335) (lf 9150449850652492824628) (lf 7584096335) (lf 7584096335)) (node (lf 8121147447) (lf 1004400583371014164) (lf 8121147447) (lf 8121147447)) (node (lf 3391851) (lf 7248478220) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 828743699860488212) (lf 1204357)) (node (lf 126456052375686) (lf 1116998268757737496) (lf 126456052375686) (lf 126456052375686)) (node (lf 14832787605) (lf 8265105214304626065460) (lf 14832787605) (lf 14832787605)) (node (lf 66527500640313) (lf 122606686912550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887580933094851559428) (lf 1117010363385823267) (lf 111055641018410) (lf 9887580933094851559428)) (node (lf 101716973740181) (lf 918834390011133980) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 9150566947541339553850) (lf 14832853197) (lf 14832853197)) (node (lf 2056415) (lf 1044957721445335096) (lf 2056415) (lf 2056415))) (node (node (lf 99516339626117) (lf 7600869285471334072336) (lf 101162855104568) (lf 99516339626117)) (node (lf 68723570860061) (lf 864791188308672552) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 1135030264822464608) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 122610311397468) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084564) (lf 864776894657298456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127556839325832) (lf 918836590242381870) (lf 127556839325832) (lf 127556839325832)) (node (lf 110620845065368920025317422) (lf 105012487749640) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195211) (lf 91265370996748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 990873288056700948) (lf 10000343173)) (node (lf 61026049777679) (lf 138552156323864) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 9150422830154240180278) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 105014501474342) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892722831) (lf 1008885487810838544) (lf 127551134302250) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 981896881838440512) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 12818743356) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 9297978747454954586128) (lf 127550328864828) (lf 14429905047)) (node (lf 1581121) (lf 112163071459368) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1080983771027472474) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 666607515668217864) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 113254932480024) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 1135019267961356334) (lf 129207314768011) (lf 129207314768011)) (node (lf 8657969261) (lf 12818137100) (lf 8657969261) (lf 8657969261)) (node (lf 3408215) (lf 990889780730806284) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 1008913529384468508) (lf 828753598149492774) (lf 11208417415)) (node (lf 32439284441139) (lf 1117024657037197336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956297240) (lf 1080976072969682998) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 68727732084845) (lf 122610311200810) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1543675923) (lf 9150287701274697891856) (lf 97862441009202) (lf 1543675923)) (node (lf 66524816023605) (lf 1080976071224852508) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589668572) (lf 8855419045659984740416) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 12818743364) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 9298023783451228373008) (lf 108858899628102) (lf 1946378259)) (node (lf 1663171) (lf 113263388508200) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 9150566958536455831630) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408183) (lf 801715505026449416) (lf 3408183) (lf 3408183))) (node (node (lf 6509830173) (lf 819754091852234776) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 8855256909476329340980) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 14965997580) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 127550328635404) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960357789828) (lf 13691846723) (lf 97864319909930) (lf 109960357789828)) (node (lf 1089971177462849682) (lf 1134992876326158364) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 120410684874907) (lf 9298023806540972556346) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980590812) (lf 1004423675128807474) (lf 16980590812) (lf 16980590812))) (node (node (lf 7748434236364146507923) (lf 6641611572038928285712) (lf 101160975827000) (lf 7748434236364146507923)) (node (lf 136352328261812) (lf 9298239962830412316700) (lf 136352328261812) (lf 136352328261812)) (node (lf 1925351) (lf 981897981886939214) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 1004423677276291154) (lf 3260685) (lf 3260685))) (node (node (lf 51129237069845) (lf 8265105194513416765456) (lf 51129237069845) (lf 51129237069845)) (node (lf 113812943986823) (lf 1135024762163740712) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930667) (lf 9150666047623862812768) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 74774575808520) (lf 3440961) (lf 3440961))) (node (node (lf 417827) (lf 1080963973643681816) (lf 417827) (lf 417827)) (node (lf 184725470445646) (lf 981894682009878580) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712130791) (lf 122605479100436) (lf 16712130791) (lf 16712130791)) (node (lf 3260781) (lf 7785512972) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 81368424349716) (lf 1597575)) (node (lf 57727112241161) (lf 117661166649368) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765670548) (lf 8855419039062914973748) (lf 14765670548) (lf 14765670548)) (node (lf 113643491687329514818043960) (lf 1004403883113906214) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1206980094371930116) (lf 702640708586242064) (lf 909835981346619434) (lf 1206980094371930116)) (node (lf 1499191) (lf 900822190524940316) (lf 1499191) (lf 1499191)) (node (lf 121510733389981) (lf 9298239979323086733370) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023615) (lf 4563918908) (lf 2023615) (lf 2023615))) (node (node (lf 810733704834072708) (lf 8855247882485865283600) (lf 1044936276405190712) (lf 810733704834072708)) (node (lf 68723570810909) (lf 1008906378532012072) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449927719) (lf 963883583645859918) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 127551134302303) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 981870486713761816) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 8265006131814288850990) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 122604673859592) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 4026875916) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006706695) (lf 13423370264) (lf 990873289130475540) (lf 1006706695)) (node (lf 11745419407) (lf 1080977167783411736) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951430) (lf 7600923349557583544374) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 105015708942378) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 702640709391581200) (lf 828760193877082162) (lf 13892706439)) (node (lf 35737953558581) (lf 112163609083932) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1135019269169315904) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 122608834625604) (lf 17249050865) (lf 17249050865))) (node (node (lf 48932092846103) (lf 7600896307069098344464) (lf 127550597431356) (lf 48932092846103)) (node (lf 11806492703664705601592) (lf 1008911876090232872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454227497) (lf 1117015866581385312) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359023) (lf 747672308961034248) (lf 3359023) (lf 3359023))) (node (node (lf 1564827) (lf 131948911853592) (lf 1564827) (lf 1564827)) (node (lf 8634058123378647646346) (lf 8265105211006091182126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140753663541480) (lf 105015708942348) (lf 140753663541480) (lf 140753663541480)) (node (lf 3277145) (lf 101159096745996) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 113254932480035) (lf 990883183661121574) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 810733698323644444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978123) (lf 8855401025763917086774) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 12818743338) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570224147) (lf 819734300642836496) (lf 990889780731117618) (lf 5570224147)) (node (lf 35737953443865) (lf 8043708243428550230044) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668512) (lf 9298167925027583557696) (lf 140752589668512) (lf 140752589668512)) (node (lf 3285391) (lf 1004418178912763974) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 1008916277358231568) (lf 120953527566424) (lf 10537361555)) (node (lf 1459221259480481796) (lf 131955086458920) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465800) (lf 9298167932724164952142) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522871) (lf 828737102253850632) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 112162266054680) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 9150422829054728552500) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 12818677772) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162467) (lf 7248314380) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006739467) (lf 131954818023491) (lf 909828284765110314) (lf 1006739467)) (node (lf 33538930286643) (lf 8264925057125391384604) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029609626) (lf 1080973874214862906) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 97864320278578) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465171) (lf 7600842263873569800208) (lf 101162854875192) (lf 29139004465171)) (node (lf 67623924949035) (lf 1008901980485435432) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 1135020369217814606) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 120959097602136) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 8265123208911926280208) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 1080987063388209192) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868458) (lf 122608834625599) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3547567) (lf 1044909887589253128) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 109963645501464) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1135017069340753972) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1004413777510744084) (lf 16577880247) (lf 16577880247)) (node (lf 3285391) (lf 828743699055067156) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p30166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a233c4bb08cd10be25e842e886712f42194431897a10c221ac4bd08690f7625f83dc87470d441d1440786a6101a26ac4b909a948be0f1922e80f7130c03d44df8982137a8e5c6bb239547be2eb91eea3430d348d0527d83d247128e4c329239146f61a791bca39f130c8e7518d86624632121c33504850fb626383ec88f3130c23c43c186ae0f021ddc35707750ee61ab83b887cf131c1f343e5898e0f921f5c4c707d50ad619982b485730ccc15c42bb86660aea93dc331060d0c161988304882b0d6420a438b86aa0e2a223c4c5088d111626284448887131422142b386660aca15bc333056d0e361aa838c87130d541c4438586aa0e121c3c355070d0ef61ab83bc877f0d5c1df443f898a10fa220c4c5088149e62ce917c8903130c240447d898611f223dc4c308f511fe261847ea2eb0d5c8ba44d98982136226bc4c109ad137626084dca4a70d54929519d898a46728d2c333234949de01b9237023d49d60a692738fae1c3e40c870e8e3f1c7c0d75271806a0d8a937c10d24db48341b1526b81b60d82398c8190e611eee3ed87ba8eb320643ac526982c6064a933c17d1e6549961088213002613bc0fe5263806a49862f2925f86c649763c48810a4b703641b052598e7e1cba92bc70710214956299852b0c55494e02d8535071902f605e80b9004d494627d801f042948be25c86bb09a9136e25184daa2e305ac8b84c3b987648bc4d982c9163148be16f922e9877282c61d82cd1669493e0ea830f02b2061a926c16d0162073291fc1870e371dfc38d4ffb83c648fa7cbc52b0ab9166e7fd905d02fa3e5a2ccc59b0b32140a925c7d7102f206440b4f399e72492c4d882cb1359492e17182d1162d3ce617282cf05c227aa798cf731e6205f479c52498a56156291dc03700e50d861a68035021648341b04c45988a48ea923c3590839491635f8670a4871314300837908894906513806312c548fe25c86bb09aa47341a1430986620c2291ec039009e01ca622cc4505be0b245914c4596860b34622523b93f227041638a16a473006400f8072a46f00740395235809e085a919c5330a5e1a9212fc1f704bd322e65e8ad9061e322a918c56b03ea46c2917c9ed058e282a377c7eb0fa21bba916c2b9026601da915d06900663e6a914c52b0425489e052823c86170cc418552258662191c185522382c60662910c6a90bbe19aa90fc0830ad6025490c921c8b4b142c2a345a18b4a1684281521d83ea020c11744df8d96137a90dc44d0896345290cc7970de5485e01d811ea42b1a4c3448630a42734dc6a284851a791b8e1a8856d0dc6484a1afc03306bd484e0fa8089045d1b56287856b069a07d404180330da91e263e887888e0f1f4438352118b7a16ec352520f85ca1792906c78b0e131dc4384520b89ee13e4329517f8a6a45fa1f4c4c1016e0fa21a5c32f0d9e07bc1a552098d8619d2903c6af068148161a6835f8a1e0d7a8dbc083236d46d628691b4a407171406c810b04be48063a486fea3ff476c35e86a4a3fb0d5426384c5071947ce36791f2a3f7189431386a4a3f3050c0854749903e1d228fbc29b23eb00ec0fe51f3898207bc26f51f1816e034a8f7c0f508290a9e19582a6a3db00bc1af806723d71ba43c151cb864e472a8f4c02f06bd479e1aa805501820e324b3c3f507de259a8f2c7730e7f20bc39f51e3836e072406951e18faa1c564138714a3bf113c8c951dd8bde06b28edc6430c82140a8ecc5710b51475e2b983b90c92140a8eac32f0695474e0ad8468a3a31634100823c8cf3131c0608678a39f1924207847ca39b1dec3ecc7db0fb1472e0f18344835b0cac100858d047a06b415451c98c7e057418051c78662193c2cc86a4a38b130425284daa38707f401d8420833b175c07a82768337066c0d8819ca36313b48d88580a3830a2406c810ca37f0b7c1668c3ca37b148c02483708dd3208437446338ad2443a317c6330d1618ba8ddc7b5105e1c2a8dcc65f0b0146de01587f58196026236dc7850b6a1b6c3fa857c86b70d341ad51b58cc216028d9c4ed23631fc440f87dea35f15a42be4363869a0d8a8d6c56b0af946ae1af858123531e148d3c8130fe9468e33085e68e6f468c39b46df8dbe203c2f346d5845e1cdc36a878106c546963028137056d1e563ca91a3903e1e028d0c511006a0d8a8cfc0db0219467630281370885466e0eb81af09aa1c7441787d28e0b1ffc38251998f2a207c3795197825217b40a88621232b1c443ed881aa3270cac09385ef055218843aa882f102901ee322847c80f301ec00980788b07130426f457f8b06138c2bf519181ce047a8c7c5690b0146363278306a317001c002918a81cf039c07281cc8cf3169c1f446778cee1a2433c518b8b8a097a8c4c4c707d1461e40f87948f1b1b543c64797903e1cda3c7c78f0f2d1ebe36f87ae8fcf146c1b746d78dae1f9a3a6c6df0e991e3e36b878e8dc70e84371873ca30b16043cdc795103e1fc2395c8210e551b8e371879a8e53207c394474b8e961ce64098738a30704c409a8026a30304cc0978026a2ff016c10b517d89860e941f44343864e0d0a8bdc29701d209da8bcc1b3037606628bbca351a7e112c698517582c205941df5173836a06f40cc51718d221a24185516fa1f616d487e516d99da0fd44ac435d869a0d728b5c1e30681) (ReplayFast.packedGroup 6 0x7841f88c0b17fa30542ce9279185a21b44908bdf036a079c95583eb17de27a46108373090a306c2258129245e066c3eb80f90e1e052c0658feaa4f32a3c99b8c2925ea4c6c6124921951e4cdc436922317bd21b6614886d06224c2a436c921151e079499b886d17fa481e0cd917303324cf40694921951e4cdc61492f5184a2484903931b1859481e4908a8f240e06d40f3927917dd481e9038920a4f32a3c99b8c2925ea30940f0929d0ef61dc41f88c150b3a302c93c91891842121496b520798522a3c99b92f5184a0fc460a859d17fa21b40cd91730332481c7ea83eb02be05840658377004e00dc7b852f583d24bd2614cc292672248499d8c15151e079499b886d17fa47c40cd8199267b00dc037930ea6772a3c0f2933707de13646125339a66e2a3c1fa92c318494cde60584af151d4cd6327830aa66700dc9018026a66300dc997d20300e5493692684d4951f302c1e58a8f18154c86387877706892a3e2568c0b151e4c845f781d5185a4b343bd87190ee20c7424184971842056c31d818708ce4cb607c83ff08394cae36084d6a5671914959531b8d7e4c6a994c6cb09ad4c9e1d284d909ae06c4344847e878b0e941e253258ee2056c31d81af0852119a990c24d26422482991c71503114c6e43683f117fa3054605859d0b7e152c2a891db26354c86990824f18514c861fa8c2518164ab60f786cf25594c7e2529222a63b1b04948531b895a19d298cc37307214c5e2569208a62b1f143ea51c583d21b2c8e2531386860624988c7190ef512ae36084aa8dbb0494091825f0e9a1b7297bc15925ed4c3e0af8161004d4bde18b92f6a61b049c0a8530b849e2fba984c16503314c1e36784dca60b16043fdc6fb0ff54c0e2fe86a48ba3174435253018b2a08ea97fc1e7244545d68ba83eca40f120c242920703314bf60f784db8d82136a966c31d25994b7618b92dca5f71a6c12152f982b24bde31e8302a5eb1b2c26e52f3868619b4978c7ff0ee94bbe3dc8434a5db05949595273a4e60542975c11903294ba636b87f2a5cf1b042539294a5cb0d049468150a5c7460415c415782ae061a970c40909014b7e2f9812d08694b7631e81590652122c35681d709721f4c3ea87610e2a1ffc1818301030e0624336866b232e020c2b585c501b215f43f887970e921c9c116825f0be2164c3ef42718c96059c1388308a5b71c5438f52d98e3620aa96bc39d074a308431d846307fe12bc20c52d582ba11a2969c04f04294b462958214a59f04a40a852cd8d5e0d0a255c1e909561372965c6cb25514b260b2847ea58f14d41c552c589524b0e0f484d8a58306f406952bf89424af60f684d8a577056c24492b98c7611a295bc1e9094a136295ac4ad07954ace1d2847ea5630ea404752af874a19e2956c4a109b94aae1d2816f0ca211fa954c4a109ad4a9e34d8444a54b0754951c6b906854a860f68582a53f1bf43bd529d8d760d0a94dc03903f94a6692e835a900f1df440352978da61e0294ac1ed09b94a4e01c9226a52307b426d528f83d21372946c7110ef54a2e1288920a513093403c52878b2a08f2942c52b24694a0e31d8466a5030434007809ca4ff1354336924d8ffe1f52392c7890e4948b601d92278a2607f2903c1651841480e025804d039947e60d787e2a3db16741f551e98a2249828efc59d0b7d475e1b98444a3a704dc302919d08160aec07a8278a3831ab48dcc48b09a946ae07a85d704f1466e3878150a32f19ac286866ca32712e48cd516b869a46aa79cc333245931160fb9202906f0d348f64835859e4772419c44d232d20c601691f8905f0b448c9482d8a1a46e2413c2d123bd136e26084da904b130c92646e381121b8a410c32d244d0c1e19a8306903f3ce46224819864e481a409c34d23d1203e25d91d28fcf0d3c3f3480586ae475a3edc03523811f4635e867284b707dc12d4345864e0d1211dc32d047508be0fa822e845b07d4116436b869e0daa1b8c34f06e10aa619582a8841b07cc106420b83e6082a11ec32d047908e6196823887430d441d0426183ee098212ec1f704b91f2e193916a86830c9c1a0433f864e0cfa19ec32706791dfe01a835c880b0d4c202436d869e0db21b7c34f06dd119625d846488d312ec23444638976118a390c77f0e411df63bf877c8ed71dfc3b5475f8efe1d7a3a3c77f0e8d06be3ed81ae8e331f6c38c479f8fb61e7a3b8c7db0f951bf63ed86fc8e231f6c38840118ee2004237dc7710df51bc63b886f08ea31dc43a846e18fa21b823e0c7d10f811ea63e887a88df31f4437c47b18fa21ec23a1c8050e851cce40287328ea720643a947b990321ee22b7c8270add1ffe41388248f8b209c3e24763904e1d8a3efc82f0fbd1b9641786e48f8720bc3e147b5905e1ed23b0c82f0ec11d5641787548ffb1ffc40747bf8ffe1efa3e7c8130f9d1e9640987a48f33204c3cc46f590261bd22cbc8210b2d1ef641087bc8f4720843d14727903e1c9a369c81f0da51eae40f87aa8d0f20dc34347ef90621a1a3f1c8350d0d1f8641986868fbf20b434345978ffa165a2b7c7ef0add13b63f084ec8e4f1f7c27647258fc613b20d7c725035d1c8e39181ae8e431c9c0d7471d8e4206ba372c71d035d004637280108dc31b8400846dd8dba004236cc6d900211b4e369801086030ca418043038652)) (q (ReplayFast.packedGroup 6 0xe828d1c291234605f44088707233d502e20387af0fcd50261558216a80f191c338534d8a3a4d32a02c2ab04ed500e384810aa6d318149b45185810a15a48c283a0a80305ac18253ff8ffa4ff613087db27f70c5c2f353f9a59a1b943b9531383aa4c4a9fbc621102e1d929fac0e30b9a101a9f9c00f04c14fc63be881c9933326464e848715554fbe3fe87f6a7d709843b6c7490ed94f8e35a861d103a1df41a253a58d6a0d12022c1f3010e01140084e8f952e30f41878c329be31b4c37f4dd1a7d21fe42c04dafa74a377c99e93eb1c3209f414a8de31b5e3a246f88e8f1d0a468c9f488109b5f378c6ef933d27d638646e48daf04fa374406d80351b86468c408870727c54fb614a93a4a67b0cc4199829926794fae6f185111b914fa63c491a0a7cf13e4279855ca7cb0d8c8d4857ca7c7042c0a28dd480cb01040a08064a347170c8d153e18c261792416c56b10590e8e22d83a2a7bf146c2da8544a7bb0cd419782528ddf01a43778544a7b715ac72c53a18a3615123c7c78f074138de9db873d0df24ee2549ce370d461a442df8a9327424f6619a832f23c6094a9ebc65f231d4f5617d8e46a3d700bc1b191eb00d11cde39b8362a7a71d6438e53d1a32a05329d6d3ad16094f3e379809485e300cc1b18157277109d6199832f05e1086613a827309f2007410c53cd810602629e5c56b0e4d4f268bb8d2d26be28b271bce3715254f1e51a93c3a78631629e2c27d05dd45de21191770892113451853c385920b4465e520fa41e495c41853c1889e3592907c5090512483a3d7c7af0f2526162258d7292ef1134227897692f725ec45d844b13094efe25f80af035d4ef645382cb1155483e2e28e1c9c6f0ccc19a92289c671554314436b8a360daa712c05107153886044856d0745387630885e49c330cc41998e1581ea175c13d47478e8e1a1a6d9c5c501b236cc12f874f0e921c1c4048de9a41e042a6d9c2cd059e2a6e08592570bc92a4e9de8de91b66389434c83310d2206dc0df8e331c42064c70a817d15362a4c70e82951c6e19c470c866105f62aaa54dce211c661a64348832f1c6e19c43308abc9527388434c83310d222a4c1638a63062219c453b4a939c421a64198869106662a4c188867115354ef6712869906621a44199832f05360a6471b8e1d1c32388471986711c2a198417d8c3916660b1c63b53bb861e2f829dcc08301394ede17d921d8ad64872542ca8515060c4454853b58c22052a9d9c51b275f010c1b853a98d221a7c31853a78a520e2a718c5cd01c61012712d3a51c3238949d993a706660cbc71b8e311bd24ebc01a93b517a2171412f874f0e921c1c404810b0bca0b8c9d453b5a74a0a2470c4e319c6e0cc4199832f267a00ec7188e1903fa0a0c2898e1d05e34eac17853b39c4a143c71953a786660cbc17793a6a76317142f253af86620ccc06a80d904e638629d3d3a7065e38749d6d3ad058e0b344ed53ad93560b245844e319c6e0ccc197803b03fa144c71893ab02960bc43098e1ca7571a4434f8628a74f1a44199869f065e4e9470c8e3705120a0c6f48e1d23ee4e9c17853a985de38729d2c33106664e929d3c5130c514e9613a827309e64e8e00b81fca7430ccc19a939f809e08429bac44d26e94e7618d8818a7370ca431e87dea7334e645f1831117b54e6618a831b18d54e5e3aa877292b74e5c4ad8cf907e6257a4adc3f507de256a9cbc96119f60fc46895395950e2ffc18b8bda8ba317542e853938c7a19b29c8c583271f06d48c4538d82fa40e29c5c1bb09014e268f5835ca70f05bc328847ca70b1af431653838d8e18b29c0c0b10166009a947c4a50d8e4a3a94fd29f06894dfe0ac863d0601129e253937ea60f07bc983537f8d8219d29bec60305750df61be854d07214dee3638582a6f317cc09682a8a6ef122c0c45375825217b421953738eb21d92605c159062e302c97c475f8ebe1f729b8d181004e099415b536f87de2b229b6c2d1024e17bc154536ba6d6447430a9168a6d7184430b9120a437288c90d8d029f1b06040c18f8ca6d304dc2235367890a269a9b2c1dd02a14d8e9b18d07089e287a9b1c4490896289a9b0c5ed0c394d7e227917681df03cc07781cca6bb102421f535b946e122c4cd535983b60c6c35782d506814bbe198816303994bae0b1830a82bf12bc975815f004d358609685f325de1dda4b9c9731aee26241f88d6092e725cc1fa83f31ab925ce4c283ef12e54d5e2d380c107d54ac605d92b0a61704b4985535587ea34529a9c7630ee94a760f1929ca5ab18fc96a535192de34fc1fa8d429817302c0c44561895a0f122afc55f09de15829a7c40908854d36020820ca697040c0e88186a69318ec33653478ec61c329a2cc0b030d4d0e09782b2a68307fc12a82ba82bf057c0898194a67f095c8e45339825a4ce299ec0e904e54cee09b8444a67312f419485f304ae0a9c3af8686977b029c0528bbca66f095c867531b82c6065a985c5f3054d4bd600e811ea5af04b42f991f8a51705a40e652798e32061a616c6890d1a30a623f8c25837a4622610c63d0c76325a60dd2d90311305624b92aa98171c643b44bfd8e1e1c725f7c1bd08fd2f7e383873c951f10248ce49e980660d8c490c09902af1bec3c540ff81fe055a436c6d70f05052e614928b151e4cdc61492f5184a) (ReplayFast.packedGroup 6 0x35ee7778085082e3bec0568d7b1daa3c94784878b0f0e142c2e186110df61ff404e85e50bc20c7c75a4d7b815a3b546b9c50b06c535a677292531c69343e0e3868f03721a7414c8d828fd3078c35d8345239a48ba30bc15706c5133e0fb87270b8a384a266c4490a8511866fd80ad1bfe00cc285836308c219547078785234e142c8c7446184b213040dc81c10986064c22fc3c70969096612c8420885b1314263851d0a3637ac9298dfc87b30f6430986111d250f6678786171d390f5e26284c70a3a146c71592531db90e8e27584e728350e7e26284c70a3a146c71392531d7d096673b80ad0d1e1a7431483a31d823b6c764861104b210b4713839f07ae3b221cfc51d03e61844284835108b63b14771839f0b8213cc1ec442d9db63b24308850906a2131426184c724a63afc28d83d708b63b141ac91ef1dc639b41cf85c109e607dc1ecc7271012179413e929a87af130426284c31ad235cc2258a4c84b302b476d8ec90c2202141a88d7b0d3a1a3c31484c1098a12dc26184c71b3e00ac12c8e2724a63afc1cb8cfd1a2a343c68383d907ae133c266846108be10b421591f884b33b2476d86110a12131426181f30a3a087c02085470fca1fa439486d30ffa4d3420c835923de3b8c73685c104b217921d1ce77015a142c01983630f0a469c78183a30c223bb49eb8f088747388c1d14f13898a131c71692531dc13c0e0568f030a3a146c3504f03815a3c3c1d186171d3a106477184f323ed3be601b8ecf809e01da711c50b09d2147428d86a10066131426383630f0e1ff42f086631c46494c75246a1898a131c71c92531dd10e8e019850b069a13142618ecf1de20d8c3c09187074610641ac91ef1d0207dc39385691e490e7e26084c5098e0e7c6ae8d4f08961a82771c4c5098651021d1c4c5098613ac2e083a328823bf2767c0330a160d8c3c387fd0832142c26284c301d610542e084f30bca09f48fa4e77815a13142618f170a123b3c7658ee31dee0d648f780eb1cee3c0420a85c50c2213cc930827d23853b8e1ff84189d9f00cc7654e2f898a131c28e851b1c5e494c7714eb18f161bec04e4e97a77239ee0ab92049c1318643f0c8170fc1377626084c51a060fbc6824d83a3aa50ea4c2c0490a460dba3ccc44f1a9d02b60568ece8db31b641edc799281902b605680331bb902b64c283ff07b602b26b7c1dd15d31acc26a924b0c4102b679080ad098213147048ae91ade3c0c30a844d089e3a5c14d8c169adf2ba44c283ff08323c842ef80ad09821314781844d089e34b42568d6e95d33c844c285c30a220d8c3c387fd0bc23c6c3308eb0930b2614790851106c61e1c3fe87810e921e2c0568d83098a12dc2618ef906b247bc73d85c525f2382420b8f031e262ba42f086631d612ba67898f210b8a02b434b868f09821314226844f15d2177c33a8d6e95d3130426285e7182e122408d8ae8a5f317143848511069a0a243ed80d90bce17940e8815b26de098412f848908ce0c5c09387c70f9a1d643b5872126da011497c4985815a1a3c26084c50d3a130c7818629278226146b453c189821314261844d278149d609481dd08961ab493a84d4949f0b944194a4580a247f236fc6df0f0d212627e84148def1bdc382810688d3500c3c543db81f21072056cf0328b2515c25780ad090629146c1868f096e1a747678f2128a618a4288863b0d4221243568449134a213c1ad815b03ae1e1c3fe8a4f0bca0c7ca248ef9083a10a421380f9030e1c4c3e186e50fbe0f6c2345449898a130c8f784171cf60a247044a4f898a130c20085c51df247bc73d48499d9e3c84288869d0d1e18a40568655098213142618849149e294c13e86151d2e0a6c704841d06c247bca2446a18982131ca2d40ad815a1a8434784c10b7e5174518945f87de28caa2ec4c7145502b6a2b84ad098229542638a430d421a3c1f785bf14b102a605480ad0da5516e51e84491481514e26084c314962914347869d1e0618a4a295459948a1a3c260869d1e0618a48bb54579e2613042618673133e06e40e08198a8ab13142619436a8a7112452646738d2e1a3c33954518216513e92b85e6a89b0fbc4d14a4f94aa27942ef8a52933f267ca268a4b0916293aa26c48709122952a25c11b032d4c060579300a893036473d5447898a130c69584851a651ef63de8782a88b1ae419f4a45898a1a843478a450b7e291a522c4c50982291426383ef14714bc6978866a8fd71fac3c4835aa887131426185c10b86374ca20c0eb082950fe2268c16a87b03a490b543b856e207a9ffc5c501b20d8c3c0878b0f0e1d2438493fea873374c6de943786b247ba328c24d05ed0e1e028838682df19440b7830aa86b0c7418b89fca317144440488110e921e248c58362a5e71abc31d92f2a7cb143c9f2536f8b9618f413052c780b64b1a9b3d36f1581267e4cf9367134150ce3628630a86303642e28289021648069008260a85f21b42a252c183624b0294ac6c7252925de4bb897a9c3b142470e420b8092082a1d1c085074550b6130874b243950ae2e485cd060150a62948388a84f1c1437b54258d2a11e2a11c7b10e9d5086362941f8c52507634d85bea83710140068370a81f46cca0754198c221142a0bc29102fa467aa0ac6110a85504e03f81aea823021404c540f8b6a15f2a06c0850ad2))) (q (q (ReplayFast.packedGroup 6 0x515e0ed945386824fc431054498252049c62f5443889e3462a1fc49708121062a1dc015003601daa17c6a9285317bc09391f8a837013c02682baa82f105c21f5397889a4b3a8e6d36d272e0d023e5d22f239a1f2aa07c1592325500e3099164813f17bc310409b813e000c04d53fb871e0144a1453e18fc21882401c817100537c66f8810ca7bf07940c953d7806a4efe2e291e8a6ff171406c8260a6ef50bc1b1536f81b237826d9c28f1b654d7e264935ea2d7143c8b5534d8a124f8277bc1df1ded019610d8064a34714348d1533b83ae4dda622c28918893b8e0eb8ee29c03121c70053278062505a976c03306c54b3628393dea5670cb49df51d1865a4742413c6b3104d3bb614d8eeca517087c9a65263862e4dfa253c647094d498625084d8a49707549665231893a4aca903c49f25d90d7e1a6835e8f971aec3e551fd8a16204a8f7cb5707e22d72116c0830ad608b28f2c51106c5470e23583bea3630794903518f875202ec1f351778c0a4cea790c5250a4e1a9278dc5ef054d2576685895d07e233da78bc16508f93c4e2b883c09e0701540e64f0187ea33ba77bc33d23ca2082778c1e501660732777c2e904253bb68fb851304e93bae2e882789dcb076c0a64ee3890e1352423c8470a051f3e0ea81df03b6227a3d6c60922ee34b42278a2c891b12343e787ac9dbb167c2814ec189224c9a753c695231139de34686950cdd397635e86289c9f130c9454e2f8c8e098c18481bb056538a60f291f09c47079c8ea4aeb95ba0fbc5754e0182b6380270fc1d7030d38060eb81889bff0b2c1648a529bc3171412f4db9890a28da6c5c4251c6135a6906810c99331ed440a4c21a76e39424f1ccf507de340a44ec0f908411a861b283908a7b475440f442d81f20e8a1cfc5390a2a147428d853d18422914714839f085a0e4477c439f8a3a146c29e8c21073e09f428a929b09e61a84147828913c6362c64c453d873e09f428d851d0a2a14e402f889d1ad214f41d181431b7247f47148397042a09245124db9874603e426284c3002600740fe84f31b43105420e4d69913a146c28e868f0d3a14e46b481430d4218a430889c09b1738a46bdc2ab04ee0074a044d698a720e8a64cc4c5098e32621cfc51b0a3a0e7c78944e1806a0d8c3c0874901b2097c9b68360873f146c28e85390d420e7c1d1861109c213a49314c999cde494c70d4c21898a131c6d092531b15278e26284c71d1a494c70f4897912e50fc4f248978892113c4f145b39c0250dc6f743a38b66001c056868f0d3a36c46f08507112e373c6f394430c52375c30885b50745225e6f080ad098e13149298db50a0e105c6e983531b9a379ca2188970f020d6a44bc51d0cca36e2392c78d23790e8e28d84171ba60d4c2628dd7084a150c44b87e50f1a1eac1d187268db710946eb466583ea141c9e545b38d2e1a3c33a80070b6637646f086651b8d16ce216800700761a5c26081b90382130c6ec830b1b7206646e38c9905f636f429dc0e9053209e427981fc8a3305349468340899f1b6c57b442d9b62001e28c8d69000e02b46f6856b085a141c1ab84c5098637ec20e834d06be47bc3c084cf1bdd14660568d690a0e1c9420b8dff0a3239241cf8ec503ea15ac1a9940e8a3302b46b487251bfe35ec28c850700660d8c3c186d70f0e1ff473186110bc2388c27385770a8514660568d690a0e00cc39283630f0a469c3c586fb0f021e5c1a68dff09061a3c25b869d098607d4041856b0a76487404c916b277215f4393862906520be46108159062e074c2d685b30a32061c38d86869bff13ac6ff8e238a0e00cc2304d7b882e35ec77a85c31e1d37fe20b8ec50b863b6a6bdcec91caa0d3428381f50ad60d7c3c08727113b147428d8f128e4b02b46ff87251c9200cc72b850706c61e1c3fe889d1cc6197c2f0489d8b823b8c72885c311391c9605687250b823b8c727889d9af63c5a392cdff015a141c34b868f0d3a19bc314889d0e4a388c717489d8ad607d4283839f1d963b6c32f889d23611c961a6856b03ea1c92727c56b03ea141c727834d105a38bc77b85c30e4b1c941af4e4f8ad607d42838ec5073e3b2c1a9865f0b8646c26ffc0ad1bfe184472a8ec91e0220b61a6882d23520d7a6ffcf171af602b229dc56b03ea141c1a683630f021e1439391a70a7615f26bdc5071db6398c019856b22d6199475d4d69815a35a42858ed49ad337fc05680071af61e1c3fe8e0f1c9e3bec72e8d691e4a170c2f24d699e4a35a4309829b1d353976707827d1e4a35a63c08e4f1df60d4c72e81f51ad2130c26385c30e4e158c1e0801b0f021eac3c6803b03fa13bc8fe8ee5074610947844e4f80763b8c76a8f090b8213cc28580331e4a18449308e3584fa07f26b4c4c5098e147428d8d689af70d8c76a4d758f161bec9e646db9aea121c6bc44618db60d8a22fc0e304c10f5e1e7898484b30c4c9fd400990da0d8a003c25908c202b46bd8507082e001c77583d71c69001e12c84611af615a404284170012001c05685070982130c1b1878b0f0a1bec8d3809d0b0205cc32a845e801302b42838ec1073e3b141a88edb0b863a8c0048e489c6b0d4c7788ea71c9e170c004c6612461001e0198ec1006635ec2b48009000e02b42838417073e3b1476d85c3236238ae3308ea29af735ec6ffc0331da9) (ReplayFast.packedGroup 6 0x29a2644ccbb19120c3c56b4b2996520c3c59b54c3a9864672abac2fb286155ce1878c78aae32e045b8844d137955be1b99176aadb4a3419e556b809e5512ab4c1bb08f9559e046847702e155960b5830aa4bf144401a925f0bd15536aa68b5e94a70b84529556383da47c2ab0c30f190d14be2978212aabf091c2d44807900e54a2aaeca0d089632d2aadcc41059a284a621cc43059a285262ec12702523172aacc17d1c6d555e59a8b5305c626caa3fd47f138211244dc547f889e51faa9ed53d1681555629295538a26156aaa8c5690ad641fa58dc9b5166e0b2458d554f8a265272aa6cb5d07de2d5a90cd1b7243208b2aa5c12908615486827821f21f5201e4039520816b02d406954bba9762892a93d52719dd55265ac844b1369551e4da8b6105c62cdaaa2c52f0429550e29782410429550601791e8aa7f170c2f3553d965e0c3c53954d9861e5362a9dcb3f14e20c3c596553999460b7c50d553796a22d241f78b4e993b3274678553596a62d3c22789b2aa670b2c4f855318d1a1a6c316552f87be4762a96c03523d14c162b58083260a0262a29c5b519dd2bd657a9452a9b3056498954d385a230faa29d4d929a537fe2f6945298c737fc63182e313e954ae0ad84871c3d32966558ca5195954a635c8344aa4f0fbc673552585960b8c4f74ca587de3292a91c44f1955200e40185b8aa431ae42dc462b8d1a1a6c315551f8d7216e440392a2aa3b06cc0e180d2993b113c50d442f8bda10ba57ad4d903b607544d04aa595ea0c4418e8aa495eb32741878af4aa3703d420e55198c76056c244846684f313cc13c54e383b607544d254dfa69e12d2631cdff18c532860b494e295f3537c6a14aa995f20c4418e8aa895f32be41878ca0a8e314b4a385517918a255aa8ac4990cdd544e18a8c6caa23255c18f8910841b012410651b98236528a49cc6a9089e46e228cc44d0a31231646288c7062e24e2a87c2dd089e52baa86c48f260d2af61898315157953c635a94f0aa17029c0528bb8a7e3188c90d52d9863e4b62462c311063a23129cec5df0d52077c16b939d27e24d82a84c1db03a2231aa79c1d1020653ca55ac4851569124e249866eaa0f541ca84895505ba22aaa84c2d505ae22eaa83c14b12220b8c45255058fbe195c30c54c984c65324184546ba8d6160a9dec3f5197524d649a93bd05c60b44493493592aa22ec1648934aa07540c18d831d1185540e46c83191245540625083c2a9ff112445954fd8bda24ba6d0c4971b41526e34d949b1db92f0e2258bc2a9f7113c2268bbe81d703ac20c405d86ee0172a7cc315153d53de2b5916a88bf171422f54f58222064aa79c257268953c63548cdea97752ec51154ef862631aa926c48b249953b61319400a9d746ac20e54e98d6a0d02a73cab718e20c5c66f54e586222a82649c30f192535c61888a9e9adb35c46b694e514a135b6227844d1ad953962248a46a9c7104424054e1816e0f9aa6fc3ef1a4d514e35a9452a9bb02cc02e54578d6a515aa6dc40d0885317e2f685ef18bd53660f181d703ba265aa6bd1772435431614290c4a9ab338c55c831718e54d8e87f9015051242ea66ccabd090e336290dd3632435188ea4a862295570c3418c831b1555534e50981d1156d14660948518a9a332ec65c94cf87de32ca64bc15b02b2325aa66c571077947be8f788e6a99709548e454c983760adaa63c3590831531620c80eb023d530e09b949305754b6631d848902b64b62a60c485180952fe243815b2325478624591e1267552f63dd877aa7a317b409493d10c4152ee1f78a1ca97308049bc54b78d1a1a6c71954b58a4a156a6bbc103063207441a087770ef61c3c38c8d76a5b3061c96c9220a9670b540a5476d82b24aca191c76d064552c615b82b502660852a57c6ad0206122ca50426f8d2a1a6c13794a9057552b61d291d8a95706ec03d54a983760c22a53c3ff26e952961b9843ea94712bc0cd54a183a213543eb87d50e1e1c546bbcd770299527e9cd863d062e208c335549d8a4a15629a2d263062e05649a2549b86e6522276ec5a31db9526616a851983b6040c18c8518a92f110c21f8135071152561ac8355087d524e1ac85d70a05524613382b6a91f0b2c04f548d80b20aeaa45c63f02ba119a33dc5d70839188e8c184448c3f188c33d861ea913102c21f5487a3764d92972c12925c9521625783caa49b49349c94bad97620fc45d65483826e0aea8f7c4c923dd5206346869b0c5147868f084d4a8ff112c5ba547d836211f2a21d4431a2551ee245831d0f953c6e0938f1a886b17b421a5479824e0532a3bc759055151d62278caea8e717bc1688620a8e30dcc2d44bfd97fa0532a37c0db080951b609b82b88417148c105546b836611129a4c1b30b0520660ea831d103106863e28774833f056c60d9348831b040c0a4418b8316067c0c641538d2a1a34338414f82a606840a74d77834e061a6b8cd7714ae112c6b84c139826247c1f88c22a8d3286c65182e319e1519ea339469114a0b14453546985a20b744865467926a052c16188baa8cb51940a58bd705a2279aa32d46505ba0b144fb546598ce0b0c52b48e991e223a4a31c3ef11dd51861728a1480af015c10b545d937e2d041648b20a5cb076c972545ba3560aeaa2cc05b0429473635a81db2399331e66383f119b5)) (q (ReplayFast.packedGroup 6 0x4d7422086930c0206ec8c18503076e12021efc4bf097233e444d83df081211e2612c59d296911e625e84b91a050f7e44d84bd09720f7c23c83a51a5911e644d8479097a12e41ef8ee687c306ec0e18ea709010f7e44d8adf07c21a6c34a83df2716110a1f0c3e11136070c8c483a5097233b21f0cadf06fe0d5444d836b08861a4c2fe83e123120ec428143e1837a0f842404adf888210fc0e1869b07d5226e25c84bb184a12fc6a984bd1aca226c56f836b199a372ca4d95b30881333661284bb0972342a612cc2515be33342508418999b12f425d8d2a984b12fc25d8ccd1a9234846668d4915be10fc25d8c249a932b7c22181b324c1333656f868b0b0606cc22084d7097612847918c2586e633aa573d31106812b7e25d84bd1e0e2b7c5738cc31ad52b9e78391f3097a12ec56f8ccd0f4e0db434281a51aaa1b2c6b392b715ce0c74612865f2a3d309656f8f07184a355436386cb06d635243d38d570ab23c426abc4bd097612846954d55897612f49548d2a95bf30941b58f071a923c341b984bf09762b7c6ac8cc38d8256ea56fc4bf184a0db41b587a71e0e35247868373097628ec95b8adf23e6330c34281ab034a0c7469084a125521b1c36584211aae355407c82e329d2547c3bd865f24f13c3678684df26f615641c84f0d897e12ec0d981b5088a1a2c34d92a92831352678f85830d1a12fc25d8f0d1a92490c1bc81c32831352627c84f7097e12ec25e8d49082a0dd401083bf07c93c7e25f84bb097a06cc0da92431a920dd42d183ea9e1b13e42509261036610849219440984b3c1c1b58f1f1e1a128426b84d90d161a340d98359097e12ec25e8d0119ee102c222918906fe3092a0cc3eb1a413c8e25f84bb1a413c7e0da84d909423c3625d8cea9e0f12ec25c8d0b097212ec25f8d53097a35941ac836b1b96526c1f581c31a6a575c8eb869b0bfa0f94612c3a70a052fbe1f283e70d2a2fba23cc47908f61a546124ee7892e34b2324c6490c9a140a769c59d23113b3605b83ea9d8f01442294ebd8a4e17f42814ddb8a5215726d5c24728b11e9e1b68ddb0b6a12fc25c87a706da376c76385091b55376e769836d0a12376a6e5c4bf097612f425c8d6506e6354a6cec00f01291e9e1fb87a70f7e36726d2c6c50b7d0dae6d28dcb0a2636941b684b9097e0dac1fc87a70f7e3b347638d9d897a12e4a0c436b9b4a3b4c25f84b9018a032c6ce85131d9a16d401c83f70f421e341b58ebd00a201ca76cc01500e538461b983929b4b0db42828da51bb738446ed4dab9b5612fc25c85b507ed37966f283629c2312f425c861106b637963de84509bb712fc25c835b0f061e8c1fb85b51e0d369670885130a0a36946f280cb1bb538467088513007201cc03c8eb980a20e42708c0c50a0a379625f84b907f236aeae5835a88a700e403b436d86da3b621b5c4bf097a0daa1b6cde51c2212fc25e84b91e1a1dfc3c087870f061e343df87a308a60fe40a18dab06da031473fc03900e537966f28ed89cc31b2c8ef436d897e12f401e805106da3b9a6f2cde52bca36ac01984bf09723c8c90287810f061e5c3d183f70b6a3c7c94982991d7239849db8e7eabcb00cc25f84b901960fe43d18783240a3c8aaf1c5cd04bd578694d84ef25a5577e1fa83f3182157764ac8ced07e2339aaedc3330bf61a92527c1d900c6293a1c4c05b071157662a785490a0514d64ee806312250e2629a8388abaf180422255d589ee13c42ae55d394ce018c4cc45cf8ba6173c35244478bfa1a942e98446842f14ac10b55d183a2074c45755cf943625640318b46ab9b0ff4ae5c7a50f0957262e280e31bc2508c20255c78aaa16fa943c0af250d3a4e18e952a9d233a4c74881ccab8b1654ad7c2011041502e35d81e3068a1ddc40b85ed0c4204a4ad782e30bda1aec0f184b9064e0fbc2d887e9068a1ddc3b9870f0f721f7c772843526ea172422e80db0086502aad7c2e32b5d570e2fb85f50a0557061b29356ab7f1b241768e22ab7b17b42268620ab77128c26b55b98bf218a2adbc5f92b6b0dcc8eb95b383860faaad8c55528654666a089199281956be9b2928da51a472a21ac129089a10d2ad6c54d0aa6476aad5c37326ad56a617191caa67317e4222406d857e4ce2035c06d000201aaad3c6c709ad56869cc95a0ab4b1b1c26e52fba5f60aeaad1c1df06855686658830d19011d1e25f832d0b2a1d1c11e559f80ea012c02883ea80ab0e2c02a9188ab3b014403a54f5836a06f49ef94f5022e4e02acdc5730771566634486930c59565e2a5855123b5516e09b9177233a5164a2d44b18a9e15248ed410f896219da084c10f000a0422acac529071e156a531c31114c527d616f82c713e9564e5588c6f062e332aa73ca65168a0c5c5934af786222bda552caa529cd564635b86ad19c5563e68b8cab063a2b1aac6c02d06c5562e28592ec80cb00b403251a38062468aa78c6b329e154260ec9508a87b0a64a1e54918bfe524278dc2d11e3552262fe9488ab1300bc8f255878d8e4a82a36c60528d9516629a9458a64b12ec99246dd824e1b72259c4b30ced56066898d0d090e2b22aa3d5472b0e560465e558785c20b9450655858d661352ac1d1a906b535d66ba8362ab030b7c51a557f802e007403b557d889e1124423557b88de05c2abcc2292aef1cc43bb4b299652) (q (ReplayFast.packedGroup 6 0x21828f0c6ad23c139ee0198e7b2799517e13182b505661a4ca54473780661cdc116524789ea47dc9235441a3ee107243cc4a110f150be27a801903f921a62c6858b10d24fb4440542d8a1e15f48d48812841b148c10654278d2619c2a0cc35506ae538243ac357078e21d2a03c35506ae4f5296dc12706564b6c9a55403836247529f9c6b10a82293a9f7c5f929294e4e18b9392a7db169c1aa835701820fb29eac59d07c94f4e1318234a4ab17ec15a925529614d860ac81d70d66112477187d70fa61f5440b87610e2a47240c3828105124d823afc1dd12721d7c78d5377a6ee2d729ddc31d15092aae5428aab27754ece5fc844f13b94e2eae583faa6ef29a4a3d8b62a6e7098c17b534d82d6023a23ac08d0781107e23a841e962f0b541618b16a67f113c09382d126c94c8616e8b08a6230c7ca87530d86f24c2e30294c2a60706842314c9f8d7a18c23e5c4870f952bde227947a954f535457b8aa7063a327a57bc30f15ed4a965b483f116fd03d676580f5233949e624e807aa4df17e4a6d4ef381763bca936d40322c5473e3648b8ea38734f42258d2ea37704a42258151237610c263bc31f18ed468ea3f95709e4704c42214f1f8bf218141794f158d86501a788c38d09ee0f02786c4eb04c13c2e25a846b0839328665084b49e0f00cc782c50b0a3a4dda77fc2fb27e608ba779c3b523113b9e01a926e9ad303646b44a3f87e228fa76cc44905ca04a4a4384349daf17e42214ed1a4da0422765c60529053b0e1b98ecc9d4f193c1844e73862a095c99f93732615099613292529ca7144c8fb40758036005403a4e358ae611c41df44bf814e12fc3bb877b0e1e1bf40d7814902ea033270cc12727a63c6a701c30f254937560ac83170311067e244819e9b0316741c083ea953b0b249864a85950a2aac55e8a9c840f037478282071e1520b61508e90840f081c72942098e9207cc2e280d90e4e1b4c1048de0864b144c71a4207864a20b41038ef2864b15ac2878d8115260c947018ea706be375470c8e729d4f380c2b5850f1b022a4c1928daf1ce646846eac28901b2171401a834d03e61e043c587870e921c9c38480450ffa3784130851f0fb6042c2f285e702b20bfc0e8942e905b375441684171dfd081e70c8e730b8a038c103835f1ba9081e2b5850f069a2a4c0f987810f2e1c9c6ea8083045a081c01986d29c3315ac287834d152607cc99e8e191b5e380c779803301060d7c06d85c30f021b4c3cb8727040e08b2750c4c526053a262e8827a9cd710848e1841c9537170c06d8a9a9caf08fc10a443d887a0e32723c32b024e1c826fcca311bb3517c5154dcb8d5e056c24493129b9317fc15c82bb04ce0bda6bec6472411359e28591ea8f4f1b243d34b9585c2472a5c7c2eb15f717ec31848439086009a53cc5410451053e0a781db26411d3607195e282af1a6cab582b8812f055c04b473b82ae026a30bc50f0a1614448b445cb8c2e026a2e3c2e128c10cee52b82df19c10ce627b84f10ab109fe27d84f50ab109968ce917e84b745dca2c946c846b17ec15b423384ca0aca070d30f032503765c78e6b14f235f45498331064a0ccc1978afb1d120a846e48b951d423b447238c2f04fe4edc19c833b046a08cc39d874d04b6097407080dd0b96171c8fc4afb971e39ac7768df901b22bec13e8ed70b8a2e3c7358b951da2391ca168dc895f73bb46fc8b8f1cd60cc40db81bf172a3a840c98dc9050a05f45414a7995f629e49f68e6a94f32bec7508eed1bf20cc40db81bf066a2e5453c8dc895f72bec5c78e6b172b4f547504b8f9b5e3b446b38ea095f73a241988333066a0cbc5c78b95058e2bea6b5c03102fa02726b3c3310666385499e8ec31dae468c6fc4d59862e31b253cc19302fa29e26abc56b0b0135561ad925d269934ae6958f149a63055c1ae4d2b9bb23b2c01992050f161bec6958ecb006648143c291a70a1e34c472b4d5383ea020c3694d518bca4fbc2be4d4fa84e042a6a4c01b1db134c606284c1098e3c541e591ad12ce0fcc6914d2ba79a395a690c3f516cd24864908812999b10949d947f590261e2c37d87f4985b26fc53981031621306e0d984de95bb17e421f47b78f8a1eda1c2c1e5033105b6294838482d305b40b4489b983619aa415cac717f2040c51147a785d6388a342c6490a060ec423f467d86e62b7a25cc2e706950f7e415877d06850dfe2948e2486db17e48eb436b8b460dfc1f541a591360f7c25c81a507be226c345848f269e06cc26c41ab8d1a1a2cada41a587be226c25f84bd034a06ac3638d4f1d8234c21a0c1ed091e13620d5c3df0972226a0d2c3df23e6226c3d3836d0d0a12fc0d581a50cfa12f41b58cc1091e330c26b92c31aa228e43658add05c6353418e83410ef6547c38c865f113a061a1b5cccd07be226c1b584bd1d82123ca6384d709b230b40d881b50762473c1f5850306ea33a2666c3df11361a3425cc48f09ad0f7e66683df113612f425c8d211a920dcc6954d499a42226c66684b9097a2b7c695cee70831348666683df11360dac25b83591a420e4c208840f1dba0f941f583b308ee11ac0da81c926661082690c359199a0f7c44d836b097a12e41b983750c92103c76e8503076246240de8ee708fd05a60b48026999b12fc25c84bd1a96226c2048419092e348a23cc4092912) (ReplayFast.packedGroup 6 0x122456a4d3b9a762b6c2428ad29a77121c2458d3aa90713042619435a90630326b8c5c30b8a3b14a2a8e6c883f11c420f4c999ae22ab24cad435132a0c444cb488185ce2204a6482b70d12326267ec6c9193208d251cd45922ed287667e844f14391e663cc8a41089228e23ccc44b0f3133d667a844b14393bfe2e2850d0cc215ac2f388090f2e1d2477f54878a22197c36f92048bfb17f40988440a9075304603547f8bf218b242bc63b0912215a7f1c15b1fc5518e2508420a5cb11349725457891220629c8c6c7272151060da8582a86710242204521a37a0dc429087469e070164781542f8aa615342815429a6660652a0cc1e5032922162aa8884a80f02fc0135147a28e1fa2a01c409269e1264a55523f82b60c7494188190f9a051491f481982b64a0c0d08818a7f30fcca3145fd887e45dc2fe827680030004006810a8f631ec43fc53ef8c7612143ef87d30c6d1ede24784dd03664d3a342c42f0f6e118a00cc0190d09192600c864888f3006423c4ebd80323af20b4c01902d1038600c80e0a61f006498753ed803253d29e9c0192b5912c600c84b0a7770064ae152e380324b8a9c0c0192b2d4dc600c95d8a6d30064a4d4edd80323b728d8c01923614d8600c9380a68b00649b8415f8032057a2d0c0190b414cce00c93328b3300642cc51ff803247fa8edc01923b5460600c9180a30700648c140278032009a281c0190a054c9e2579222a64b17eca2d45d38ba611b420a4de9851e1ff43828de8a5d34ba42a1519980624662449c59d11254a5e1a692ed00664a5a97cd2f90e9d4c262878836a5f31ea41fd48278402209a978c03306b94a662aa85f9286547360eb91cca3c3075c8f04aab866e2aaa948c6452a29146635a8518a4a31b1c954524d85d24f4a21ec5310879360605f8d80846704bc11952478d765642779c59f1de502f600c80bca47312ec97c51d1865650a26d0cda108414736356924c8dbb07dc36e451985c614628c5c2e328ad35de16a8d76a30b0c7ca57493983a224e255ec30d1579017605f805ca2bb0b248e6515b8d6a523a8acc0b72311455e12782f4a28f120c33b5145890e203a899c77906893f8e244934a9c67059424f83849b9700cc9dc4db3856a0acc3458c9983664752614c2010a82209a5f8c1e7261122662489306912b08048e892590451224e36295c69123077ca94488f895245ca446c1d900c60522445c24f0ab122261d28c28910b211431785fb05dd220e0e8926309161da49a287d9028a18da440c6930d16500c184409f8d66027a43dcaf91a7d21e62e2918b0bc921ce01a85111b6521be00c86932b5a3972434d5bd193210d227dc44b09f5216668b8ac70912342a42bc6af25e20cfa42ac31b15b5213e25a8420909b0064325864f2bb1211e18b8bf08cdb122c33648458d8a38ca421c6bd252120fe3648e22907b0c9c0ad93f8907717ec15c46378d5a135230ec6390c6e13b2165c5ef0596187241cc1db2a511406081952a87db070c1f644ff8626121c9b044fb82523b9227ac2d905ca052a240c48b1ff50d663668e2286af1504ade427f860a49ec0d8868923a9006600c827e86ab0b04a5c40198032531a00fc31d1b95006628084f509fe13ec00f80192afa006400f83551132112c4274355a85e007c1ac841d053618bc1aa844b107e155442683ef10890d5600f8019285e0d6420e829b0c5e21ec2aa889507de2242012c45700471ef41ae401f803e20f4444401f803e128401193ef1105008e00f84a1094a008c1aa88548047140427a84ff09f6211a00fc8791fc621cc250888c80334fbc1aa886f004a007c011801906ae44cc421435786ae1204257883a8903113c257885686af12bc42c435586aa52541ab8359088206ec349848102e6451441c84b5107b0d5c1e34839804a007c0118019112620f425081d106aa525434d835706b211040e183ed03761a4c240832b03661a2c9f7888d110a220444784bb02b61aa431d84df2542222c41c8869014e50a28a2c4a3004a007c0118019228a12b44215145a7de12b4899c889089e2232423c847113121ceac388729fc71134012801f00460064449c4a11085211e7f18893089e211a835c327264a21c2422c84520d620fa448c89110f641aea0c887386aa48e41c948718ef6492a437c4a1094a215241ec35506b24fbc9b4883d10e6113c43884a110dd40c62fd862c9fcf07540ad81869fcb18ec357866a9fc712844414fdd8bf64e0a6aad35324c521d6906835c8f2b17ec15a427f8f2a45343ca8357228e0d548a2827f229621d46aa83cf23091e561ab879522660d5c3ca915d04fe00cc28883630a221e541ac835722b209fc27a878b0f0e1c243fe9327206247dc887828d2a7e19848ad47958f2a144428791648f2b09fc1aa8357078e1e548ab83cf25da22043c093ed0f1a2614928906a8f2b09fc04280330f2a4bb43c587850df6469c04c83f3235d1e569768795281935568a58661224d21d6288850d229521860b1830484ff0d5c7f283551fc635547f68fdd0c1221d413f940710c121d61ac84f50c1209fc43a94411f8921d617088749fbb3f747f8851106b213d400c81fd1fce4eec13e92990bc9355627a801903fa09f41ac8fdd0a163f9c9238fc5277635547f853bb8b863fc243ac24f10e92aae9dd8aaaa8c31ab4a5f4861879e))))) (q (q (q (ReplayFast.packedGroup 6 0x392476a8dcd03ea14342b584510c1e371c76d8d710a1a0da471585e686d315ac0fa834f101220343cb878d0e4e469c90e822d06d20d9c6ab863d0a4111461a785e51012204439387c106ce11423c9cedb1ae2371c3cc86090f260fbc7248ed50a1a15ac6a84793898e065c347869d0c524fec75f862d0c123b6c6b88dc712f60ba49428e27130a1e4c3fe85e50a1a3b524bdcdc7098a131c4f0844b181d1e6626084c50f320fbc1f88d6d04a225ec4bb94fe8f33131426387988f23148c39343db87ae0f3c1ed87909b0f032c41b4d838a520e4a694c3930a521562653c4f30ab116ce26284c30b65225e75494551cd1222e0a18a9a86bb0d744ee43d9994e112c50543a3898213142638cf519f10d766e384c1098a2fd42258bf8832f0f641ae83a31d3a01b469581cb038e06e40e0841728aa37cc7328e911d16065c29ec51124b50f661ae83a31b8e1a3c34e862d0a7a0f640a5453d86ba0e8c26284c10382072c0e381b91d22371c44b83d99d3a371c20e82991d3639947438eff1c810e8e34e835d0d1e18b40e381b907460ae429e43a386ba222c1d185130d3a1a3c3168f97098a131c929839287471a74347862d015a0e8c11083d902822702445c35d038e1a3c0dc869d0c5a368c6c18d871b8e36b430a814b0372070414c8d890326366c0a2817d134919ce3c586fb1ad50d76339868f0d3a18a434b81c1288e01b469584c30372064c260868f0ce21074a2a84b5298219cc1d180ad057a13141ae8da10b823a0469480d91b8e39b473a86112a590d7626084c501aa0e6c90d8ead06ba3b22339cd8f0ce60a54289944700da34ac34b868f098213140dc81c10986064c6fd8671096a375c6d084f91115375e339944729820a5415e8dc701aa3a046948df71bde383c77f8dec9a5334a41ae8e6d1b9a3b54aac8e4886bb371c1ae88750f1605f43848d871062375a694cdc71d4634a419e4e819d765354a6d4dfb838e131434e84c705ea0aec9298d9f87263e5a6c7c6730372511c0e0819305da182434b829506120af4a608d8f1cd23aec2e294c69b1f53043048dc71b3e13946fd83630f0e1ff46c78e8129b636b478780d902860d826c7c4e51b8e17142f48def1b1e39d40a189949bf73b6c2e28e6c9b3f530430484c10d3a131c6cf950f1d9237ec6e6814302fa26644d0899d108a5132a87cdc723d23a04a6d8de71d6b03640be88748ce7144ca238dc700da34ac34b868f098213140dc81c1098607f4a608013002e064c75a86090ce212d420e8da128aa1704a6386731c2647a46fd46739b8e5354a968672a9ab3a047928de72ab2398aa63cdc71d4647a475d4eb59d6a4b4477ec24924913ad60e384c50d3a130c17982bb1d4b50dc20e4d9f9b8e367c8f48dac9c77515471d4e45898213148d14dcb8cc245aa6e3d4d51b8e372ca2a8e809b97371ca63944704fa391475292930a2607f4a608013296a3ba47098efd1bce398c6d68edb069e010c06d817d1aa61bcc6e54ea59c8a371c75283a3006205f47318edb1d2e3c92752cdc71bcd391675d8dc7a98e511c26284c32a1e50dc75283a30522371c26184c5298e511ca8794371d4a0e8c1488ea90b860d4c0568509073e39140fa95150e4e1e04751835f1d6954562b58eb4aa1f535473482911bdd3a9613e8513298e07f400994b52526511ca60950f05223aa46cd8ea31b8e3a941a980db0a22010c1b187811aa63912a87c27d298e4a4ca2394c11bee37ec28883630f0a469c70794f58a2219846ab8deca98f531c13e8e9d1d0e0a446f9922d07455356a6394d5050e0a14a6dce1329b610b2a6ad4d505123aeaa70c8b71166112445d52f580264bd2a6dce531d395356a638e871bee394c1d154c784fa5354a63828f051a48b46fb54c7a9aa09f491694c71c2553561d1828f298f0a2c75d54c38e121e7292dc28924b55306a608035005e3622a60cdfb005a367aa5cc511054221e2a5ac4c5098e52a2a57c14508d300d4234877ea95705141b054a98a520e323d7c4251df61ebc718549b84a201e2a4ad49505b20b4c505549593660b5459a411f806e047aa41c52b0ab5511e729842ca82b0e7ca0a535989d645aa9a0c849078135a61ad80351ad1484e2858ed1806a3b4243ac03510ea043277dc425237901b624183cb00d939c62e294869b2713142618e7d286e3bea69ac5e709d646d2468c8d911a212144694d299b36050c7564c9999322b3233ac44b1a1119ce7368ed51dfe392219ed1a1006a11a20cbc143028a364a0a6ce71084a39ba036c06d0d2e1a3c241867480db01b43398483098206e40e084c3098e34eca239483070a065c07c8db908960774094833d029a1c3c3bb89672426093ca4d93591a520fc44b8433d898601b469d8db90ce6520c34782bd05aa388ca4d406d890613040dc81c100da321c19e819929290cf60e0922480db13043398c0700da0cf44b5406d8982130c69a863f098e348c2628d2d038e1a741288247049a34f45d88cb916ba162c057830d0d720b4c036944518aa1dcc39f8761047a4d048e4433d8982131c69180a7098634d40ae83290ce6301c2628d2d096e52a41278cb916ba0c340ef82d3067a1dec0d78129146152a626084c72897348c1f98d3c8ce7120c0dc81c10ce6512ca4a549b996e121465f4db99b7228baa4ac4c10986523e69d8d411a6a) (ReplayFast.packedGroup 6 0x1e0038f0289cf001c99744c7800e50a2262c0071d11111e00384468987001c77544c1800e173a25bc0072bb510b60038ef0873f001c79042a3800e4842130c0070ba1092e00392ee81df001c077420b800e4cca102c0072661073600392028397001c91941c7800e47ea0e0c00723fd06e600391c6832f001c8c840e7800e039a0a6c0070d4902b600381cc813307541878ae7249d01b69dd862c800b003c0028098800f131c0cb80ad040a001c9fd824b0066371c0368d2b252605346fe84171ca60a6476f8ee11d1a3ba473785cd04b1053605682050416092c01992050f0a469c0a68df729ea384a0a6c1b9029a065c0568205000e4a4c14c8e7483730534130824b040a00cc10592050f021d240568007032e371c0e581c7037207043a6829f250a0a8c729882d1c590a8e0568e0484c302b4702806d1a56105c77a414d873e0a8c12582050066082c90287810f1a065c05680072526131c9fd806d1a56098477d91bd0b66105c14c814c873f0a8c12582050066082c90287810f561e5c0368d2b1b160e7c20b8c211d510e7e0fb824b040a00cc10592050f02143c056834d1bd6384c29185c5279637b2151c197015a0814003804f0c1e091c73f4261832e02b41028007252637ac14c8e1a8417065c0568205000e1a3c34e820b2526394c74d862d1a1d096630a91e8841702b47074205815a065c6e3806d1a56071c34e84c71b62105c6e9842d1ca64a4c9fd8dc10532373c6f382b71b7a4a146da82a10db65722056c24b006a0814902878b0df602b47318de7010635ac75d4205815a3c920f9c29f250902b699681f31b26092c288803506c61e1c3fe878b0e121e043a480ad0a72082c0cb805f1b8e130426284c30b8a14f406c88731bc21f6c130952d0bce0cac12c81d10d5248e441993c1239a35920f9c4c5098607cc151839f03ea15aca1c824b0a2200d41b187870ffa1e043a4878b015a14e4105834d1b8e171429e80d91bc254b42f3872706561aa41029239278220ba1cfc1f30496144401a83630f0e1ff43c587090f021d246e3806d073e171429e80d90fb609842f381d118150e7e27382a38496144401a83630f0e1ff43c587090f021eac05685390416065c02f8dc701b6170c8cf953f24d637a4a37952d03a2196c41941f3873e15140f984b70cb61a5c15144b78496144401a83630f0e1ff46e393590bcd0a8e330889683e707cc1258511006a0d8c3c387fd0f161c243c087490416371c25b85c50a7a03646f087db054609842f381d10656080c0ba92f7252e504c3b44545873e151234bc24b0a2200d41b1878b0e121e043d58787015a14e4105819700be371c06d85c3233e49aca37952d1bd205e441945b789d6179a2a2c24b0a2200d41b187810e92065c0568dc7265a385c942829f26de139e71d8e50873f092c288803506c61e148d3878b0df61e043a4878d0f2e131c0cb80ad27f603e46e384c1098a12dc2b580830daa46b4116916b065218f42d785b7013a026411880a502f205d41fa83f30c1e352c96b8799083a4dbc4c294551c3502b61258035015a35cc3c291a70a160e7c7928e63074716d48d6439f815a092c01a8d730f0a469c285820b265a0e7c2a086111e1246b472a439f849600d40568d730f061b5c285839f1b8e150ca9685b50b8a364a105c20b0efe092a105c20b074618247228f0e88670b8ca0543a38f061b5c12583a3015a0e7c2d243a38982131c1d18b8116d60fc41f788f304a22e121d1c20b0f021e34263819727f64a4c3c98555098e1304aa6806d1a561a5c34781c10d3a3ba4316829505d20bb475d8309074612bca9e953b1c720fbc4c2420b8496065c6e3868f0d3a1f04949820b08661824316952d052a171473e4433898213148d18f0884171f04289824b0a221e148d38dc70416139c28a84e90afa54b42d586090ab1082e9968785234e082c27585c5236a225a105c24b0a221e1c3fe87c1265a144c3c186d70a8a1e643c087290f1a371c03684c1096e130ca9685e70c121aa432b880b0ad215942b5880d1c2e082c10691bd065a04b42f787e30ee21eec231843308922de2406c1971dfa183a405c785234e1e04125834d0982131c2be872710be0fbc43147c18f061b5c2a28799049602b41cf85a5259a1f022a2c24b0a22065c5228051296a145405685450a8e16d43e0c6111e111e666bf824b0f0e1ff43c587810e9200d46e38ee1265a3b7ca2a8e6f0b8a14f491c93c12a591e4e26084c7169e2d241f783f116a20944472460f809e4b421d1c1970d1e1a749428628870f349c4b783f11a7d092e1258ec886d30944aee435d825249ccac2424b832e1a3c26084c50d3a130c2638369070e3afc90d862d0c5201e4abf835d05d24a14713860f0746287c4f689b3084a0804762824b138d183e347869d098a13041b4921b0c52065c316835d05d24a14713957f00f2131c1c38ebf0986340c6268b4f084a08047628ba704971054125852189f213cc2ad43a385d20e8c262844b1696312c1008ba5049637721aecdc706b90da63c9819700be371c34784c1098a1a7426383691822352c51e844d1aba18b4314884505da0af429c8d5b16ce331435c81db068a11463bb873104550da676d8d71032e371c1b48ebf00a252d405685090c22179440586d7282a16d476a43698f263b6c6b88dc707aa)) (q (ReplayFast.packedGroup 6 0x3c607880ac97b30b7c4ca8bd884d709ac93d5111a8221fec8d7510fa20a3f1488a910f0a1e00cc2be87fb2821443650682c713dd3bf65338b55063a2cd2531c48b19e5292e5318a4a988f311c50c4bd985be3bf45044b25964a270a531d4e7063a0c3c5994a4b94ee298c532499f97b22b1a40cca551342292c4cf8818a1971aa42ef861a98ef2c3c5c1831f14e12f6668b8a23189a2fe4a798c7c908f211c5ec4abd957a31da849d18308853c961878c809ba716646e94f21a8ea282a787c1dd141912c625892448ba7174c2104f09950e2f8c18e8bfe9e0711b420e4e1385f6384a77ec30f134d38067008a1a9df74c548a24045890e01126adcd5b02993bd625881c69de302341dd4eeb8aa2140a774c1d506893b8610090529dbf19140a64edb83ca034a2e5c0330b95368e3498da29dab123c1dc40f5866603d2764c50f2b0615f2762cdcf2912009c1d785029d7f07fc10981cb9526072a1c5d4590a5252341c54e058d8a16ec312882e883f0534260841f1c0928e651c8eca9d7702340134ead8d121a542df4ea9a96e16fa1e7c3cf14160b845134ea39d4644a2377c5090ddd3a8e7b6821f20b52166828821f1ec11fd642c87f5159a121c6884ea183da034a74ec199033600dc9874e9b8376023c8c040978066025c9784e918616059c4bd927a8fd714743f54e8d8666460401380ad01e20aea3a3c0af0e8d311e5a282cd188d3a2e356927e82bf07948f1951d2582034c216815e9d134b04a0c40098a1600242a14e87937a2cfc1648b1e9d03557465c4dcd9b9a2cfa73ecb771386112c5c14b4b839a2d2a73ac201250d39be35a94d89cdb006c1c64e0f968e383c5d14e6399d2398c6784447888e575c28147eb8a161faa734c4f51cd20b4c16d8a169cd339a40a54dcf8262373a734c2e505c2276a732cb63166e2d844da8b590d524b92731c44919d939569bb8b369ca344a48a090d127ae4092724cf771eda3cdc9eb8f549c8b1a2ca0e4e4185720aec14a82f69c77009c71cc0e701de1072718c299083938b615c9373057538aeae692ec9c4f460417a46ef843e1bba3f5c7eb0a85387e1e084730795386e04681690781385e9c592049adf4e041514caf86f6009a3c7c44f1add15b682b910d011244421e7c2e505be32ba044c56d01120f3c3c783d69c27050ca184e0f84023122702c5730ca538062258ce89bfb486c6d6855c9bf700bc9c480669bef0ccc2818d0f04c252c26f9cc070fd22f92529ca53142537be302813705720a547654deda28644ac813853d21a537ae8318f75043e44fa6f4cecb071245da16bc9ab13620b5c4e0482798922d1c6768cf11746209c50d45d38ba61072303c5270c0d269e4ca89a69bcf284ca918cdc9bc328a45058999003e28823d9d3c70f66549450647b38f664f0a6eec9190bbe25f26ebcd0f0575374e2ba85029b9f10342204dcd9362112c59d4dc7881e12d26e0c64f0c9650ba6dec9cf29f62f226dacf9726f936c6358862095df130420e415f8162057a267c4cf091612145774dad8a52575a6aec331029a06e60dc8d5c838b1a7c0e284449b4715d475e4d9b822a009a6c9d4231c61363e3498d8e956b122c55a4d8f8aea343a6c5d4431449362622591849aff040c96c4d7387524622650cca1004d35c62fd82e9193d35b635e84b6964b0b245924d6583ae074c47742b1856205322fec19d0bf9357632585029ab73a8430085029aa327941688bd49a9f0fc46594c4b9882312c66e427184e20c2432785029a974dac9364d2b9f8a18447e347b38f660b4461e4d0f8c0617fc281497792ee538262dc57302990f661ec8caa8bab17543294c4b85a2284a610d1db17493046a27810c981f2e943498c9e98171afc9c08670974b1af4338426984d2009a5b3d38b23f92d2e09c80ac95cf4be46f046ef80821474377489b82b618ec44d4a45a3b619ba50fd3b3029507060a981c093c300c438386f92501271e66482c918b5155e41d82b90a4e155a379d3cd1aa61bca4bdc26104ed225e348869f0c5922062e190ca90e715cc1e0486384021abc163885faaf20d123ccc2c704021e62417c331109a0532416c0311a9e5042406d361004e10541d6c169075a023a405c32f0d9a0e7a3fac48b090a2b120b5c16b0f83059c01347b385920b8c62c40f7825e03da3d5c0cb1eed1e66114957723951e4e766959e8ea33af431146dd84c62202022c63f03ae113cac287d30f86203c1a8815b08ce1f5438a87610fae1d6419486b31c02387c181830128564d2c042810101f61b7471891930f6601143a8936d0e991a3e2048497270d02f605e82428a0b141414a868f21a5141602f8505252644fa347d1430b8a00e4039827d0536409c89585112a5a00d430483630f021d249b7829f049a0bd2282cf75253613bc28290630d1e48d2282cf750f2644ac7ec90932536141401c851d00664bb43c0878b0f061e3437d86d7279a150c06283f300e6261402891308f27450c30891388db70fbc45b46a5805e1fd234ec0d101591a5e9be812f08291a3e02780390d1e578412380728d1f0aac869829f228609f414d902726de1d3c3c491a12255187e144936e8ba31f6c90691e48b9f00dc0cb45cd889e1acca399195267d16ce2a082e50c3d15160ea82d50319148e0f3926881eb181409b945b01ea009c9b0816b0159) (ReplayFast.packedGroup 6 0x3a6c9a68278839f00e491e8073009a073c17a82f724fe37246f7829b03f61a6c6c792371a9221221becec921c645942e8903a839f00e4039804d00a24ce4025923d00f20af402f8eb906fa0e4414a829b03f6308429c86250aaa094c9ab82430d2a16842ec83ff2a46103c4b3937b251e073c69b8b5729be3484115552380f20e442aa825326ae48dc6a49234aa3f00c471b551b80f2211412951c1a78e2e92424cda1109121ce1e583c708e221ca576ccf319e2286c6518ce923822ace6798ca3063a2afa551c9a728ea21a45518aed06222acaa8acc8d197e0c3c56d550f99da1fa465154ff86360c6456654f599c6121466b49e393c634129ccd3992b422ffaa79ca4b154e150455454e7a27216d489b5435a47650d497a54e1990e0c446a0541da83a284aa6fc94907e632ca754c1530b7d357e2aa8bad8d8a3aa24bacbad11f903c60788975130e0fcc6af497587de0fd44ba5435806e06440c784e6980f50d460354db9c723682a6ac0ef2ace2d2a778c1691de1531e65a8a0d089a32f2a60ce39169552de31484c1285d52d608d80e09a4f349c68f844d1455324e18e8c9290ab21545f28a89063a30329c5c8af12d6112c4b45321868a4e2a440c5e5276222026f9d3210cf1215642a8cbf063e2aba42ac31910a9301e4ef8c03180e112c6f954b3815a38e420e843916954496863874d2249523625083caa8eb2aa455d546fa9be1082a2dc15b08c951561ba8a11874e140a218c7e909aa1f5c38787b926ca10c4508541d91560fc4507526f837649ba591c4211646107251fc6db07ea28fa6bcc5fb1d1909c60b38270963b3a1ca2e83ef163909e62fd82bb05d209e494d4d638d36363a582c14b283a052c58282d1135503c64c58d7907e2358a076c0ed01e110e621c8390a89f350c65d8a33266234ba57dc6c715f5513617b82ef0d8e512e2fd8628857f26b415f89b0a8330594a0c541d85ca5072a0cc49b2831511e58582dd136550e634d8622962f0b6458b5431923a229422589189dbf308c4f3844b183139ae76f89df05be2f92424c41d084239ac2358848a85b052c585854117f52c8e237841493f3316c1df42c1858227e2161c4f505862c8a9faca331a5e11346a153219cd6107427e83b1082927ae16c82d3058227aa94ac5710ae6071c19c526989224a528ffca0f142a0fbc5094edf85b20b4c50646c38d863b7a62dc57118b5464646e8b1107ea2c3a4b3c96727e9304e76e8ecc92cf259c4b683f11a492d5e5ab8b5f07e6239a48bcc132bbe245c1f7891c9ce707949344e69a32252548ff8be285af39a416b8e7305c652ca739d32116852ebe5d7844b17612e667398b98a8573804676542981d2546a36dc8b90db622c275cc0790072489c75c5423aa922d72a0ec2cf13ad506e4578a3326b30fd451851bb9a7a28cc8dd8d2ea54f302448a83f5180d111e9538446a06f07146ad49fb85be0b1c4fd4ca182d211fc0478ca09fd73fac0be9036964b2c9462345c78bf64d1219dc33b137e4d645a0433b8b8e0ceaa0ac4f709e2156aa09d43b1d9e4b8aa08c67b1b41502ea9c8b46a7f3180c3028d0f074e0e3275cceb900e54fd6a25896aa797198498253c78d261a243144d379a6e2b5a4f0c17d13c14f0e19c860f1a1e39028e0c6a923814f06a938cec9a7334e49994ca789f2329a58ec9b7163a0b2459c53bb935e0c444e153b38ba6071a9b3d367158d31ae18e8c6aa7170fbcac952a590762c6e8868b1a9a4355dca944c3398660c3c54b4c8f97960c5c5cc4af187ea0fcc6474ae395c623541f88af091d323a495288e927f234829c4cedd07d54dde5af88e707ea2d729b9cb4719e215046774d75806635d29b7cad7159e0fbc56a535985c62e121e7c3cf2aad4cce56b854115b14cc635a91c0a65f2d844da844d16b14cb66a38cbd063a2b624b7c8af12de11344b45237802e48da98ac421083a123c20a4d399a6e15046a38cbd28ae34e269bcd451976515c69b52e5991632242a08b28a4df06cc0c944cf8992133a417c6c5105d0e8e28383a2a3830b8c9724e97850e3bfa41ec1d51079174601a85d085971ad4165464b80663a5a29dc03b0a7509ae325826a99fb075c8e0443d85d633f21bfc38f06fd04c6098926e80b3016421e41cb83fe072a25fc1d9097d4b5e25e92d6a0d7122483552db83a24b6a490c02f124120f625d883ca61b15aca164e1986563862336c6ad0cd946ee0ee91baa5f34c348bb45cb8a16172a219c44d08654bbe302945aa59b4b341f88d27089e28aa966c8af089e25ba940c9491a9e32e28f7d1ef16b92ede5db8a7d062e2e5a93fc2f51a9200e491e8e271c8149ce1728954a4db41e487e91178ad63b2285fd115222e43dc85f8eff210145368939099229a452c77f90d6a4b7107414e8e15247305bca1b5235a42213f46d05233883a108424d84149c3f387c1e35211878e0f048dfc497079544368df910c9aff07446bf520da8363a32901d20314262fac16c8b3ea407480c16a82d31379480e4f282df161d47fe16f89dca32b4fd4a11874c94a7294c8ca4db59b6a15728fdca0b02062ab28e6c88314d5471e17082df1481294e52982df05ca33728cacb3f17020b8c4de5191a92a2c2a898c4b508de1072887ccb915aa321c7378d3e8af746a42bd4633a21e18cc88a4c638982110a625cc631895))) (q (q (ReplayFast.packedGroup 6 0x5c13b918d2732363a1d5c62d0bf2496a160c059049e0f3c1e592b5237e12bc2898059049e16ac1608a091b1e308450f42c180b215742948527078e0e741e584830b7a093c12885ab03f2311c5048d8f073e37f4160921b27e2563c31a81bb087e4ac48e583ff2606257202cc555049e0164aa3863300b20e4c2a585550aa216ac6238a0927920dcc1d58805054610dc20c46338b562824605855504920e4c02c93c90b56311c2de85510b76152c1d58373100a356c1bd825b180e00ec8fa81150236009c1db84b4875716ac2aa839300b2311c2a885bb0c664f241d58da31add18ce7b18fc5019618ca1d5c5bd0b7615442a582610aaa093c12885ab27920dcc6c792cd29c24a0202cc3cb04920e4ca2c854b0aaa15442dd85bd049e0eac40f82d70666096c6fb8233078e316c1d383af00b20acc131853b246928268828f63222a4c348404261866235743498dd304c249ea1d5c4ad04920e4ca2c854b0aa216ec2de83c714120ccc12d8df709fa316c1d383ab27f20164009801d056610547189226941316ac2de85bb0726093c6238a089433143c3524a09878e152c2aa85510b565214603943d007647d413e8115217e3394281826b1b1e269e5528995089e2aa24cac995134e28641878a089b1f49b48774ce589fa0ebc6578d8e980f2bbc20e8d8f180e140a623c0dd1c7e3a649868d9095532aa46724b25891e482a4fdcc4713f62c926e3ca33115e0fcc51541ed859e27ba05ac1ed0169366e34985f51ba50b165a98b19058a2c2a6c7c5030c0e316a6bcd2dd19f934e61f580bf25a134ae68782b8993b169c64e4d219ec6414c8898fc5220a087c7834c9d8182090a64bc8a111e60b8c4714c59859a3162646cc9d19d9301e21b8c5a90b321648834bd180360074abd8006976b343c15a40238046115258bc00d08d12a8ea589228944f00bc03349f18a16143c88e49eb82fa04224f0d0851e8a087c82249d7974a1a4c9c245e9a8b20e4a2f1c5e909ca178a4bfc39d28b51e4e08e8d9a8edf34ac7e545058f864a0a16ec4ad08410b0e16189c1058a26b2161c2dd05850afe58b82be89eb27ac27a89db058e275a27ac2df059a2f42218c3ef13e10fa6244897e80af015c96342db87d213d451382db13b9015e8ce917f087e11042998056826b096c1089459042604d4aeb43f99446018c4af43e9a88e2d4a19fc1eb0d924752160cf211bcd09e627a82db0581073e76e83e4826327843b7832081eb0af407a83350d3e0ccc0e486a30d323bb417a82ef174a09f414a81fb2756546c128959507d6037430481b7037e064c0e783350d3e546c12893ab0d2206dc2c18af50a720cc402f8130839f3adc6fa93d71ccd04c65528aa71496491c11587330ef24c8207ac039039e0944067824701ea0bd417b829b03f604c42af8339194e0e3c9e193891d3609e407a82f5039e091c17b81fb04a204c49e1829b052a04bc6538a391b4104c607a82f5039e091c17b829514720a6c0688039026250ecabf84531d9e389c0e68dc9164504c607a82f5039e091c17b8295147207ec14d829f01a2033c12880c500720af402f806f1a420384098833f09924a8498e86a70d161a243468431079a0fa4766837506ca51647468ef30766140c2ec83ff0a0a0fe473287a11a721d2481291410c3e4342282c05f14961e4c11585051546531c39981d5226510c60e7833f257a4a84345931d026200e406880f505ee0a6c03780e105ea0a5469082471472094415e805f091e301c218805f1a4e513c73294c7288a1ddc3bd8731044608ac0ff8541266639045da8c9729c604849594c0780be2a9c525879304561ccc3bc8505298e54a40ea81db13351e4e5258aa729e615046724505a5ca3fb48709039215e458c0be951e867f04c40e780f505ee0a6c17a8295057a0cfa218d4e7289d0cfe01c80d100de03846908247147207ec067825100be0e441b29459067e0dd471c841d0842174c01383ff09063bcc68785031c82371c09086710d4e10c49e494e7237510c69e48af500be10c4972910f271a2b5219fc38d09ee4df474d82798772070620e846b084104c60e780f505ee0a6c17a829503f600e4068806f048e28e40678391078e51649fc8e41241a04bc1d4838d09f2368207ac1cf01a2094407a957f08a6014402681cd267204c47298521164504c601c81cf01ea114c02894810f26013499c80d1039a55fca1d937b04a24f0470f84f109fa47dc59140f5839e01bc068937b048e033c1288039057a04c42fd82e92536489caf084ef072218a472e80f51af20e34353802122e209e41d483b3038203e408f91b10906301c19f8cb9197e283493a8cb4867f0af419f87770ef61cc43ec82bd00be3234a118505045616d48e18a32991b48bca738d3c980f32346038ca1aa2632fa646cc07109f0c3418d8c8c838303844274131839e01bc06880cf00720bbc14a829b03820e3c9e391c124f604c40b494b282630e3c070937b109e0f1c6c781311d7652ca0e0c039039e034403782ef053603840fd829526f6091c06782510722189c312854d038234dc75c81690c92053493f8ca1252a3c2ca17847d0826535293fd4ad078d3ae61c8854d01c24dec42783c71d8a363e1e394d5083934de6e0927a99cb51d463a831719c93486a7687c106093086a7f8cb1063e2ab213cc0210072) (ReplayFast.packedGroup 6 0x1f02647cc8f14fd404648e84491231402ea548392918b265403188c49fdb03d41cd4afd95fa4bb27eac69508fd27d64fa955a9ecb1b24036437586ea4e22045c08b27113cf64ae883a938f3cf44e3460189123d922e3c2e90b8d0de630083788823126c20846c3865e1b0a7b5c6a92a0908261448208897712ec9f7489b8912226a7b2c1db247d3d8e19592d690f3144443c4d4b83aa41aa2c4c2bd1a95161e2c385890e4d274e6d489d29ea725746954f3d85c6534a6d4c3771ae530d6346938e95c730d4578892491a706ec0e18da883232b8c46983f515c606444694f258232044c0134eb192ba0ada694d3bd12910b0e0ee82c289f313e42ff94b083d307a498f4b03981a2f941888bdc95fb00cc75849a987220e6c028923a928b26a458182e315f92366694839a851f0a3c9b1427381da09ca21fd471087d0de61bc843e918b545c4628945061e2362791cfd501963dc2790d1e724a6090a78bd4df197505866b782f4811f058404747ab8f563f6a784cac71586112c4cc40bf8cf2516405f4f079dba4622779c3ff28ad3bb621f84410d164d2276cd42928213b3e00b8ebba80a13e4a044dbd8296300c22689de9ae702ec1f54bc3866209ca4e9c027017635ca4a5c94b12a5272e2968e24883310640758414900717b440149419b7a25044e589d2928336f4a7d8bc2927f24fc1f789409297252c4a84eb988923062075c0eb08413ade17594d699230fd41f88c909d53018c76c4a8b9516230c1fa8a8c9d1b3a3489d903d050a439274dcb891702122c53a4e8d9d1a0a4414490cc9d1b404414390229cdb00540fe49cb8892113c4e5469789f250dc34b4219855608621f3cbdb17c60c3c54340bf87ce0f9405f95449ccf273c0318afe81cb50f490b80e5057539960de81b5032532660ce841c98d750a415d4c39a72a30e4a7c8acc98730c7c1898c80957b326461c8c6b05f20c5c64c4aab995a346c18e8ac8950b347418f8aca908f211c5428aab1579252e1f783f5129538c668d8d1707de33fa423caab108e2a12528c8e5169e0fd45a84a3d87e6331236dc6db147a0fcc5284e278b1a1f8a6fec3f5099d301e60382ba8397072c0a640bb8176501a6fbc2ed04a537d65f28aaf062631b26f3c30d153d2e6e91c91aa919b45b467745a9973622fa0c8c3ef1199063e0c8818f0159072e0e585a890071ac44018db09ba754748f192c103ca4fb40564da9811e460a6d1c0831241366e8c082ba9b2f020c35240bd817a094a6c8d4bd086927b64f68063125130e67928cb0973723d418b88e096674a2407a413182fa04c2570cb9b1666080461c491397f62fe41fa891291a72b8c46983f315c1363e9ab917f193935be17380f4999332e4ab08ad4886f471c66482e5086d35769258b389ab7255c24588c69a43121c96a46198d661862147cd21051e0a0c8064d21a0520a0486a4ce5806a00bc79b4c979de639b2631c2671769311e0d992a48ae715cc64b45f78bee366a610c6c5105e130a603c1c303f23a6a592cd971b5219846d34b0583c218da576d5032a22231a572cc211e112aa647188bf063a23d250fc56b27c928268d4836293c31afc754495d83863a6a46bc2870522402a208c4111e2d20166ae869325d50b0e0f081d7113d09e61618279160918ce46b83f115c913d60318f648757120c3c74269aaca09a493d405987560164319824912ba093c40243ab8b56282402c86330492257409a824f09ea486c365927d2596094466183aa92bb1b143159215096e3afa42cc24928b1209e13d8e151e4518ce31980590ceb1b1431585be8c67093c31986752596551a319c675259601641cd85ab0c662d1a33ac24f0cea201627a83ce8ceb01642d584f51a4254d4319c85913c227c41ad8785234e46b47b49057043e447227ac059073509de8ed9244836f4eec4d8405984ee06dc2aa80590d96093c27a4277836e016412482771fba48a213bc1b700b21b2c2c181b3107609242aa825124a209da2bdc4db1649022683c90f3209e022487842619b5a140c75e8c62836f016436584d70942093c0db82d7198649f412788550b56363a0dbc0590d96135c2508cc324fa093c1248251036e04d4a2c8393075506de02c86cb0b0606cc0db82b3053209822b9c57305be49ca2b9c8ab05c222ea21bd1c7141d09860db80590d96160c0d982b328da135c2478ea4836f016436584d70942330c2c181b124fa093c12885ab103e06dc14c83051b1e292c4ca826100c63da47b58f531d2e3d12130c8c512e106de289824f00b21b2c26b84a11986160c0db927d0b76092421b854b0726301c14e841d04c2385221bca1b1c1e31246788ca3156645721d5d5cf15d90b0e1618b048583143c2bd8362857f102c20e4277ab9e0eaa02cc2510492093c02c8277057e16f421b84f5058110de124824f00b209dc21b942b04b62c6a27ad031187510de124805904ee10dc09a942a886f0924128942b2b9e096c1d5ce0f1e790afe15f95470583573c7b142bf8a72486c12d882684ef0b042a785bd00da09dc02c824f049216aca3f91f505324ad408d9255231a30ec5048d8f07b2563c64c8995063a19d213bc5bb0b7a093c160854f00da09dc1e38573096e0eac0b6c4f5057e4eb202ac05502d909de160854f0b7a01b402c85bb049e16ac1e38573096e0eac27e9227256a)) (q (ReplayFast.packedGroup 6 0x355a4ebc59d06e60e441f294890aa2152c50848d38352031c0c44897a6e24f1a44ac4f309de35ea222c0392b390ede1db844482c309440b0487b873a0f1a368c5c501b23042353c2df06891a5e0ed844d0bda0b8c9f14477859a2252222c373035651041f543b786e60e06346869b28d50dfe68987e91959078e805839a81c321cc1e391d9029902260448097871e4fec1bf838108a5022604b808903c617ec94982470c1e03820f1c2eb01e9025e23b80c5049a03d422285130072025c068808926f609440f1943b282a1d44a1541e3819e022404b9293049a03d423c89d701a2091c01c937b08ee14e403788972b3209a41db84fd0bea18b435381e315ba326c20983b883c7078c02f9423045638e43998b4b0ef205541a2955d0d2d0edeacc82692a62225ca1785751de202b4a6095312b3215d44eb8add230638541db829d0236105ca47905d21f111e6a9883ea811311dc062824d01ea0224222d1151f8a4414287803325da1e2c37d93cd210102261288ca7019e144c9c4949d088a09342af80710672025c04486d1279240dc3a884790ca6566c9a64089819e034404b82510abe329c19c807100de093407a84450a26156495b92a10d224e2426c8ed5048e183c23b853900be38e4013934d10f64fd499794c7045602247a9872f265a30cc5db873f0eaa477243dc8d32485149643d844f1bf1111612680f504a2157c0388477012e033c289931d0caa094419c8ca7018a15649c48527088a44547e291050a1e00cc9829080888b4f24a0184450772234a23bc09708ee14924d3c2511bf20b7ca684477812e269c2fd8476934f091c30782bd012e18b43648b1b040e038606880971076013415a862d0d7a4dec01c82991e7a038478584208a4b0934aa34477849a2c6a21dc32f0666207a103ce6b166e26d416a8b0c812f0f1c5da8207134e38ec21d809708ee1492574d3d3174911de037807101a2033c20e8ed91c7211dc4068b4b087a03d412384f88a4b38ec5da843b012e269c1288ca706720f0423ac0211b4110ee1288ebc812f025c99c804d00e2154c2a68ec4812f45dc71d8bb5040e269c06880cf04a20ce423a83c1015a01f4742843b28c60b7412682510672031407a86d1103e025c57482f9083e1494aaf4ae99e1e405c8778fc120f600c45744097a03643f47e4817d012d3c3e287835b0f021e2c3cb86fb1e1e41e47ce8d6b1ffd3c3e2b5822e9d0b269c20e4bb5892e269c2104207934e034419781bf0d2203d49508193040d269e7878bb5065e1a4407a92a12372081e103833106660cbc95a8897103e269c7424bb5849a2ed275ed43b282a0f025dac0d1048e183c07a80cf01ce3c3c01b8e3b0a260a641e583c722322ed488d808d16963af4a0b4097a212025c7e4511b9c3e082a88cc251282a0ebc03780269e1f00dc9134e3ba31e3c3c06783eb00e2034403786a31c75295612680f4940b0b649b249a1934229546aa8a04a2272e0c5968a711aab35549254f0f9666033c1f582512a62157a0f1c1e31972076c51841e383c63c3a887c77d254543ce0d595b726d2154cadc47b7891e10243db84dd0d2651f2811c28926fd3fae677895907e6339a061c04b01853e365a087e916fd1e8e67c80af174d1a5e6918d411a5a31545d88c870b2a02bc31e8f62822f107424c86970f4504460f281990222045c0c74a87950e3e347f54a87a0463f4c0bf91348f972fe45438be30f962fda872c43315a143060f292c1032514b6296952ea17f32b45648d0d003e346a857c03d23d52b0e5658ac3089a2662841c02d0ddd3fce0be8fde831f4d840c74de78c8e1b0433843e787ce3fcc18c8de6a0d7191c5d2505f8ad6374282ed0c12106446c74b91188563016c013424184820ac282bc61720a7414c8a9850d22a1414e283850922a93e9e7d3902a9fe753bc55648c5a31a23127d3c29122a937462868dd09d733ae40a54bc384a22f0a7bed13d1ee2087c82f4f11896a106266cc86f1749328634594268dbf144436f4c6b9f4e3fd474b8fb897a342d47f9904122d243ac0189574978747c49e04ae982fa487a079c0f308ef023423b9340956b071c2af48c584d6140a442d1371ede087c82e48598bde53f2427c48909162de22f4c60f0bd105860b0824f110a0bda422d3811d591e8e5e8838c8bef44b48638289203d15f64278ca086fb018c25f4277956a3362138c2c315d1097e8298fd682c307ec422854b04ee155414d841d08420a5413e85ab0bee070412782490b7a16ec0b082f507260a7c1998a3910b22bbc20a8bc30a060354010801d04e2158c78893f9079a0df426492b71efa4cbc4b783f70f421e8c3a487830fe62314764857d09ca143412f90dc918b23147998f8325e231aa462c8c501963f627bed14d1d923df489c88c514950df6785817327920df48a645f7908a155412785f702c2301e42c8392908b0e6ca108d6f22ad17de127829503f6301c17a85f71089331e84d80831fbd301e6b18c0698d73de47ab8f6d1d2e3d222d2c51d0b491036010840d212517f68bb85fc97870ccc0a685d3025e31aa51ec50b06b5252e4a58cc707ea28f24bdcbc312f5414e795821f1f2940f6009801d1b51265e3e78996941f54cc5075011a022052a64dc8d326712bc62fd8eb08d532bc464d46678d52199a81cc1df253e03323e0c3052802) (q (ReplayFast.packedGroup 6 0x8544a292d309de0dd45b592870e8a1cfc959877302b20d0c53a8311021e2e22073c0e701de2cc459382e3135d03be16b881f087605ac05694ed2301039e16b881f087608cc1318367004e039c077816701ed0d9e16b94ed103d08ce11982df05ca31d2119ca0705c227f2106c3a9078d045e1d69546811f0ae4aa3808f00e20af415c881f05ae08cc037802704a20cec1e392bf0752294c1f78436811f0ae440f82d700e20af4119806f004e53b408b820d17122cc41238b4304a20cec35589c103b60c441a187730ec20af440f946d16ea12f406880cf128a16349cd85eb056a09546aa91c914ea2df40478e9d1c6612541d98af914a5083603882bd0572207c16b823300de009c08b946d04a20cec06880cf0d6212a44d88b3b168a12f42f6824729da2514593832d0b1a18f49cd87e31002208c3dd9375086a083427c85b91496184c74e84830ccd08361b2885d10b6207c14f85790aee551c8c78b390e8e0d9c106872b075a13b42008b3c89f318f4358939b1002208c2dc86130cd112a612882b906761ac403882bd103e0b5c119806f004e045ca3682e3137212f42f681b793860b5c128833b103e034412394ed128a06dc4d7858d27361dcc701929d131e294c74e84a92a8d045e15c82d7103e0af408b84fd09e6318a08bc2b905ae0af40a980cf00e2207c119806f004e034404481fb0136328416b81fb057a043c40f82b5053219dc08b8503075e551a08bc2bd103e0b5c717946d08760dd408b8536861b09448ff42b9857a0224317421584ce13e20bdc9a72a99053e123945901120e420a3c6c905d640c209ac7b3028e0c3c09a8a0c828f280409ac1350f66051ca8a814f05ea08541878cd918f1053e594830d026a0ba464582b90e52053c2a38cc8829f1ecc187817b026a0af40a39515089e053c49e825102a632241f7843319063b0c642414f80c6053c0c087e88e531eccab982b99946051ca8a830d0572054c09a873b05d24b946448c8b02f60af43948cc90fc21e5465a47e190d20d9476694d08e53051c98e951485731cec644830d026a0ba46458b2912924fcc1f98cb51966181409b91d7194505ee35886b50e76322209ac9ad19161ecc0e881472a2a3284578825119121ac4aa392e50e52278409a946d057232d4419805f2a3904d64d68af104a24b94aa38c890e52278464586b115123a54636832902f6091c5ce81350b1a32d42f687e12b7927864f087b28e531ecc4f0872882f731b40a395150cee18fc0bd4af18f662bc44f0c30f13c12bc60a395150e76252464483f5198632e2544c1472a2a3284186808903f649244f5d51d057127864d68c8b18f22784544893d028e545460589ea9513051ca8a8c0b19122bc459449e1935a322c544893d1652051ca8a8af113c23222578d3f307e60fd46428c83076e321a544c25113d7091c4d692e5165232246458c6d05c61ad43d981d1172e0d143bb87730eb2205c39f88352b7a3a3c12d8c84935b1ecc0a39515042a0c3c63c884595d2303a3d9c1472a2a1ecc9228845157d1ece5578c89028e54544d687b30a8e2b524d6ccd9157d1ece64587b313351fb61fa88ca8f67051ca8a815307ea232c1f78abf159e3b0c872430d9bea1ecc550830d15111ece187831917b91e5676194ce8e77051ca8a9245108a328a394c1472a2a330c7478215191616ac2f787b3028e5454664867709064b943c746e783fe51b210ac1472a2a08545d24547828e330ca8a42159946051c437951482f7126465b4147828e53945574147863a35620a0c38725020b848f7409b92ba358c15c406580ca3d2c52a80651e963e8c854907f0112429c2da850704a2031484b83c70066385c5af8a331c560f3417282df15f20cfc65d4065818a026c823804100ca425c0178141214e147410f850b00d21b9c37887290fda4a2c2a3829f0c120bcc13c907e8283019484b908d018a48b47d1900502fa42a4287873b24e1019604d904700ca0a6c83f829920e60a8410d90ab2146051c30a89ad0f2a2702032c27d200a019483f8295215641cc06c90a310621c143c38e3a80cb401404d9047018a01943768705028209f47d189eb2119026e8469097005e3e8c04d907f02f609f410a90a715e240140be8ec495e309f414c90ab20e6184c9df421582f607e40fd809b04a214ac2ac8215200a0a6457882472451085604d907f212e03140a0824725a242a401e930882f705ec853922700263af20bdc09b20fe08840bd900502820a2c4d5417b813641fc11090970a1603148fa84ef048e42bc10a409b9f46425c0628e4d1c960af4854850f1d0a091c853945923fa427c49087810f16010c28d807f01021e3437d883706e2026c094817b030605f45fe90a5200a333420b90a09d8b40140a092129d7b091c9684e8584a2091c29582150026144c9138eef24910a0614080d9295d39ae0c081089c77562484b4dfb85d208d26fcc5bb1ae535ee39c87849aaf47ac0058920995f3ef487690d521ba143c019835f195e1e1258bcb171bf532be39c90769937050c7684c338066304639c878506bd2ede29180f48d3b033c34e473981061ce437a91a7243a027418b8d56976b2ed418f831d16112ed652f831b14c92d2e01a80331f212c362b5846091af235c862901c881b188c2068cae95bb01e402c4a118d7e16fa3fdd3b90ff6) (ReplayFast.packedGroup 6 0x40ac288835b20261ebc81a8049069e089c2e281f71c1a382c81387810f0e1e3439387fd07ae0dbc1b885e7276240cc1e683d3084610ac224865d0c72198c07987e30fde40fc3b8856f08d6118c17d83b9060a518c64a45818536089c13e86a50cc2160436087250e5314342f3925d06bd1c9614d82270d4a0a547c38e971f091b0614d82270d4a0a5413e86c08b030a6c11386a50cc2143414a84eb0b8a3e1c2c087f90f120d7c80746c1a01e3bfc80146a58536089c286901f1f1600cc1b187810d4a35bc14a900d0b8a07dc3929025250a025c7fc90210d8215ac80047258536089c286901f1f1600cc1b186ef8f0a469c1d190008d4b0a6c352901e8d830d3c3c846a585363e2c8008f37044e020c28686a48d4f15740b085588cd3000c03b466791b2144c1cd4453839a114a24ac49518fd197ea3b87408c6b442c10e90688c27163411e4603859a080411445cb810628622dcc02b020a1c0c38086f50dd2019c00580948afb03642e294508af3076c353457780060e4a2b6c0031c210efe36083be8acf014c72b454780063b6a2a2c08900f1150e1988e90888f0cdc5ec41c5838a111a25dc6ad097514de0098da880ab14a402a4533861a507228ec63b090a118a285c57d160513e60af80cf00de45f434a9206893f127c5f844ed874a4562266c2e904b512f61ce92ba89271b1c25b43bf8c8a124a045c3bf01160ee224acc7b07de31f221bc1d103a60754455422387de30fa07bcbb5168a2c4c18c8a76811f093c04740ef99e61214675408f849a47cc466406f899a000c128824d297612f4599843708460224062805f194a0b7c24a87770e624f0411582230796120c0478fc91f863e7428385b500dd023e047910920f603dc880850700df0e8c037837e811f27c407792ed0106023c3c044cd80063b1a25ec00309530944a9b4437886e000c12682512976329416f9536886f093407a800304a20934652808900be52ec0ed89e3086e4b3c3878777092b20e48e58d12886f18bc90d440183b60c64ab6854487d3154c31743ad944622b41fa8a2486cf32ac1fa8cac86530ca435c86af1a890ca665d86ab197d0ae648c92df12190ade01883630f161c2457e800f020d089e81690430a1e089a15ac513290508ce2858d56844f3e445a59029182240220e5d01900623f1a0dbc0cb0ddd05ae24583e882d3494c15a414f8ada421a099c1330565045e869865f219d03b687b90bb209e43d43d790f081cf4ddc4e988e881a3000ca8e40818a22179a03fd4c505b901f61cd800394aa000a03dcff3205501c6041803101b205f46a993ce80df14743f887f90fe61e343d486d7237a13341fe4003811201ec0a7800301ce3eb47e08fc71f9216d47c9834d0a3a07dc2858fcb0b8a3e74032c56b236646b2001c07b01ce053c06880cf00de01c404480c5000603bc88490bd20f6441c1d187f10f2e4edc8774003834a0944062800300fa0214040807f010638fc84290451c7a019483d90870a1614741b185cb0b6a11843c18e2b1c2e158c2b385650dae075c1e68e1b004e150c05693430d6604848c18c5f23f1039e0a7807b01a2033c037807101120314073807d004e03b46df80831c7d039e07380f701de3f1c2da8fc881ef44242da910681cf039c077910920f6441c828910520a6442c1d1851d0c224ba2077c9f113d1039e7e38f931f821dbc3f5408f8e4a41f203dc24d01a2033c03780710572207c16b808f03fe039c03d80ef022e0b9407b8437048e2e84a2c92870e8a45dc669812902ce52d455d416783a21db208bc07b04a20ae419d80ef142e1504067808f03fe0b5c40f82bd00be091c10a89c525a613bc1ba8437250e1d04398822681df01ec038806f01a20ae416b82e105be03bca5a89a481ef033c037808f2a8636ac1f540ef80f60b8415c82df00e201bc06780d1057a10ec40f825106760b5c04780e701de292425e86b90652380c3bd87730ee203dc0139181268a393c2f5868b0c062934969863f0fbe162c5208679073a160c8a28a5281ef094415c833b00e201bc06780d1011e039c701877b0ee21dcc187807b05c20b7c15e843b103e0b5c0778a490d7203dc08b8a4c81ef1d8425e8329103e18fc8e4825501ee25741ce91452576294c6618a5a81ef207c21d82bd015a0adc04685eb017e1f7c2c5843681df18148d28137268a0954056882502aa4c3c52680f7134901ee038806f019e034415c80e705ae094419d881f08760af403d89b101de26e430291a5026e4d1412a80ad104a055498789bb131e03de31f830f1c064d4c18040ef848e0ae403d89c10bda12f4128833b0d6226c4038806f019e034404780e703fe0b5c40f82bd042a251496984ef0a660dd49a289b7036e4a1c087873f131e1dcc701407b80e201bc06780d10572023c073832903fe0b5c128833b103e10ec15e80ef16861ac41238215128a4b4ca2c84ef09ee14cc1ba8b39015e4a1c3a087b922ee2cec22685ed02524dd43a383ff0c6a18f431f81cb168a2cf408786c102d201ec5328a530906503a077c07100de033c06882b901ce094419d881f057a0b8c0ed80f702aa05a49878b7d14ea18fc1878e030ee61d841808255234a2dd409480ee81ef076c17180cf01a20ae421d80ad024203be12882b906761ae4038806f019e034404780e703fe0b5c40f82bd048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc3f784e128e602a428b85ad0aca08dc2cb410d838a0e6a046c3232045020604681c507360714040812f021a3cd40e28f831eee01d414a8caf006238dc7a8410d80ea00b4086808d025e45a48a08295195e02046358e37216d043603a802d052a04bc65780d9010209f408687030dea0e242da90b927723fda1c4d1b9052a04bc6578081011a071456482511d5a232406587ab1f5649ec17d8a9e825f020423092b5025e19841c44271828628a2097c12f08c209c4040829505360af4a5185090b6a2b24429885114ce0944124824f043e232453d8aad01963bdc7d78f9f0a2e1602097c46104e204bc04081c500ea0a547b68f570cc216d42bf87f10e92408c17d83c088c304bc040842b838a01d414a827d22563de486d802d01b2043437f874920460bec84d4389a3722b32138c081011a071403a829504fa09c4875913f1efe0364016810d0dfe1d2481182fb216909c604681c5052a09c47ad8f731d2e3d32138c075005a14340978081011a0a5413e90d90da21984894412f852a01d4097808123421e2c38487db04fa023430b81c504e23d7464d90e284e309c403a812f23420d3e3c291a70f0e1ff413e863884e301d4097808123421e2c38487db04fa023430b81c5052a3d5464d90cc825f023430b807501020a5413e8d69195d020609782bd04fa0a6c14a8075038a0234040413b843e3c12040c03520ae09c41a792710f021e2c3c387850e921c243fe91a7071202040be813b195e3fdc06c85b50afe0c5c7868460827700d421584730b6a198407dc5b70581020682b92710f0e1ff43c08749069a03ec7ec8fdb1f5e14f481185c527620744040860b0c1a11c43328f9e81f749c43c586fb01f646dc84a40fb81962c5c0a1913901962c5c0a1813b01f605d493887870ffa1e2c37d8781006a0d342da91b716ce38ac837874903ee187c9d880a9065618348c94389871239247958f771eea3d5430881790746171429e861f204602040938151268e4bda1c4c17d1e6618e479a434f9e62415c40987810f161e1c3a487090df61ff41a7817d1f7210ac7fa434fa282434489f8fd71ca2171406c861f204646dc2f7808110624bdc32d93f6836f0364907412f836e3f840db82951f6206dc7e6829b00f606dc7e6827d025d06de0469057038a01d414a827d006205f47b690c7225644b489480cb03ee03642e285b5036e416c1c491230a36422c1a78064871345fc1c4829f079a2b9a239d0d302fa3eea238c159031237147eb87130a2e4e6a138c17f030209c47e68fdb1fb239c47d743f980c6288a046d1b9011a144c29484710aba0fe425882ed0c12071403a829505360af4462847488e305841fc4271806209c21fcc08d0a52144c0e2829b0ab2156c1fc841d0c4e18941e391e3252a52dc123852c87f3023428985290ab20ba42ad81c5053637dc19a8d8f078e4a54281921100360afc0f143ab99221aa20dfc1bf1fa509c601680351e5904be77f8fa0811b0a6c14a8075038a144c046812f0dbe094429c82bd072657549f3855d0a4e1c9440582e708e24ab41388a951596266456380f30b9909c62388251075609c490d935d256a11cc3294271950e1cac24189ed248217bc13883f8875754d44d98b1916a62d3c54385ef07551cae7b7817d1e5d1c961c993e705ea0ccc8bb8db50366070ca6d46df857a0bb436f84b10aaa18248dc84758b5609f455e84750e4a449c88b91388dbf2134184447584a209f41e58abd0dbe3924360802d01e6050c4458a291416125ca2b8a2088e707e4a008622825f0714289872b025e11cc766412f8e560a6c09781c507264f64a8e95550a422ad499c847510e51cae09782ed03f237dc9ee82e9038a0e4c6c79555056a2ad405e802110e51ca612182528e4b41d484c8fa51d6a423a238c1e7032504be1e383cb025e0cbc39285130ab20d241cf8471256a482a1bace47103a51ca097c55f0a264924aa78559194e0ce40e2829505ea375c0e1812f2a3a0dd4908801501791c9614a808d06091b7e6578f77225a44ec06c8469828611a2360c50d0a2244aa0dfcff10cc23fba046c1bf011a0f1a0dfc1bd0a2607140df84fd1c3e0fac239c393184906fe28981bf07960f1c23981bd27123c4c43981c71c3e13dc2ae816125291a961eb839086434fac190465d83aa4e9231cc6610a1a34d22c0c5c500c915be39484eb1ba114560be803101b2171417d9201021911ae06c803102fa4edc5ef810c8857144406c85c527f9071652a80f503f600e414d832f05da093c1a3834900f20f5c039923709ce0e440268ca70672071459143d78072014476383d3800601ca1e0cf491ea217447a143719eee3db42e88f5486df1b7c8f240f3aba6232203ac0750b020a6c113829504fa40ec80990412056171430891e900663e3a03ac5810536089c14a827d20261714079902b00ea1824aa085451e7501d614d858107a640bc28980f31f2e3ff4024855f04a2157428a95d5207640ac1138511052a404c2e2827d1f1e00cc97691e90f021e341b8836f07ae11341e690331b0e070479d807507810f4e079829b044e160414a90130b8a144c13e8529012e157479d860907a503ce0b0829b044e160414a90130b8a09f4079860905da03d479d83d3aa8240aa079c29b0b020a5481d8513044e09f492483390ab23ff428a8529205e) (ReplayFast.packedGroup 6 0x139a007c17300564a2c39686f901960252005d14f2256455433b8fa70cc62a42004c00b0002394c8958fa722aa3f7c0078009244e00a400b80130a264a4c84d8cc700ce145486d4067a13607d48958fa71ef23aec8338041007e46ac033864f22964bac0a18992807f00fc8a44067a35606742eb949302de0ab46d68414807f0d4c06d8df080170024000929300163ccc7a780831f06144457e400b807e00040078009244e00a403391650196002a033c00f0a2200fc004806705e242c2033c51102860ada01fc00f00123fbc7ec8ff70a220a4464d400b828600fc033800b001a1bdc04a403f8dda1bac38286f51b3a041a007ce53044e00049498e53205614448038f8f1e76365c81540098002394c94980091e763e3c0658e530012401c729800900023e3c8159227005234c49e640098002489c0148e53252600240078255007e01d404e806a80eb0a2407d807a80d7499c7ba400f801e00fe8a1817d1fed003e0048001244e005c0098e530a264a4c01f817d00f60a442398f332b12144475d81430f020d849358797001e3fa40ce91ab0bae0ab417c8fa902de08bc20a85631b5a4c2a01fc0090002489c00b8013252611cc7ba912b1fb21b0475d814320c601046c340099fde05f489c400184fa01d400080d9001200fc0358087010205f418b90230e9e1c1c41881be81030424040842b00d5021e040806b007e01d4004800104fa00b4043817d1f52384c7f7408781b2023417d8fa92162050c043410980d600fc03a8009005a000413e80fb8a224ffa040c27d00ea0004040806a815709444df40a984fa01d4000806b015202062868009005a00fc330857d0286020474b8fa4815301ac01f80750012000413e80a9036e3fbc28a90b0815300fc0048075052a0a6c8b1814317a101ae03580a9007e000403a827d216611ac7f8406b80ea00240a180a900d600fc016800104fa03647f0817d020a1bfc3cb93b7213902a60359154810f032c2dc406b80ea002400080d904fa01ac234916480d701d40008009007e09f428780d91dce0d840be81431fe100fe01f8075001200b400080d904fa44ec0a1810b0e061bd484a91b71fb500fe13e80750002002404380a9007e03ec89480ab005a0364065810b188a1c0414f86e900d6019c101803d042e416a07dc27d00ea000400480a9007e06dc89340ab815209f403a8001001200fc0a191268153002403a8295053644e404ec1431bd9021e03a8009010e050c7e9408780ea000429e8fcc807f14f401f81431d5500fe28685c5005a0dbc8d0952d0cb6195c3c0878b0f061c2401f4009838a00247b680871eee01d401a827d00021714a43834d0d8236546cc80d903ee0af47a3856b23420cf477387810f0e1e140e887970e921c9c3fe91a70c3e408c2f393b1024e0bfc17e865b013a06246a991ad045a02ac2c391d0813b17c438b87130eb21f7c28f82a880130024043c1c51e9e07147c180751ef200047ba82fb20464fa43a740098002071403a827d001217142868661010e02047964087806a0dba040c03102fa1b42004c1c500ea000413e8f3508d63d42000c1c5052a00047aa80a9195e01d413e80871ead00060008075005a02a414a8caf218e00240be8fb0800301d40168295195e02a428680010a26071413e83630f0e1efc040809d01f614a4866814308aa182435340fb805a14341b187810f1a43248de93af209a13a4a9686091b3d027603a8295195e00b4054850d069e0d8a040c295195e01d401680a90a1a0d8c3c5870904fa02740a18c9b106249ac06a80811f5e0a5403a802d013a09f465780a90a1a326c0a1926b06c61e2c384883101aa02042e5906e8103108c14a8caf00ea02a4040827d0cc206040be925f06de11242e08fb31f6e105424784991a81027614a8075013a03ec0be8fb481f70a54866409d80ea00b405480010a720a54657827d057a03ec14a8caf00ea02a4286827d1dce003c0168caf0a1a0d8c3c586fb013a3eba07dc50d1da20d8c3c58709233e198492f836f0bda4dd427587b5102a36c416040a9852a438c14a90db052a32bc2888075038a0a547ae827d08e6326a043c6610ade3c9a004c6610a1a3ec43fd907080030a546578081038a01d413e80010cee00240548661010e439c870818109962b6c95b8d40810f0a54657827d00ea07140408001001202a433080871eb2437c30881430bc62044383810902fa3eda043c295195e09f403a81c50102000400480a90cc2060404340a98cee32bc86890cd022e16d43088d452842351a043c67701020a6c0cd8ada801343ac8698f5d21d2438c33186110286178c92b8e6a80030a5400090db0002002414a90d680130a5400090c7052a07140008f57052a32bc3308075038a000465790d9073616d4308827102a632845088e5d1a31000614a8caf0102071403a827d021a000465791a10f0e1ff430b80350012182405486610bb6021c86840a981f633cc2da84a3191a4382004ccaf24be33c4330942128a64342000d1a10f0e1efc3fe878b0de21c2401a90eb1eba438c30881431c3a115c00084e9144e0fd400440879c3a433201fc5d10a7a07443a4902302b2187c2e280d903ee00d41a6883101520c0c2b58727007e0dd428b91d0807f00fc04386d2815317bc195812701b207dc01a834d0eca1da43b18759102e)) (q (ReplayFast.packedGroup 6 0x18ec1298679193a0e740ff84630452109c2d8835088d7093c557446983b60b8ca94877b0fb22b5422783ef09aa34ec2198abf159e2b441b9840915bd118655f8a6903b62b6417195290eee205c35585ab266656f456883b7159e0fcc46580030ccd117e12688ca88a70b94534444987ea2b5a21dc20f0b8d104e17392ee850b525c84983a9292e110c0e18ed2829b05343248284834b53c4310416b91a205ac4c18487130d0066324847d08260062043c1a5010d10de0d293e0885b06947b5442b834a4b6a20fc1a51c3110560d28e0887c70694a4f43c1834a4e6a1cfc1a50e390e260d2871e86eb069439141af834a06ba1b7c1a50dc90da60d2872086c306943434359834a1fba1a9c1a50fc50d460d287de869f4e644308ae4867b1edc3458689036d00f630a803c8307060c57e43358d8e51fa199c24524c90cc632f8820865f39fc02680790a260af41ac85bd0b76152c402881f1b920af440f946d246e39fc099853b24650c8e15e8321aa8e2c6c2fd95b083db0c8417281ec8643316451a430394520b7c65843018f263b6414e42ff84a2310c12882df058e27da17ec34b04a50bc61ff951885c30ffc30042c182b20c0215bc10300090ab62ce88888557232c56783f315ad0106020845285470104a6d40e180820382088c0410221063e020818e848301041204273808209ca14dc04128690a5602093b2850f0104610426180820982142c04113f10a0e0208e3884eb010462d427180823bd211bc041083d08ce0208aee843301042e740078082001a10bc041098d065e02081968417010426242058082130a101c041098107de020842c839b01041cf41c980820a8a0e3c041041507160208204837f01040e641b98082071a0a6c041029902b602080ac823f047c93b80032afd06de9a784092ad1062612a80f9013906060ed8a9c82ff5164aa28ecc82f709440bd4163850a0a1c113413b8d2606e2098c369278104be0e89478822f0f8c1c9410d83ba074456a410985c653a2083c1d5141904162fc934e81c704a435d844b29310376a2a8f0681b305fc15b40a9800222540fe409d80020a7204bc001253501262ce93571a71001680f9027000a40940548f8a800b409c04e8f37000a183c11890011f16143c39b4005813a3cdc813850f069a3fe406c80971f1640840199001009215ac1b193e50f021e2c3c68d530df626141f9800481b340947c5902701531bbcac5409da04e143c7c588130f161bec8db900080ab167402a93d4812b122431d815b03aa1dec3ba87190ee21ffc7f381892572119c91080db1059023627683a52849021e1968e26810b0d4404286d880f7271c5078a4080e710dca84899680e313ac12e4041808236bc34886990ce22a4c1988333066a370c6dd8ddf1bc636dc33082fb15c1010603880dd0c2e1a4434c8671008201cc03d93a908763a6203dc0a904e901ce0398e5927b63c7475791b50cc21fc482f87971c0e4edc99e8e7880e700cc19a832f00e6390c72f866100f6094c2d58a090afd01ee199832f14aa27ec71f407380662c32020c0dd006601c4020807300f6363459294f680f700cc03d93db1e3a372c757407b80662a4c0ff86a303920cbc09d85ab0e5101ce30b86910d3219c45498331065e3c646d38eb31cb6087c0418a4b02e62bf2020c61715260314039804100f63c6410f8d6680f700cc549807b1cb23c749e58eae80f7087c1194073806636346d38b250a1e4c12038c07b01ba01cc0198335065e01c412985ab00b201e42aa843b1d32287c71f408184a201642aa807880f70ccc197807480e70ccc1978dc31b5e36ec039807580020bba039cdb705f62a4c19883330d3e0cbc6df82a1162a30bc10d82e11b0a30dc03995b1186101ce19a832f0112094a038c08923c501ae8d584cd1c29019e1f5819080c314ac551403f8d723ba201ec283276100ae0278ef9000648ea007c5fd1735002e004800122a200ac005803d10c23f7c6638523176e0bbc7bc829f0556003c833403d800200ac01e94eb21b500f601e909b2256000417d886b160e44ac84d82fb001605cc015902b1fbe00fc0338f7900c601840384067805640ac06c912b21360bec005817301ea455419b85c5064100fe06c8fdf010600c408286ff0f2e1d24786822e8017002c01ec02b1f4e44aa005c00b1ef201ac000912b213600ac004915100f62a0c52f806705f6087c86d9067048e0862005c06b000244ac84d802b205607d406e803901ea3e9c126834700e648dc6a484e71fbe331c03d803d02e200c4005846f007d01ae895802b20560be403580f51f4e0cdc0988fde80d700ac895800100f601ac7d3899280d700ac8158f790286452a033c99314be018c461402ba13644ac004915100024554035802b287a436c17d806724f61a4c3448629276a452a033d12b22a22c1c8a5861102964f1c5d28847049a276493b890f00c63de2015c06b0002455484d81f5225605cc03390db10c20bec03a8fdf198e2c1c43585c513b2105c8a480e308be0c843a7833701ea3de401580610dc101d6895914f0cee198c5f04067800247d4279803b01ba00248a8853b112a45ec0b19067053e0ab47ef8cc700cd01ae00091f522aa13cc01d912b01ba00248a8828721b614ec44a917b20ce0a7c1568fdf198e50f40b18067801e3de434e80f5068e) (ReplayFast.packedGroup 6 0x1ddc40b95470a72152c2a881a503561fa400c8483148906ae51a8a31136a14e450693c9036e56ac17a89ef1392016402f8798834b28d435f801903564f2200cca31141a06943f485ed09064d6c6dc8a2d02ca00622aec5551435156e506813b143514f64958c5507ea315a29bc1311d9a2332298c201066114beaa38fdd163514ae2a58eea8a4f19c47854511a07a0f4a277cecd00dd13ae96895450b7d109628981cd0ab10f7e2fd826328be5324123806124290a062fd92e2843f486c27341f3919a4f54aee41cf8d5e0f7c7f240d5a8b214bc1f54035a57e01e2012d48107d5008e037895a801f0e9c0e7400d9fa64a4c006800f000900367e68035252609f40448fbf01f23f4c7ec8145001a143c14094af24d63ebc06a8fd10bae3f6c30a825900460094275842309923b246d085ab26a1003e7e68fbf1fb6185414c8faf04fa00aca5c8f94801b09f47df8609001a0a647d78fdb0c5e3f342e285110bca20443c495891e5652e443c81f31f2900367df8005028a182413e800f1e5611847ed8fcd0a225624a9694ab0f0e13ac00687bf106e115c1fa93e51fb1003e1eb81f907a6013499c804b003a14547df8005028a18bca98800f0112090c040853705fa1332007cfcd0a8a3f5c0078b330c5d003e7ed86111f2a003c04b8fbf043a2d4a007cfdb069a13cc27785131fb23f5c3088d07043e3f3c28d84251fa228f43c08f9f0cca17147d79429001e0a6498a8526843f184471292c71e563e54ac4886d043d149e76c8e628a3f2a140a544e989d2258a28bc5131bb50f4e1e980768a2b00e491e804f0cd113a69aa8d18851b20ec0b6428b851a0a2c11344e7a20a44542878fc521ee30cc84044e1806635ea26ec05f0735133651f86da898f25bc6de93f507e61e4c1d98d26898b211c261d0ef1ebe3efc87e85cb20f1130613e82f28963283451b8857145d11d65068a3728ae28ba19ec48f067911ce35e929088e34b0423e446b8d121372234cd4507ea3502231cceb157e12246794461806200b4795413b827628d222fd4231ca9114e00092268893364c3a64399ab8a49643014389878e027a1c0d0171f1200cc80d90151f123ffc2878c10843f087c2d2432f83ce4c6a154c20110421a0c15442898b8a0a24a9642c1a51a4b3a0b4d1a5071a14c40b4407b87e201ea114c2c1070209441978228870316f415e8e2305820f3c124860f180d0d464fa8e86858309442aa807904530af402c41b78f5a55bc646413b8276471404f413b849227241a882510492272445781df0c120cdcaa393a50ee61cfc3bd87710eee205c39886b5036e04ec500815902e60cdc09a853904a222bc0ef86092a8e4e943b987610eee1cc44da8327014a0dbc0908225040227bc11485eb0cfe0aec12a82c0845314e412888af03be4e943b987610eee205c35a861b2652120c7378099012631149318cc3146d06de4e481ff28b201249438a2a827714e43049547136a04ec4f78201044904ee365854b0aa204ec3048c1b1c5a17ac34d86051a1e08a40db85751986123c1ce8a37257628ba1a8c251115e077c30483372a8e4e943b9873f136a1b2c2df8e4523be161451588212b8a07fc4f78c1b1c810aae2479328845314e4aa38620836f4ca49e4410da6460e2204fc1b7013e2b440868a6904520944465899b089a018c0ec92cf0e1e1ddc9d2846a8453027c56881b7045211344cd4229836e29a456b809f15a208a446593f3133508a656b810d036e027c56885ed0c1229a49998db1103a1df422f810d1072266a086c99b08a606da04fcabf036e0434465822915aa0aac557899b05c6113cad483f50eee0fc456b8817159e0d4454b809f0a720e021a8c37323da070c1a84381821a232c1148ad505562abc0db899b07e22b3c1b995a90eee1c3c99f805f07310d4630291d68557093c56b822915aa04343f64229a3e604340db8aaf0f9e1ad44cd82e3068a1ddc3bd87590ee208a436584df265206c40d98483055645dc1c08eed152e0ffc78d82550f6e2b4c1c8948b0aa209847538aa085570f5c0868aaf036e266c17186b505561f3c1a287770e6229a41cd853904550aae086899b1196018c5344229821a0edc155410d836e18241288ad7133604343468ec304524dba086c25125424dbc7618695036e266c56a844f021a2b5c358800306a25614241824d155e19bc2344351933606dc3ee877d2b522abc0f591f084534a8498e86cf15b6118455741b795b208a42648351036e266c2258ad108922afa22fc24d155d1126879936e836f266c11484c906a2117c15e8449155e4dbc55f87e915b2118c56885f92b6e06ac31481530aa606da231c22906a2117c15e8449155e2b5c41c87770e1e1fa4241889d09f5117e1a88ad70452118c1fa845f1195118e4cd835104522afc2648ad908962b441f4936f06f34da4adb41b78906523c0db840906f2192222fc449155e266c2318a9705922afc0018a690736091c9148ee114f9112622f822906a21122231cad90bf60d4456b822909924dbc1fa8abf1196000c123846328b227aa231d5311d990d461a88acf15b2224c55f435184a2232c1f8822995b208a46af8abe84532b6456a899b15ae47cc55783270d72076c53482df0af21ddc3bd87730e1e1cc43b895871196018c55f82ab076e569c5688483259e128c2478adb15a6))) (q (q (ReplayFast.packedGroup 6 0x112c21984bb1ff603fc2f98a4b01ee49345304411968a39f44e18b771ff61fa42198a4b01ee27ec92680fe8257125c1268af50906104418e812a8823125c24184110257373459e84d50fa61f0c0954411892e120c94e8ffb0ef61dc41e3839d257626ec2258b6e864709342b68b6d14d62d9419184018ef60efe1e3877109790e0e5aa8a67169a3bf459a815b26264bcc94e877b0e321dc47f3919925750c8e5b68d5d14d50b262fd82e927050ace40f82f509cd0ab627b8c96851b0a3416b428b9ac6366a139cea50139092e125827284eb13f43038274842f4dac2c484e6840f0c7c7f141f58516235a0dfc5550a8906b628992488213076c084407f895a01fa032c1f500c906ae34d843e83370b54200411383a6234a088c11127bd042e1f4806c80f724d403d8c4a81df098c15940bb878a256a046c0bb000e120c07783a509da02345f786950b46102423f8e25258103be1288483099201bc718848b26ce046c74440bba56a001e07780bb0216191450d824d1946001c164946902263122003c0bb04a2132424180ef0216001c55f824d194633bc50d8131099600fc3bb87b902a63b341b2819b01f2106c1ff84092a9633a20cdc0ef0176132c0038a1b04a22afc1268ca319de00fc3bb870f09f604bc6748a8f1891046620484708227054c6b6410b800e298c55f40078176132409880b701de120c0b281130766001c76686950822042a003c483099204c407780bb016e001c089d1890d2a4b22003c1e502ca001c09883b31e4a5062085c1e5042e38a205dc0ef0992120c46680bb0c8a1afc33740bb899204c446680ef09a2134c265848319e6122c04f810b19d202ec12782bd19460d143bb870f057a0064ae792ce817704c4466810b033616740898119017635cc76981ab07060ecc79241ab9c4a0162085c1651b02102423d83b31e4a106a077c0ef19d6121c087809e81ff042c5c080ff0d9e4aa45b040ff8356042c5c081bf198603fa0d5cb61035a042e0df84c9040e3a6c5c48a7516c20ab45a180ff0356042c5be42ad849a23cc1fa824f1709081e95a8b608383121431b41bfa90a2d820d6d2cb170106ae12888f3003e0c747fd83f1018e2d4c5b58d4b13ae2dd2085cb8104a223cc0858b89063a3fec1f88b5316d616741d283e506e6468a085c25111e6127432282ad07e22daa07fcb5301fe2e145c4810b14e904ae43d92ba82172d0c925877b0e32270418e81d5021623cc1f98b6116d60edc7608b7516fa04a424488d31079042e95f8b6081ff2e145c48b4314ea0c745c08e9b07ea23cc7fd953523460fbc2b68b6a814702941228b00813314d458540958fb233f43b8871903a254ac0ad92bb027a0f440d74019803228cc04a8a31013203fc9ad80a3141a28dc04f831d1436376492587750ffe1dec38c877307ea22bc355856d145a042c500863d1aaa53649c9924f0cd616bc0188c450be60f02085c10b012a28c4051801914660fd44578dd9143615b451682471392081c2c6816f012a28c404c80ff26b6028c5068a37013e0c747fd924b0efa0c9c00c8a330d5628bc23a863b084e0d82085c0951462026407f935b0146283451b809f063a3fec00c8a3307ea22bc6ec8a1b0ada4f24516924b0ee61cfc3bb8759136a034492689ef221a4de42f981ad03fe32744e440ff812a28c400c8dd9012a0064a0d81e5016e03fa083c1bf07a503fe06980031435028e12681ab012b47cc0db92b7013e026451b80950c12561c45791f3014609f40838a2f091203fa083c095091e569a07fc099146e283492587750ffe1dec38c831d003228cc3558a2f08ea12c431d801f1fce465c0498a9a8147277c0838099146e4adc04f91f3141a492c3bd87710e320c7450d80952b0e57444578841079a0edcad38a2d090603fc085848f145e007c0ad92b90256024c05180848257492c3bd8771003e056c95c883d012604ac042410b89064adc04f8099146e47cc506831d012a561cae892f30955041e04a95870645025651a92b7013e286c04c8a37003228cc8f98a0d24961ddc3bd87b90ee202541df8a2b076e28b408384d709b21a2434681b1036a40f48c483eb073a0d9495d8a2f08fa0ffc217810b0a8226d2085c099146e2834925877b0ee20e7495d8a2f146a28b42f68777102e006486584c70381041e50d92b7013e47cc04a83bf14560edc51688af013228dc506924b0ef61dc438c831d020e120c2478a2f08ea12c400f815b25724bcc7f384030bbe024ca0694c30215025695b809f013228dc8f98a0d063a492c06292bd012a12ae2478a2e877f0f34191c0191b8d06de15e852e834b4adc04f413b8bf2500a04cc13b034a551c5068019146619dc241809902a628c41f787e9143628ac9e48ec3283502660db8677090604ec0d29547003228cc50686b909560efc6f3809f145e280409a803f01321dcc07c8761299602720dbc019146626d40d28a350a8204ecaa38a0d13be043c04f81070632286c6618a3107de28ac0db856d145a4f246ff41b7998606ae00c941a834b336450d413b849a006451988af25fa4d6200cc24f00320c8c50d4019943600640b084e6803304ec5188a1b003209440d293c926324b3209dca1b034a04ec50641a594362eb400cc0190aba156a00cc55d146209444578a1b00320fc45154019941a26d45188a35172a) (ReplayFast.packedGroup 6 0x26fa016c9bf00d22dfc0558b87012a33f43eb870f005a003c07f886710ca4c445888d79165e1b74590875f031204ba016c095001e03fc0558b8700d22dfc5a089bf06762bda007c0ab170e01a45bf80b302022d040078a73095e127cadf81e725fe45e48b98b7b16221e9c597824b090a2c8418a9336801f04045a086c9016602ac5c38069005a2944474810901460c7c58882d105da54c413983e9021640f43c984fd055a003a051c069005a23a40598101168204245bd815b01562e1c5bf848b11e2051c590817705da26fc58880a3085505de0808b41005a01a452888e90d9202cc08595312b320e9c2ba4101816602ac5c3802d00d223a4a42810914e62dec068c3bf10e102ce034802d26ed01a60348483265603440598b7281a32e1c0348483067a2dec961848914e502ce0348483137e4c1c5af9251067603fc5a08b87005a23c422685ed16a24e749628b1114e60acc273831d1ade462c29c839a80d32d7c03492c514e501a68f9806901662d4495486c70ccd02ce25080f525521b1c19d90f880d347cc5a081732a7a0c742538b86805b00b406840618202465c888402d80c24af40348a7316fe00b40558b87063a1202055d2b516bd01860348a7301560cdc24180b316fe1aec0168f8d1ff635dc15e833b28ba54f418e8b1128be17ec1318247170e018464f40b389422d7a034cb5f095e01a42a38b5080d307940de80b101663c940ca402d8156113c07f958701562dfc0bb802d09ce112c5b985f900d105de19b80ab057a51742fd8069a70a01a45c340d1849a2d02034c069091602565af948514e501a65a8806908962dcc264856d2a9a521406883ca80d30cdc2738ffb05aa51741888b1107be2cba016cb51005a2dcc15e958716fe472c3bd80690ada2da4ac38b7f066e03d419380ab02be0c8c5398b87063a50fc04a8b7a80d343ccaa6402d805a0af40f687770e1e0cdc07a80ab2b0e060c5bf844b09f61fa407c8c2d09063a22016c2bd03da1ddc3878773015604a419b80f503b60c9c062958716fe112c27d87e9259e03e40168483008601a43758e890f4a29cc1fd817707aa0dba0f6c0ab03b60d148e586af16fe210c5c34183857a02ac0ab80ff2b0e0ba45bf8b212396112c6b0415783b636449d240e780360ed40f1409b8bea1762038c0130036083c9714067a8b20122025c625105d00361eb824d00f2003401c84530721003601c83d30096093491b807907ae1454122807105fa026ca98862f2b321b240a3883f0a2611e4316806d23aa17ac2b181b103da0c2c1058caf02ae019c0068f9b01ce3eaa0abd12d20d24274073c2fb05422b8a033cec9006645ac35580e70b5e019c0ab82cd0999055e29e8ae30796120c1f1409b80720f4c026824d246e35241eb8515048a01c40f6818322ee055c6d992e30d161a4c2ff91d51c4606c4a1e830b040a07ec424809a83db442c7e590ff21120d7c28784e08307093403c8d490a2a01c413c81fb030607b410b9057043a3fd485b91411866454a10ec21d0c6a28f47cd922b20ca35ec825421780720f4ca4e8339207a48420c1c27903f6093412282fd246e01e41eb803907225274073407180e21514038851520da2ccc10b4071a2aa000c1138ff704ba42e4041914300e2185c14d818322cd097603891690002448428a906d043a1042038c2271fee00e42299293224209f414c9143217232bc17d8071053e0a84942906c80e3020c12e92ed0f021e5c3a48071045d097627184e5045e1d2c12e4227844e106c8aa4217a2d2085c3179121043a03fa20dcff72172450c04186730efd104610b862f01fd102e4ca8aa5154e112c1f78cc119262baa1e2cd1905c632b2165c2511b1502a600080a900263b3a06ec0dd27110606171812722b60b2c0c0936d21063b921c1c4912b4d0b462fc86c905da18b2097c2d1025d0a3e6a8814a83eb07d414742a5889a0bdc27341d5806e144207bc5ab01ee4ab4474810903aa2de41fa88ec83ab4ad4a4280f7255a0754538815b1aca23bc2d588e917061aac31d8383078a0c5c59682450dba2bfc58f832d0b1a02947b18b7106e62b7c1ff95190f921f343b8874305490f169568b830d560e0c31d948514e20424427815b078e0e7495d87c90f9a1dc43a1871b0ed6061c08980f9013a09548e48b2d048a1b7457f8b1f065a0a960438613054a0da21c1d485255a29c40848b83109e2c3c63b83c702b60e7495d87cd0e364d2c4de41d58b5603dc95688e9290a0fd445f92b511ea0f1c1ce83a725761f343b8871b0ed6075446e831f0a0222820eac8f50c7622fc35b81d50b522384a95818924c5075612286dd11b6237c04385eb0be617bc47580ff294a0db4205942f087103de0ea92b501ed075643d83f5290a16aca4688e9167e29c40848b7903424ad45c141a1a496068495d4109892e0f1207bd485117e238c47a8aa9078e0e7407b84a124c24aa492888a103621a2407f81090eee1dec3dc8771257623b419e847d294e23aa07bc39d11c622fc0ea85ab11d20e9407b88ec864712b4095c86f0fa103de47188bf11ea2aa495d910f0f9903462418251049a034453980ab16820c9c2568b8724960c743bd8ffb0896125c5a88b7316f6025419140d187de12b435b8247049a2bd40628483092e0e0c0688323082204ac5328a6f131e297453683270b1a)) (q (ReplayFast.packedGroup 6 0x3e4317803f00dd00ae057800314aa0224128804f005601446d583d328da00dc4e58229007d013e01a8003168d00d6044800314aa4a24057827f00be09441628357006a07fc027954304524dcc678801919461ad40ed885e806b0d5c52a946d039600d21abc2c50112000c52a9289015e09fc1238251273e18bc03742c5a91a02ba015c24700062954044825100561a6c315956b1e7200dc01f402b815e000c52a808904a23b34114803f005651b401a427f879e2bec61d4229a42a124a057ca55011218bc1148003044e2954044862f043e0f5c2778039287101be707937320a900d603795870452139c12392b7257a4c7412680031586123c01a80ae8453093400183ce843b288c1728d148397000c01c83d728261a6c766402fa27e44a42878fd7005e16ac9768785234e46b4848402fa25208747eb850f005e072c2228515225e418497687810f1a26141e68feb291a256a0e5c6a50439053e0a18004805f44a40a7802f1ee5053e0018a5521f6053c01c8227049a09fa0a7d13f039614547b9402f805e053c89f421d9ee6072e894802f029f48143c586fb1fae46dc8484041853203a40dd81b32a3a03ec0204133a936033c07dd2930d49033e06786a52935033e01c949b00ee094402f85390aaa0e3c1249237045237e427391b900324f2496691ef12ea096c62a8d23073225aa03bd49b049e01dc96581012a8d01de03b82511a92033c965821c819f1a94124860f00ee4fec2d5814f2aa23b248288fc122020f6c88140778d96477c1c784df036a47b201fc51500f2157c03b92bf0046033c1eb841d0cf600fc0fd938880ef0a7407d803903ea01dc0a5942d0266441c5e982cf058903ee14e803903ea01dc0a5942d02662f4c5fd8b0b059e0e0488f81cb22de03ec8614183830612d2148d50d03de0a4426d8d1a85233434367829124fa2b22148cd1916a209344b081d306ae0d6c5fd84b9144a09146278ba90656049c100936d014a0a421adcd7f14490d5e0ad950d1a190bee3198af285bb248c48e848512350afe285886110a90ade9ab80528537251c47282df11590a463ac839e84ff30ec14083ce831f07dc97a40e9807650f4074818e84f334f46968b5d1a7e1ae41ab425d800e3fea11bc3cd260204c405a8ba284373f1c8838f6713e2248404190848423211c0024163a3f62f8a0a3c3b9077613c47364139828656343de8454822f04d483c8f5f21de368c7df40af9746339c6518ce919e633ac0578d4a815b0bbca8e82ba8117270c18d89aa801b093c045800d04b9025ea0a851300d9003604580970d92003404e8553107e0d2cacc953128fe108420e8f65040615d429393a31b41025e04b80ad028e3852056c00d0839025e04586c923aa06c46e0830a811709340458ae90aa6155431282ed05d600343648245012e47cc20e819d1a6e045c05683c7254d045e11b852d072502b613c8453002e0054009808b0aa6025c004800d04360d1c17586c90c1234dc74681cd0a1e0d8c20e87870ffa08442e08233057e103c09c8117015a05c40b994a304fe058c65786610bc109fe002837102860062108c553285e3b74108829503860db213cc453002a022c12285550a9a18943648278839b17dc0b181cc84f347cc070896684c32e341008bd6843700a4229408b85da0bac0068c99049a00343648347049e022a0e6ccaf0522403a045c421083a1484a0a86250a26114caa99555002e14a40e6829504c211b40dd8305241615ec16e808a801b394c13c8ae90a2647d413e8245107e50f421e9229049e09fc36491d5036a0cfc1a5860928fe042c27e95992a6215d414d83cb01ba105c0c888e901e2003418b83ab127e250a006c2a1001a41947bb821b21fd0a863608881101220443a4878906b6431c892905b054243ba14dc4fd1e220ec44b342799ca6093c12ec513282a3d92125c063001d089e00d801507a5087615583ba842f4f2427342118b3e462205dc4970175083e90c90788417000417b41ed917a261c227898c83bf245c0c880f1025e13320dec1bd036a11ac23e408b92ce4d5c12983e50d86022a0d2c25115b906560318a0483131634ad7404382ae4e5c021818880c318ec35781db02b60c7424481a1003e05dc030818680cb122c336866b232e177403241898d5e0c9cade84350d2e17b428493a10a36176c3f286d70f1a1c9c30e87e70b1e0d820c1cf0322623c2c97041778342546422d92f282a332949b3831d1c6104be18f82b682031b2c2aa941e81ab16bc32b83608167024494b40a3837a45d2029c21100a6035204ac6cd23bd00fe0ce91ab28da48e2016c0891a9200b48f9808904a64a4c01c803f250a10ec0d6403f8072114c0448545005a47cc1c7825326ae017c29c809516ae08ac39987791e2e00fc4b680a31a4900fe01f81a481470fcc0ef8345274a0ca44228d42812b47ccaa391f3188e4dea034cd2f12d20fd4696402d803202244b388cd071e4d5c02f853926ee00b429e8127059a01a49a88553014602545d980ab8c061cbc39f87550551028e00c806926a20b3409388cd12ce25ac47e81dd0c061cd4388815106f24e2a04ac3f51762029423b4069859a049c2e685ef1a7a25ac5d8858d0a6100b604488cd12ce0e3c9ab825326ee00648bb814726a24f2417284e71ade4a4a007c06916fe003c07f802d089e) (q (ReplayFast.packedGroup 6 0x51fa057c0032582094403c8011043e157c8b78089021e489495a81348113000c960951d0112024e0f290c102220664074834e8113000c960825102a22af457280b706d64cd413581fb0a0501e6ac3808500f20d2c00182511d424b04058855f079e00448b7808925ce21cc447830b157902260018251018a4dcc10d40858006558a03cc00304a2561c3334061891e1752022cef3088500f6001807880473dd402280611eee14347a391ad0ff21e24011922d000a46847b6402380023d7c01180611eee14347a391ad0fee1ff47aa803d1edd01860308085000a008c7aa80891e7e3ddc79584611eda3dd43608f47069a46842b5808304121e02044c0850b5606b4304800500463d547bb82891ed902160308f2b1eee00ec913827d1ca63d7c0118f550b8a3db401982591edd018601785b51ee9011e14c922c8047008c14c803b244e01167ba8f6d005e3cac01992050f0a469c1d18f4680473db4672800504aa008a021c7c506b1008e7958f751eda3ddc8d0878b0df61e043cb834d1b2a3d1c3258a1f0daa417c11693cd02f205d493180c70ed21d9c0d7874301ae184c0238d5280230224564801118fe008c68d83170109008e011824d00c24ad44664011808a2fec0008023048a2ea41268961008a2fec36e8c4f002235f468d809300860184044958123aa1b240078d19059e01e427a8a2481270cb40218d0d01122b240ad80611a26075c01181eb12c22894052812706de1c4c0579460808b008c0228089159200446be8d1b063e0216512804300c20224ac08023002202141268960808b010c03080891592008c6898d0d18fe0c4c049825504ae313c21e8d1909fe01145124093808601840448ac918fe0c4c6868d1323921da438c8501144902260448cee8123000c0af40898046079c00880611a26010c68694a324460934512811b18fe25845fd84b31a36121418a8085a512092c7b840238046018446680110795008e6778cad144a021401192b51a350216001806102be0242008c0610112346c0088003144a02146568023095e02460f28bc2810b0934008c061119a0184689896103c2022468d8483008634342578ac9002232b485f8aab0342024497981cf0ad214341f891af0f360e82008c0610112346c4b084af1592010c686815b1a2607843568483048a2ea4008832d014a021495d95190126226c08691e1033e14342e180df085246bc3d884048127010c6868ac902b6018468980891a361ab4241831f062e2fec63f86dd189e2894093836f23261c4c057408583c21f343e1871b06d21f4c0c28cfd027a2892008c0891a3625842578ac9018e024c04880611a260fc40218d0d02b607845d4832d002233f4042836f0e262894057c0611a26010c68694430896081c68282d117f502160308d13095e2b240448d1b12c207841f880910126031c5d4801119fa04845128129024e510c09f813d1a0a313c76b82eb082e0e02008c32d008634342578ac902b6018468980891a361ab4241887d10fe1f4c3ea873f0f860dbc3ff92bb2a32037c008812514490046042801127261e7437183a10b2208ea044c4ad19dd01860448061195a4adc05740618522569c2508cee8087010c03080899986346a030c061011232b4057c02314490226021848f03de56941484061a56e010e03080431a2501864b0824d195a022468d931d00c102361d28fd509d902264b08a250046059424d838480c3344c24c86450112093465680610fa20f3c1bf8007011a13e45fd8319159101861268cad0112344c7fd825d011a13e45fd8061159102265128d130596112c09d8d0480c3289432284990006038c08c8d048087031405d8f008047076c3578655066e2aac1a1877b0e321f645648023217e010c689893919fa122c99d8d190896062c0d48d05028a050c0829039015e2582021cac90046007c19b8655217e076c3578aab06861dcc3b08777102e1d643dc870f0efa21f443f833d091e3414ad38d19078a4cc4021851926ea113403183ff03024e1c8ca926318fd008e0ed86af0caa0cdc55583430ef61dc4564802300c2343495d839d2a0233ba030c02303b61abc32a833715560d0c677808919f601844b080cb016a494468c40b58caa0cdc5559331067a3412030c49108b213243b9873f0ef61e7c3bb87b9018a000c75080b524d20ff405081bd175234643d083ff0b2a4c04943878d230e4dd471091bd07b9008e0ed86af0caa0cdc55583430eea1ffc3bd87d91592344c49c8cfd1a32112c68280611a1a04140118089119a02be001951c8047008ca8e895a811302240ed86af0caa0cdc55583430ef61c6456490bf1d82344c2458dd5092e4aac63f4089879a076c3578655066e2aac1a1877b0ee22b240448d1307ee3b043d08d0d230e4aeca0681768113076c3578655066e2aac1a187750ffe1dec3ec8ac9127233f468c844b1a0a17e40308d0d074a4d3c20483e080c31f6467e87710e32076c193815b1d26018409e80c7035d01f61289367067e37ec6b8924d194a09547188d55092901be1a88251163a0c3417f82cd044501461288ce307de337a027c07d079d00fe90a830a806b000ca8e851304a2207c9248e408057000c6d5951d1075000e05780032512091c52a808900be094413f8035001e26cc59a86b903b60d143bb870f00564e7c58c81270292) (ReplayFast.packedGroup 6 0x961268024803f094400f8010804b561c01f82f70055007e00f92bf0049007e00f83410049007e0208cf300820144027802500560af400c8ce710721dec3b9873f003e0174ac38650803f1dc438c8ceb0c7600640ed8877064e00ac12682bd00060314231809f1566203c00f815b28ae061c1e8803101b606bc11b81250de501460428024809f09346514041a63a0096012804107de04c4128804f256a38c2027c251005609346528131057a000c0488ac128f6287467a951d1dae04141ff945719ed010601582bd04a209340128ca52976076ca9487730ec21cfc3bd87770ea633e42c584a9048e1e8c5d38e75047a31340ff80411c62000412881ff000604c4a8e802b049a329415e8bf90ca20c6c2fd82bb0122095441582928083000c0988247174e4b0467c8251297612cc9129367009e31f40b381291a0637bc76582552356472493c8d0a804b000c7148025009e00ac15e824d15ea32aca9487730ec21dec38c8ac71446091c028827d0206194417785fb008211cc685906b1fce31f49928483239239dc12a8ecd258e02b2020c003004a00ac12680511c522b1c51182bd15ea32aca94877b0e324b0468b82071a1601046764051804a00ac0008bf8809f2b1c1268cab00064b04187958f244a31f2012c0031c5200ac12686b7007e1944027802517c6058c015824d1416000c7148aad19464b04a8e82bd008232a4243850129421c4c1ec87c31dae0ffc4bf83c6804b000c714803f00561944012809f00a24ad45664051800638a401582bd23961dec3b892c12a3a195402087f5158a1fa47848ed707fe0f1c1ce851c8083125c046402580560af400192c11c5200fc328804f048e5474020947b00a200ac12682ef0bf602dc12882bb1472516405f817f1c02463c012801d031e14844244051805609340018e2915ea00fc328804f0082547402883cd04aa01bc50d81090caa00ac15e91cb0ef61dc438c824d018a28846f081a11d2646640bb406f80560af48e587770ea6040c149405180560af4a3d89dd08962fd40828ed705c22fda027c24d15ca41ac1f3404180560af48e5877b0e321944123804100a2013c5ff906b17b50146514906b13fd013e0718501009e11cc95a8cea809f32046798d090d1e3442020c0032582013c5ff80411451013e0ac802b057a472c3b987610ef61dc412682ef053e000c71492c1009e2fcc4ee923117ee1f2c243863f08ce47242258448809f00ac15e91cb0ef61dc400192c10082286c2569231079228841ce8d20808300ac15e91cb0ef61c640ac82f9049a0bbc9a580e30a02120c003808d264a340201fc001005500d60178221004500ae126803f006a013c001951d00a200ac06280530a16215415f8e7303ca01049114053a1de43f483c8e7b1f7d00ae03c82d702da05ec146802b017e3b34346857102150146027803f00a2521401f80530006013c01a839b00064b0491384c3002a211c439830a80a7000c960804f006a00fc03783c7074e0144029810b0d120c2c262406b8a261562028c2d702da00ac2bb404f84a20144027803f00060314960805d0cce56641858135022e1b0487f405d8006374a028c03f00060e6c01f83cb0006091c960951d00a2013c13e803500f204448df80530c12139c2f495990616017414c84171dae01ac15090fe80d70944205405d883a09cc035829c80a700fc00182510ccd014601f80510ada15dc10683770601014601f8035009e014403c856d042d014602e862f0a72014403c806f15ea000ca8e92c1048e0db4029807d0032027c04484e72b32132c7408baf0896472c6998c5306161dec4318c850e32050c927408984a20ca403c8d411a7a32e45d88c551a5a0c9c1a2858d040217cc3be880701aa416203ec0032a3a0db403c845e80bb0144123805300b901be0018e2880a301f4037404f806a00fc028804e80df00ac3158ecc80a318bc03c800304a21534a8e824700de01f4015883b249a08d48bb81ff0ace095476d80510126003c88983ef16da2cac8e6808880a30c3404b80511562332c4418c6e80a309441f780511572220c6394097998a337c6388ab7199e2e7c931812902ce1da2049c2df088e02244d08251253a1dcc39f83ef250e2742044c99d14863554501406f8112091c2a6807904a20d44109805d00de2c7416f82c708620bfa02ec0032a3a0db402e820d0601022603c817b163601f603e85530056304a03ec2470429013e027800304a2207ca8e833903f606b46954035807e094403e8089108a013c40f81fb006a0ce4687408985ae1af4818816c80fb4ad4087809f003200fc03c8251108a01f469f8d3d197219743bb87730e621d6440b873f048e2ec45ae8279106a150411286e718a901f60a98845003201e4128807d228e534465d8cbd1d863b3435b8cb506ca21a42a08b3680fb0064128935f0ada149201fc0032582547403c8251007e0f3c61d8e6910765244015811103f60ad4609807c807f0944057803f0d7a025c317403f815e000c960951d04a20044044916f012600fc55e40898112094403c94152aa6555429485371d9a02d49088091280250f476c40b58006094428994832a3a554c29494dd2aaa3b3403c85370aae50542909211012200540108151101a09ec0764089800654741288079002202d4044916f1b5a554a05ac0af0d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x3360b7824f0b56033402c80cf00ee06fc0a08083826a49b404141c985ee0bbc2a7804b04de1662030c2af00c20722115c135041106de2dd862505de0aeca14828682d30cf4063412b82d245fa08fc033010741ec884856b1f8243bc041812b023e16d4883929322163a5c8da90bd0ff20a6437c8d6b070104ae286910a823f43bc83d856b010646b43f887f90f2e1be411793b71ad60be485e853b070100ce7b48f451e523d84019850f06be1e1439c80228203040c002811f0045017600c825b196a017459b825d020204ac65e93f3238a32ea095d28f04b9040612e81b7013e01740958cb3014e096c65a812903b209741f98cbb04922e7419681010e160dbc0ad82ab196d0406651825b196a017459b806303b209749cb8101197904ae65180950456097402e825b196a2cdc651809519764fcc65e928f013e569c094806303b24e441ce81b70256123c65f8cb702b64aec3e387cd0e1e014c0c18b9d03b60b246c7412b894604aa12dcca3051e09741db8cb300ba0fcc65d824902c2096a147c019166e2c6c02e8c3d024e097419e81d9196e0a3c5ce805d1b1e32cc1f9824919750a3e19580a5256e027c0ad8375073e1d0c3ac82a884bb328c02e8cb91a9e0254149422b8b4e07da0edc25d03b608ac1f98bec84bb08ac5f6828f0296076c1fa8beb17ce2f8c1db8be904ba276a147c22b17da076c1fa8beb24a22f92115c28f0d9608aa147cbeb17c6076c1f883f517ce02545f6425da7e62c22115d2a917c9085605a8ab707e20fd45568ab1012a2ae2104c251004507b666192b519b22e943218641112e0a220eac4b70a8506be733817482af0b8c0ab4055812a01520c6c44d27a101062348040830707440c6417da8ca08241fa828e82bf37f40b541559a2e0fd40ac413d86ce057a083d17f056d0336949805880f70efc4144053865a02941b4404d80b2013420e803900ee0134099809504924a6412d824f00f607c42108183078e0e7424183ff020e055423780530a6620648e5877b0ee61dc439f8465147600ac4dd89f32b8a2732029c04d00ee0e3c04a8249044e4a6412d824f00f604cc0f88421020e060c1e3846f02aa188c2f5839d09060e04159807300be14e409e80fb053a033412a81ed00a6097411587350e5e1dc43aa92b9054e038a066c381027a0a7412a81d505a22ef407f822b0e6a1bf40d780cd02fa3a0a0eac44f2a16107c6328a9918c20684620404d8aa2016403b82150446089c1c78133006e093c026875103e250cc0838171287a463204ac1d5012a1a9402c409583aa02547f641d582c20b840ea842085c307542ce80590446089c03b838f026616f49ea823310920b840c18e35248907560b0859d03aa0162170c52b074e0f1a16eca2916aa018c0ac400380060b7216bc00307590b4600182fa8537000c14d42cb800613a20f6c00303d9077e00181de8133000c04c4069800601a203dc00300f503de00180f683e7000c0f942c780060bf20b5c00302d501ce00180728283000c0a042c580061ca2079c00301e50ae600182b8817b000c05e40c38006030a161c00320210afe00188588543000c4a5429f800626a2149c0031a510a460018a8a851b000c48942898006233213fc003254d09ee00184cc84f3000c528427380060b0a135c0031ab509760018aa884b3000c576425780060e1a129c00323dd094600195ce849b000c920424b800615ca123c00316ad03c600180f0847b000c4b3423b8006245a11bc003232108d600194308453000c9c5419180060642111c003246d088600192cc843f000c9bb421b800625da10bc0031bb90856001923a8427000ca8342098006519a102c00312b507ee0018972838b000c0e241f78006094a0f8c00303e107ae00188b883cb000c49141db800624420e7c0031219072e0018918837b000c48e41a9800622920cfc00311b5066600188e6831f000c492418b800624ea0c3c0031151061600189028303000c460417f800623e20bdc00311ed05e6001890a82ef000c47e4175800624120b6c0031259059e00188fe82cb000c4584163800622f20afc003128d0566001896482a3000c4724149800624a20a2c00312b104fe00188fa8277000c4af4121800624ba08cc00312f1045e00189528223000c495410d800625aa082c003123d03b600188a081d3000c4b440e3800624c2070c00312c5037e001890081b7000c45140d78006242206ac0031229034e00188c28197000c45b40c7800622ca062c003114d02fe00188ba8177000c49b40b78006249a05ac003118d02c600188d4815f000c44f40ad8006232204bc0031311024e00189328123000c4c5408d8006241a044c00311550216001894c80fb000c4a8407980062552037c003119d0176001894880a3000c4be404f8006255a020c00312e100fe00189808063000c48d402b800622d2012c003129d007e24d8bf08007007c00181e501a602c4a8e92c103ee3c94860401f849a007c001802b007e00041058453245a144c1c986270c4a15341238dab0026005400b80ad004a0dcc33d8edd052900960018393006254740128251071a0384a37403f80060e6c00f403180621af4020802b007e013c0a98ba5040a005c22993c6809f000c018802b049a00fc17785fb2a3a094415d8ba5278e2ba415a4041a0d600c6015824d0415) (ReplayFast.packedGroup 6 0x21d481f41d780aa08ec08480030062075c257915e83af079431d81bd04e2075c25d8e8b065a0aec12c41a38226015411d81090062079431d8003039617b430482c3037a1ac40d18661290a3fec13881db077e021c15dc24502f50ade08980550476042401881e50c76000c0e585ed0c120b0c0de82b7057616bc330948504e2075c74f84ba8577044c30482c322950ade8a581a38d6216d42d78619082a206c0d187d90c6d044e025823b04de044c15ac373056700e41c9411380960fd460b81a700960fd49f98b0e8097523402591f303b5012e02583f317e630041db8dbd17e6012c0a58cc3181a4adc04f833710aa0fcc60083b71806492c3bb88170bda1dcc19391390b6a16bc216404ba56e0cdc1f98cc30566569c241925100323034600809f00960edc9258c030ef604a438c8113107a123c60242b3a4a22fca04cc099055f0c7c07942a7801a080a150c0390079089e8f981f6844308ec12e82d504f103ee05982cd036d00e601c83d7044e088c28a80fb05420e4401c802d044208dc4e99210854300043179531001a02f214ec0f7001d069e4f281a907ea065a0acc1591451066e11881f682b30564150829d1a2e056415e834a82b3056400882ab196222443bb873116aa0b741f98cff0336347453c81ff193a07da0cdc2dd054e0abc1748bff053a345c363815900220aac65888910ef61c6493e95a7159a2b94241819b034e4d2a157c15900220aac658889107e633fc5aa87730e7e1ddc3ac8c51024e0aa46c78baa85570a748f98d16854f00f416e803285430c0c5aa429d82b20a661fa801082bf4abc0fb4007800e057a09ec007027905f6003817c80d7001c0354011800e0042149c00705ad0a4600382ca84c3001c13041df800e077a034c00700d100b6003802c801f001c007428f800e1092146c007058d01060038040835b001c0d64289800e199a143c00705890a16003955284ff001c15a40bd800e02f213dc0071d7109e600382a084eb001c1494271800e0a42137c007051906ae00381aa84bb001c13d425b800e09e2123c007048d095e00394f481e3001c078423d800e08f211dc0070475094e0038ede849f001c19d4191800e064210fc007043d092600384ce846f001c19c422f800e491a115c0072aa90886003954e8433001ca244205800e08120fdc00703f5080e003855e83ef001c0fb41eb800e07aa0f9c007151907260038bd6838f001c5c641bf800e27420dcc007177506de0038a56836b001c5e041a5800e353208cc0070231045e0038116820b001c08240b1800e02c20cbc00713cd05c60038c1882c3001c670414d800e308a0a3c00719b505060038a468267001c4fb4131800e268a092c00719ad048e0038bcc812f001c04b4093800e024a048c00701210236003808c823f001c62b410d800e30aa077c007178d033e0038a80819b001c5c940c3800e212a059c00718cd029e0038a14812b001c6684083800e2eca040c007181101de0038a5880eb001c6714073800e31a2036c007179d00fe003803e80cf001c60f406189b230d426b4059800e00340fb4057800e0a2202ac00704fd01360038236804307c40cb40078042001c01bc6a50735001e127802102c2092400383c7237e015496581f100b2001c01092b5009a15542a58055012a089c11192d30b7a4844061934104ea107401b81c704324604077817080ab5214003402180420692024c3f9027500860008021049e00f417b80588043093ca1085bb010200840dc800710e6005422940218d8a001c8ef85490a9e167401081b90c9209c47028625078e0e9c2ea805507d601240e182bb00e901562ce86c5000e477c1e383a726e2080c01082711c0a15242a781b90c9217543128057193a0154030828503f20bba030d3a70026114a02ad19d07150086362800723be153ca3f806d074e0152003c0210002093c01082f70d8a001ca2582ee809707b442a40078042058402595d500ce16f401082bd000e49f426b91f30b060bdc03982f5036a3b4c1c4805d0032094403b8de91986098c0304077864e05146788ce719d24e9409484be809700f403385bb00420034025928f0455019e2de80210002489c009824909d6093c003816103e604c428b8ed3038606da010c24f00420254003805d064e016402f807702660e2457a80830032019c08f89f1019a4a6412b86b5274a033c691810d110e029c25f9039024a048c05940cf8442139a066c0670032016403b813315ea017c02e80cd0452043416080e8819b019c00c805900ee04cc57a805f00ba008404a80cd23960fc43bb8d1f0e1e112c96740cd80ce0064041805900ee04cc57a80070712008404a825300ba0c9c6918d2d02520df49d2867504ad020e010805900be025403b80cd04a614e402e813315ea155412b84512749019e1908021849e00f4a058020800f001c0418095034900861288032800f020c2ce80211b4a008404182bd049e02547308ced000e3234a874021849e020c2de824900ce0004041859d012a0bdc17781c90a9218942a791d3029a005400d8021274e35ca041c24f010600040a380cf002a0ef432694cd05ee0bbc36281b92895033e0418001244e093c17b82ef0d8a512a041c0830776089c02c40cd837e0502041c059019a05bc03b803d049e391404195b10281020e09985ab0105)) (q (ReplayFast.packedGroup 6 0x9e1508553072607f400681ed0026029ca548335004a000c0ef80f10442009c18d8074814f0e4c053806680eb01d487e40a786e63b6204ad0df226a45848af8e972159022e00780fb05ca0b3c0994085845609fc121407d8a82093203dc2db107e39a203cc31f006901d67df81f70462083a02ed1cb0049013e015844b0231009e001810f004a00cc01182d305aa022a012c027009e01740538025009e009c22583f50129017603c80c500fa43cc09e404f804a009c03c80c5027a09e48798085089600aa012c02700f20314012813d064609d2012c027045e031405a8af500ba09dc26a87d30f8609e410a807507ea013c03d802480eb031413c80b5042a009c1178af500ba09dc26a87d30f8601d4092807ba5760e7403d40af8002000a053c3f5014d01f6062827880bb0314013827902be09d2013c0c5027a031413c80b7018a01f405780270006284c9018063008a0bbc0608cdf00ba55bc667812903061c3438a820702123352060c1ed00f1009e062807d015e009c0318a12804f009c0638044804f031405b817303e203d402e81f9041a0e4c1bb81f7004e030414140c780f2031415e83512a62017481e820d03f2171a05bc0c5156e02d6a42805c80f719e40fb407980f203140b0814704ea045c0f08279018e02bc03d80a7089e018c02282f52ade042495a809504ae0d7203dc24f00f303241fa8079016e09d406282790212521401280b5090e01ec95a804e816f032c05780c907ea01e42a08275018a09e40638003005646e495a826b0f1e17ac2f685ef010a02dc09b91d6819703241fa824a8193031403e8cdd015e09e40638a1327e6333cad581f6818f04f4062d48d00b902fe2a9942f0b4215d2057cb37053a2cd2044c3f5001d02060e981d10055019e0fa809d00050156006862e80570064033808900aa00ac02980af256a03440b1406780ce01540158053015e121c24480cb1986058a033c067017e058c04092ad019502fe32393168103014c13981eb0d6e1324033824501b616341968055005602bc31d808104ba021c05f807b00061b7406285ef09760d6410d87c505e219f203dc63b063e01ec9104087801a1b241cd90f329020a7c11182331b410206264829280cf061c02980af256a058c0f586ab00aa00ac12280db01da4ab4065806700f64e4a033c053015e0c5c0f586ab00aa00ac31f84c904ba0a4c2da83bf005e1d143ae8087001a02fc41a85ed018a55bc063405580aa123c98380670191015602a825c80cf034c0b18053015e019c044924b03d6036c2c68081017e0e0c00c40d38032330c2b0825c80cf0064033816303d6330c06592af07de0592033c01900ce032c02980af09224c1c044924b00ce032c24895a7017e07ac95781650b160204064c16f030d02063b981eb0d560f042f6816880cf132400c92af04b90156084801880a7521400c404b87fe0dcca5284410d360fb2001c00300aa076a001c0030096019c040404b8096330c086805303e60c7435795a30191019e025805303e6330c08680d30eee1ee420080670922569c0a592a924c20cf434481b102e2529c23e40d38006065a064c003020901568f9804a80a74adc025c00300a60724195804b01a61acc304823b00aa04140f0819702fa113c0938109290a019c0f98ee3297e1f5c064919a80a7012c06986b30c1208ec1378055020a078408494852ade019c0f9817104f6056c77187d70fba1ee40cb8105025210d4029836526ae071a069c14b01a6076c364800d171e052c06981db001e003411d826f00aa041c1228261290a43cc14f81f304a6166a069c14b03da043402a80d5063a034a06ac14b03da043411d805500964a743bd8109290a07cc1df806681a752140f9404d8c8a1264904404b80060532022c039006500c61508032800700c400183c700a9000e022814b00961b24018823b04de015400183f5074e0e9460e80d30f8e1f243b8870f0eb21d0c06a8c170646042c61382bd05d61aac31d89e518ba2f54026832b0be60aa44468353171603e42c280c104660d1c15140d580060fd4018823b01a61f243a1826f2b5655bc5c5804d03122f52069c03100060fd411d8055074a30741ce8045029607b461392bb03ad012e0188055290a00c400183f500aa09bc11d8109183a01140a58323184e044c0ed40318096000e022814b01a601140a580d500aa08ec191810903ca00c400186c903b65214089c0d104e1000e02280d5037a044c0a58055047643cc0e5810900620c8c0f281a7046a04a400182bd07d2042c27e83a701ba19e41e180a102f612bc196946104e1000e0a58055047643cc0e58109046a069c19181e5037a000c0ee86370fae1ee4387927509ce4b3c07c805f04660e6c1c9854d0aa650bc14a836501ba51541568ed9002e0ae42b3828a8227052c11d94810b4e016206ac045029609bc069d25101a901160d191f3022601140e586090352084c15240458226035408981a31986079430492ad067a12840ed8213258a00c426b84d901a61a2c0d980448347044c137823b037a068c1b9956f07220e4c0e7853900be17340d341d7a90a09c20d1c055256a044c0e585ed0c120b0c02a826f0476042401881bd03ca000c31d82b70346075c2c2858d207a05ec9ab867906ca0e741d48685080609641388efb19f909660b984af1e4a) (ReplayFast.packedGroup 6 0x70401f401583ee011c00d800f00c600640f6804b00620bb4175800304320fc4008804d032a1c2c387873f0eaa1f5c1548073023e0054582404d8992112c03480870349012e15e8054808f011c020801b0992003c02581fb012e0a44031956f2632022c0598539024e02aa025c011009617e400986310d9207da025c5f900b207dc1a48628808f010426481b70526097402c931880831824003801980220a841444015a90a132400a80190916013408480f0803313240848190802b4ad4124400780360cb4013800f0b1a00541fa802b185207dc17283f50a821acc2648f15003202ec078804105563054ab780510bda06343c780f909060cbc00340199e2a113c17283f507de1504264804b008e0064ac287d7102e16cc2ef80030dba05240b682b50241006626484830916006497f868f000d011e0a280470221006697f806e802b07dc1fa802b089e006c0078c2907de009c2c6832d002a05240c7811102da042495a80e3017612140ae84bb2b0a17ac15f94a50fa60ffc2824015801e0fd401582e50032113c00a404b889e1acc2f68803086e19643c7401987ea00ac227800f05ca182400c800307ea00ac227800f05ca150400d858d0d660cb4013804b0bda0634ade8803086e1e3c08180fd103619643dd937508ba172424684068097000c1fa802b089e003c01384c9009656143eb88170b66177c030804725de4ad410b406180ae4ad4155404ba5de120c26483cb00d1011e074956f0479006617984e6801f003c14e8018801f003c10f402d857a0bb48c280028033096c007d1f30096003c947804b001e49440238b63004a003c0fb804b013e091c33c839d2b4e06842478b5a801f003c0a8800f053a0662007c00f0096129402592c3001f003c5a3800f048e009407f804b00320edc5ac81f72b82055a007c00f053a299a007c00f008e00b407b8158805b012c2508025001e0a741f98b491d8200b45a6404b801e087c02580f7169d016e131924d03760c12025c00f07ea003c07b8150808f330c95a821e803b091400d4019801e00ac00e91f31986270c0128019258a263c02380d11375011e007802b1d820fcc4db403d807a288c09d8b4f00c60b7c0194045863e2b1c1fa80ac80870fd4015401d87ea26f200dc01d003500b60d0839d00c100760fb8043005a47cc0f6801d00da0fd45e5401d83ee47cc021801d037e0fd44e7401d83ee00b40218063009600c417682eb068e00740f691f30d920114adc805b00ce000c0fb8bbf008e127c9938b991789011e001804714fd019e02181f7005a018c0258031008a1b24adc82ed000600741fa9485019e36240da404b808607dc8f982cd0096016e06683f51721012e0fb802d008a473a023c083020100b601681f7008e47cc5e44047808600b41fa8122808b010c01680590246089c1fa8bc8808700b40fb80d723e605d40f68179003a01140068042808b122c2428181093e0612021c02b03ee00b406b91f302ea009c021808d0d6e029c09f804709aa1f5c387931901be01149674047811a04fc053844b21e6037a022c2bd0c5d010e09f81f7005a035c00684dc805b00b402181af03ee07bc930801c808700b4021802d008a016c30484c901020074033854100560b941f78167290a0424106804702d601d43c780030bd617b40fc840d01bd011601684c90102007403386b10a8212cc023804500560b9422783ef02ce15840c284871dc6056c3c787d30cfe17b43e1880f01be119c1ce804a808b00b4021c3f500cd00b61138081013602243588227012a02d44e7817505ca4fcc5df956f06e601144e78609046e07dc5c882f3065617bc6e7802d008604746b94043972205d40ec841d008602742048a7f0142056c5e240a186e6095420f80a107d5010e1b981e72372028c0c9402d8d3606ac8eb83ff037606cc05b926f06e61a6c9ae8bc50b0a29fc708802d256a2f2c31d80432a3102de34a811b052e071401181530612323a05ac08907ea009c04d80890d62150401582e50b9a20cc0bf956f01bd026e04482270136029e1f783f502cd026e0ba83f31771025698c80890a82089c304894105423dea044c227011a06fc077801107e206e40448539263206d43508ea88113089c07786b3011a0fc40dc85cd149e0334ab781b481072f2c18f8a7e81032e9c14c813e80eb020400d81f700c6040c06b92d92622061444c81ae80cf023403181be80b705e403189d4808f06040318990804f07840ee802a803b05dc041822707ea2ec200dc1f7003647cc57f401b8112067a00ac2e709cd004e15083930036004c02395312b3200340fb81ed00260a84183922d0076045405e82b122fe016c095820d0bf63f74758956f07660054a478095026a3c8c114401b8026046c916401583da0acc00984b502de105c29d95312b32153404d942f017e0ec47904013802a00340fb8013066a56ac11e401380ce00340fb82a1072654c400981f90a9a479c7909189050e363c133843b01ce50ba00ac0130542003403395992a6207e40fb854d0aa60e4c1e380150bf256dc1bd8269003650bc41383af0b8d006e0fc85d704da099405e4015a3ce3c8406e826d13a5004e00980272a62154cadb81fd001a005400b8df303ed004e0138013066a08f2009c2a10726009c033953103c6494c009801b003a0a044bd86c70479))) (q (q (ReplayFast.packedGroup 5 0x4f140078009057a14e40ff80a90076089474681cd0e66143c3bc805d1bca108c2e94005806e082c02780af064a00a400b800915d2189c30480411d1a073469b850f06c600bc02587870046002c3df813908ae108c2648295000a011a020c0370aa619ec02880411b82013200dc0850035000e02d800280a709f403d40078462001a028c27d29d5013e1188058809b09f40ea404b84fa0842023c27d03bd0116038801a808708c414640418b42006a01fc27d066500ee120801a8063327400d402f84fa211a015c27d05b5009e8dc800280434bec00d401fa68a000a00cc0b9003500560fc8002800b169c00d4001806e2ccc0578037002a00041a4800523e609f43148f1f0bea007c0108418800b005412280af006e00041a4927d04fa0bcc00f800523ee13cc01092ff08261062002c27d0a460012000c0af04fa00046618037003200ec03f80568033005412280af04fa00040f682f3006e07b4661827d1e2a0016209921b29d63a32000c0af04fa005401382eb23e600dc1558349057a091400280f925ea50f490b803b2b7203ac3e08483133e006493a800119d1001600a8245015e009c01b8349000a120c17591f304fa52049e3841d0a86067461c899f1d1a002c00c4005802a02bc13e802705d60ccc00791f3006e0aac00880450009009e00a803705560044057800f004e00bc03e8022804f003c008827d0a3e02642ef85411f0100560578037002a043c0ac8025063652141044021895e015a00ac20b015e09f417785fb03ee005401d80e5289a08fc0104015806e082c0f680af04fa2b9401180f302b20044097802b07ea0944a318a22800b00bc0118005110a37ac7be825f1d46141c0a180d88017053c0114001899201040fb801b001e00541fa80010402002c150803700b20a22005c29105d60522000c3cb09060af40fb80150d6e009c264800f00020a8401f82250e6a1f6426a803100163d0201fc2a100b20a24101400b80be00540fb8041099200bc1cd829105da07b4a42809902a90006007801507ea07dc02084c90a7214fc2da800b00023e646ba904880030004150945906660e54175829080630004150945924ca0e5c75b40198086005602081f7002a06dc0258041002a06dc0fb8019005b000c1768054803300540fb8041036e07b403b86c9008e006c0078019006220fc0988011063e004c8e792151d7e548200cc1ed00ee1ab401580a50282030c1758133040204b42f9835506621d5c3ad86810b261ffc3a1823900a604c418f8064802b07dc02380410036009c0078015012e013c08c81ed00960244273802d05da0bac058800301260d543ae801f0fb2) (ReplayFast.packedGroup 3 0xb64015805303da0a9c4cc807902b1000e002800302b207b41e792b5011d000e00a800f0542000400280090696010c01283cf18760b7c2fd800313fe0114188801f006a006400d4009801e00040028009003a00b410e8011000e0fd40704009804a002401e400b93fe018c0c5400980220fd414d4001800a000415382030336394c229822b050a006c00b852903864ce414a40058072001401b80131b0601aa002c005006e003401b8005015e0c9400b81ad06920a3c2898e53046e130497c85d2800b03d401b8e53006e0014057820b1cca49bc9e28627033600240208020801302bc0cd820b0c4e18241928029002e)) (q (ReplayFast.packedGroup 2 0xa8490c803280130a840008003006600140f6802d02b200940cd800900163efc87e9079045a1cf43c4835f21dd002e007831d062203cc0f4800a801300b40cd8005001209fc0188204801300141508001000600cc016802503da056400882510012009c0794009863a45ba001c2a1000200140078003292a) (q (ReplayFast.packedGroup 1 0xa9c41f82af2a42473c01f400b854200cc012831b1f7e43f483c85cb21dd001e15080330022003c101824d0a8244747e390850016010c00380488017) (ReplayFast.packedGroup 0 0x1508001000600cc002800f000e07b400481590016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30166 : (runProg 6 (evenMask 217) (s30166,get4 s30166 0) p30166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R (R Z7071 u85 85) u94 94),(R u1 Z3 1)⟩,⟨Z922,(R (R Z4993 u38 38) u76 76),Z922,Z922⟩,⟨Z2095,(R Z5551 u38 38),Z2095,Z2095⟩,⟨(R u127 Z3061 127),Z6148,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4592 u38 38),(R (R Z7429 u85 85) u108 108),(R u1 Z199 1)⟩,⟨Z1291,Z5099,Z1291,Z1291⟩,⟨Z2347,(R Z5671 u36 36),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z6448 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z470,Z4807,(R Z7643 u98 98),Z470⟩,⟨Z1470,(R Z5219 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z5774 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,(R Z6676 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨Z1809,(R Z5308 u84 84),Z1809,Z1809⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5935 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3632,(R Z6882 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7119 u94 94),(R u65 Z28 65)⟩,⟨Z990,(R (R Z5016 u36 36) u76 76),Z990,Z990⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),Z5579,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨Z3096,(R Z6250 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z300,(R (R Z4734 u76 76) u84 84),(R Z7462 u85 85),Z300⟩,⟨Z1343,(R Z5129 u38 38),Z1343,Z1343⟩,⟨(R u106 Z2385 106),Z5707,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3260 127),(R (R Z6494 u94 94) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,Z4824,(R (R Z7687 u118 118) u122 122),Z512⟩,⟨(R Z1521 u22 22),(R Z5244 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2608 49),(R Z5791 u38 38),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,(R Z6708 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z727 15),(R Z4917 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z5462,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z5996,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3689,(R (R (R Z6936 u70 70) u85 85) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4085 u38 38) u76 76),(R Z7170 u118 118),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),(R Z5034 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2237 u108 108),Z5604,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6304 u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4753,Z7574,(R u79 Z346 79)⟩,⟨Z1396,(R Z5149 u36 36),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5726,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6540 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z579,Z4845,(R (R Z7731 u94 94) u122 122),Z579⟩,⟨Z1629,(R Z5265 u84 84),Z1629,Z1629⟩,⟨Z2665,(R Z5813 u38 38),Z2665,Z2665⟩,⟨Z3539,Z6776,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4935 u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨Z2912,(R Z6056 u70 70),Z2912,Z2912⟩,⟨Z3730,(R (R Z6972 u70 70) u98 98),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z149,(R Z4224 u84 84),(R Z7350 u94 94),Z149⟩,⟨Z1260,(R Z5060 u84 84),Z1260,Z1260⟩,⟨Z2304,Z5643,Z2304,Z2304⟩,⟨Z3195,(R (R Z6347 u85 85) u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z423 1),(R Z4772 u84 84),(R Z7624 u108 108),(R u1 Z423 1)⟩,⟨Z1412,Z5168,Z1412,Z1412⟩,⟨(R u49 Z2509 49),Z5750,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z6584 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z646 79),(R Z4865 u36 36),(R (R Z7845 u108 108) u122 122),(R u79 Z646 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5283 u38 38) u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2699 u84 84),Z5835,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3589,(R Z6819 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),(R Z4971 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,Z5531,Z2016,Z2016⟩,⟨(R Z2986 u42 42),(R (R Z6096 u70 70) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3767,(R (R (R Z7000 u70 70) u98 98) u122 122),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R (R Z7081 u85 85) u122 122),(R u1 Z7 1)⟩,⟨Z937,(R Z5001 u76 76),Z937,Z937⟩,⟨(R u106 Z2110 106),(R Z5556 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,Z6160,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z213 1),(R Z4608 u38 38),(R (R Z7433 u85 85) u122 122),(R u1 Z213 1)⟩,⟨Z1298,(R Z5106 u38 38),Z1298,Z1298⟩,⟨Z2358,(R Z5677 u38 38),Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z6454 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4811,(R (R Z7650 u98 98) u118 118),(R Z482 u42 42)⟩,⟨(R Z1496 u94 94),(R Z5224 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R Z5778 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R Z6684 u108 108) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z695,Z4901,Z695,Z695⟩,⟨Z1814,(R Z5312 u84 84),Z1814,Z1814⟩,⟨(R u63 Z2811 63),Z5960,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3639,(R Z6889 u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R (R Z7127 u94 94) u122 122),Z35⟩,⟨(R Z995 u24 24),(R (R Z5020 u36 36) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2193,Z5584,Z2193,Z2193⟩,⟨(R (R Z3118 u108 108) u122 122),Z6260,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4739 u76 76),(R (R Z7466 u85 85) u118 118),(R u15 Z315 15)⟩,⟨Z1366,Z5136,Z1366,Z1366⟩,⟨Z2389,(R Z5712 u36 36),Z2389,Z2389⟩,⟨(R u63 Z3265 63),(R Z6512 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4828 u36 36),(R (R Z7694 u94 94) u98 98),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5249 u38 38) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z5795 u38 38),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R Z6719 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4922 u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1901,(R Z5470 u36 36),Z1901,Z1901⟩,⟨Z2855,(R Z6026 u122 122),Z2855,Z2855⟩,⟨Z3694,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4108 u76 76),(R (R Z7305 u85 85) u118 118),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5045 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2248,(R (R Z5608 u36 36) u38 38),Z2248,Z2248⟩,⟨(R u127 Z3162 127),(R (R Z6312 u85 85) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4758 u36 36),(R Z7579 u94 94),(R u40 Z360 40)⟩,⟨Z1400,(R Z5154 u36 36),Z1400,Z1400⟩,⟨Z2454,Z5730,Z2454,Z2454⟩,⟨(R u127 Z3297 127),(R (R Z6552 u98 98) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z586,(R Z4850 u38 38),(R (R Z7757 u98 98) u118 118),Z586⟩,⟨(R u88 Z1650 88),(R (R Z5269 u36 36) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2678,Z5823,Z2678,Z2678⟩,⟨Z3553,(R (R Z6783 u85 85) u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4957 u38 38) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5504,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2929 49),(R (R Z6062 u70 70) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3738,(R (R Z6980 u70 70) u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4336 u38 38),(R (R Z7361 u98 98) u122 122),(R Z164 u36 36)⟩,⟨Z1267,(R (R Z5064 u38 38) u84 84),Z1267,Z1267⟩,⟨Z2319,Z5651,Z2319,Z2319⟩,⟨Z3199,(R Z6408 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z440 65),(R Z4776 u84 84),(R Z7628 u118 118),(R u65 Z440 65)⟩,⟨Z1424,Z5179,Z1424,Z1424⟩,⟨(R u49 Z2515 49),(R (R Z5755 u36 36) u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z6600 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R Z4870 u38 38),(R (R Z7852 u118 118) u122 122),(R u79 Z657 79)⟩,⟨Z1784,(R Z5289 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2706 49),Z5855,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z6827 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z788 79),(R Z4977 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2027 u104 104),Z5536,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2991 u42 42),Z6106,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3797,(R (R Z7025 u70 70) u118 118),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R Z7102 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5006 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u106 Z2116 106),Z5562,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3085,(R Z6167 u122 122),Z3085,Z3085⟩⟩,⟨⟨Z249,Z4628,(R (R Z7441 u85 85) u94 94),Z249⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨Z2376,Z5684,Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R Z6474 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z491,Z4815,(R Z7665 u118 118),Z491⟩,⟨Z1504,(R Z5232 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z5782 u36 36),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z6691,Z3437,Z3437⟩⟩,⟨⟨Z710,(R Z4906 u76 76),Z710,Z710⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5439,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2821 63),Z5982,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3645,(R (R Z6900 u70 70) u122 122),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7147 u108 108),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z5025 u38 38) u76 76),Z1129,Z1129⟩,⟨Z2211,(R Z5588 u36 36),Z2211,Z2211⟩,⟨(R Z3122 u108 108),Z6282,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4743 u76 76),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u79 Z328 79)⟩,⟨Z1376,Z5140,Z1376,Z1376⟩,⟨(R u106 Z2393 106),(R Z5716 u36 36),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3269 63),(R Z6524 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4833,(R (R Z7703 u94 94) u118 118),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5256 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5805 u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z6728 u70 70),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4926 u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z5477 u38 38),Z1911,Z1911⟩,⟨(R u40 Z2865 40),(R Z6032 u70 70),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3704,(R (R Z6961 u70 70) u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4149 u36 36),(R Z7333 u98 98),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5051 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5616 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6328 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4763,(R Z7585 u94 94),(R u88 Z396 88)⟩,⟨Z1404,(R Z5159 u38 38),Z1404,Z1404⟩,⟨(R u40 Z2468 40),Z5740,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3316,(R (R Z6562 u98 98) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z590,Z4855,(R (R Z7766 u98 98) u118 118),Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5274 u36 36) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2685,Z5827,Z2685,Z2685⟩,⟨Z3561,(R (R Z6792 u85 85) u122 122),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),(R Z4963 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1981 40),Z5510,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2953 113),(R Z6078 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,(R (R Z6986 u70 70) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z180,Z4456,(R (R Z7413 u85 85) u98 98),Z180⟩,⟨Z1280,(R Z5069 u84 84),Z1280,Z1280⟩,⟨Z2329,Z5659,Z2329,Z2329⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),Z6428,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4781 u84 84),(R Z7634 u94 94),(R u65 Z449 65)⟩,⟨(R Z1442 u84 84),Z5187,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2526 113),(R (R Z5759 u36 36) u38 38),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R Z6628 u122 122),Z3359,Z3359⟩⟩,⟨⟨Z669,(R Z4875 u38 38),Z669,Z669⟩,⟨(R Z1789 u36 36),(R Z5299 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z5860,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z6835 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R Z810 u76 76),(R Z4983 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u40 Z2039 40),Z5541,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3036 63),Z6122,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3810,(R (R (R Z7030 u70 70) u108 108) u122 122),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7115,(R u65 Z23 65)⟩,⟨(R Z969 u81 81),(R Z5011 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z5574,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨Z3092,Z6242,Z3092,Z3092⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4688,(R (R (R Z7448 u85 85) u98 98) u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R u82 Z1322 82),Z5123,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2380 106),Z5701,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3256 127),(R Z6486 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4820,(R Z7683 u118 118),(R u106 Z503 106)⟩,⟨Z1512,(R (R Z5237 u36 36) u84 84),Z1512,Z1512⟩,⟨(R u49 Z2596 49),(R Z5786 u36 36),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z6702 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4911 u36 36) u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5450,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R Z5987 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,(R (R Z6930 u70 70) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4016 u38 38),(R Z7164 u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1150 u24 24),(R Z5030 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,Z5597,Z2230,Z2230⟩,⟨(R u63 Z3126 63),(R Z6292 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4748 u76 76),(R (R (R Z7488 u85 85) u118 118) u122 122),(R u79 Z340 79)⟩,⟨Z1392,Z5145,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5721 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6531 u94 94) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4838,(R (R (R Z7725 u94 94) u108 108) u118 118),(R Z562 u76 76)⟩,⟨Z1618,(R Z5260 u84 84),Z1618,Z1618⟩,⟨Z2647,(R Z5809 u38 38),Z2647,Z2647⟩,⟨Z3521,Z6745,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4931 u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1918,Z5484,Z1918,Z1918⟩,⟨(R Z2881 u24 24),(R (R Z6044 u70 70) u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3719,(R Z6968 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4184,(R Z7342 u122 122),(R u65 Z129 65)⟩,⟨Z1238,(R Z5055 u76 76),Z1238,Z1238⟩,⟨Z2295,(R Z5623 u38 38),Z2295,Z2295⟩,⟨Z3185,(R Z6338 u85 85),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z414 1),Z4767,(R Z7594 u98 98),(R u1 Z414 1)⟩,⟨Z1408,(R Z5163 u38 38),Z1408,Z1408⟩,⟨(R (R Z2502 u104 104) u108 108),Z5746,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3321,(R (R Z6567 u98 98) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4859 u36 36) u38 38),(R Z7803 u108 108),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5279 u38 38) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),Z5831,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3575,Z6814,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z763 15),(R Z4967 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z5521,Z1990,Z1990⟩,⟨(R Z2961 u122 122),(R Z6088 u70 70),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3762,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4556 u36 36) u38 38),(R (R Z7423 u85 85) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1286 u81 81),Z5090,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2342,(R (R Z5663 u36 36) u38 38),Z2342,Z2342⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z6438,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z459,Z4800,(R Z7639 u94 94),Z459⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z5764 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,Z6664,Z3378,Z3378⟩⟩,⟨⟨Z682,Z4891,Z682,Z682⟩,⟨Z1799,(R Z5303 u84 84),Z1799,Z1799⟩,⟨Z2764,Z5870,Z2764,Z2764⟩,⟨Z3617,(R (R Z6846 u98 98) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z4989 u76 76),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5547 u36 36),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u127 Z3050 127),(R Z6130 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3816,(R Z7057 u94 94),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R (R Z7072 u85 85) u98 98),(R u1 Z4 1)⟩,⟨Z925,(R Z4994 u76 76),Z925,Z925⟩,⟨Z2096,(R Z5553 u38 38),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z6150 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4600 u38 38),(R Z7430 u85 85),(R u1 Z200 1)⟩,⟨Z1292,Z5103,Z1292,Z1292⟩,⟨Z2348,(R Z5672 u38 38),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6449 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,Z4808,(R Z7644 u98 98),Z471⟩,⟨Z1471,(R Z5220 u84 84),Z1471,Z1471⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5775 u36 36),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3415,(R Z6680 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z691,Z4897,Z691,Z691⟩,⟨Z1810,(R Z5309 u84 84),Z1810,Z1810⟩,⟨(R (R Z2779 u22 22) u38 38),Z5942,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3633,(R (R Z6883 u118 118) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R (R Z7123 u94 94) u108 108),(R u65 Z30 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5017 u36 36) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨Z3097,(R Z6252 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z305 15),(R Z4736 u76 76),(R (R Z7463 u85 85) u108 108),(R u15 Z305 15)⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨(R u106 Z2386 106),(R (R Z5708 u36 36) u38 38),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3261 127),(R (R Z6496 u94 94) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4825,(R (R Z7688 u94 94) u98 98),(R u15 Z513 15)⟩,⟨(R Z1525 u22 22),(R Z5245 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2610 49),(R Z5792 u38 38),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R (R Z6711 u118 118) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z729 15),(R Z4918 u76 76),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1896 u38 38),(R (R Z5464 u36 36) u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6012 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3690,(R (R Z6938 u70 70) u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4088 u38 38) u76 76),(R (R Z7172 u118 118) u122 122),(R u1 Z92 1)⟩,⟨(R Z1181 u85 85),(R Z5035 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2238 u108 108),Z5605,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6306 u85 85) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z349,Z4754,Z7575,Z349⟩,⟨Z1397,(R Z5151 u36 36),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5727,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6546 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z580,Z4846,(R (R (R Z7732 u94 94) u118 118) u122 122),Z580⟩,⟨(R Z1630 u24 24),(R Z5266 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2668 u36 36),(R Z5814 u38 38),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,(R Z6780 u85 85),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4936 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5497,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R Z6973 u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z158,(R Z4237 u84 84),(R (R Z7351 u94 94) u118 118),Z158⟩,⟨Z1262,(R Z5061 u84 84),Z1262,Z1262⟩,⟨Z2316,Z5648,Z2316,Z2316⟩,⟨Z3196,(R (R Z6348 u85 85) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R Z4773 u84 84),(R (R Z7625 u108 108) u118 118),(R u1 Z426 1)⟩,⟨Z1413,Z5169,Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z5751,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,Z6588,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z647 79),(R Z4866 u36 36),(R (R Z7846 u108 108) u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5284 u38 38) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,Z5836,Z2700,Z2700⟩,⟨Z3591,(R Z6824 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z768 15),(R Z4973 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2022,(R Z5532 u36 36),Z2022,Z2022⟩,⟨(R Z2988 u42 42),(R (R Z6098 u70 70) u122 122),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3773,(R (R Z7004 u70 70) u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3843,Z7095,(R u1 Z8 1)⟩,⟨Z940,(R (R Z5002 u36 36) u76 76),Z940,Z940⟩,⟨(R u106 Z2112 106),(R Z5557 u38 38),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3073,(R Z6161 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z233 65),(R Z4612 u38 38),(R (R (R Z7434 u85 85) u94 94) u98 98),(R u65 Z233 65)⟩,⟨Z1300,Z5111,Z1300,Z1300⟩,⟨Z2364,(R Z5678 u38 38),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z6456 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4812,(R (R Z7651 u98 98) u122 122),(R Z483 u42 42)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5225 u36 36) u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2544 49),(R Z5779 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R (R Z6686 u108 108) u122 122),Z3432,Z3432⟩⟩,⟨⟨Z696,Z4902,Z696,Z696⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z5968,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R (R Z6890 u70 70) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R (R Z7135 u98 98) u118 118),(R u1 Z36 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5021 u38 38) u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2197,Z5585,Z2197,Z2197⟩,⟨(R Z3119 u122 122),Z6264,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4740 u76 76),(R (R Z7467 u85 85) u122 122),(R u15 Z317 15)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨Z2390,(R Z5713 u36 36),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z6515 u94 94) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4829 u38 38),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5250 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z5802 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R (R Z6720 u70 70) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4923 u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1905,(R Z5472 u36 36),Z1905,Z1905⟩,⟨Z2859,(R Z6027 u122 122),Z2859,Z2859⟩,⟨Z3697,(R (R (R Z6945 u70 70) u85 85) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4111 u76 76),(R (R Z7306 u85 85) u122 122),(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),(R Z5047 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2249,(R Z5611 u36 36),Z2249,Z2249⟩,⟨(R u127 Z3163 127),(R Z6317 u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4759 u38 38),(R Z7582 u94 94),(R u40 Z366 40)⟩,⟨Z1401,(R Z5155 u36 36),Z1401,Z1401⟩,⟨(R u40 Z2465 40),Z5731,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3298 127),(R Z6556 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z587,Z4851,(R (R (R Z7761 u98 98) u108 108) u118 118),Z587⟩,⟨(R Z1655 u94 94),(R (R Z5271 u36 36) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2679,Z5824,Z2679,Z2679⟩,⟨Z3557,(R Z6785 u85 85),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z755 79),(R Z4960 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5505,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R (R Z6063 u70 70) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3739,(R (R Z6981 u70 70) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4375,(R (R Z7390 u108 108) u118 118),(R Z166 u36 36)⟩,⟨Z1268,(R Z5065 u84 84),Z1268,Z1268⟩,⟨Z2326,(R Z5653 u36 36),Z2326,Z2326⟩,⟨Z3200,(R Z6410 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),(R Z4778 u84 84),(R Z7630 u118 118),(R u65 Z441 65)⟩,⟨Z1427,Z5180,Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R (R Z5756 u36 36) u38 38),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,Z6608,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z658 79),(R Z4872 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R Z5290 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),Z5856,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R Z6828 u122 122),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z792 79),(R Z4980 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2028 u104 104),Z5538,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,Z6108,Z3018,Z3018⟩,⟨Z3799,(R (R Z7027 u70 70) u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R Z7105 u118 118),(R u65 Z19 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5008 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2121,Z5563,Z2121,Z2121⟩,⟨Z3086,(R Z6168 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z258,Z4680,(R (R (R Z7442 u85 85) u94 94) u118 118),Z258⟩,⟨(R Z1309 u18 18),Z5115,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2377,Z5686,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R Z6476 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4816 u36 36),(R Z7679 u108 108),(R u106 Z492 106)⟩,⟨Z1506,(R Z5234 u84 84),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5783 u36 36),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3451,Z6692,Z3451,Z3451⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4907 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5440,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2824 63),Z5984,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3647,(R Z6920 u70 70),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7150 u118 118),(R u1 Z42 1)⟩,⟨Z1141,(R (R Z5026 u38 38) u76 76),Z1141,Z1141⟩,⟨Z2212,(R Z5589 u38 38),Z2212,Z2212⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6286 u118 118),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4745 u76 76),(R (R (R Z7482 u85 85) u108 108) u122 122),(R u79 Z331 79)⟩,⟨Z1388,Z5142,Z1388,Z1388⟩,⟨Z2394,(R Z5717 u38 38),Z2394,Z2394⟩,⟨(R u63 Z3270 63),(R (R Z6526 u94 94) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4835,(R (R Z7707 u94 94) u108 108),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5257 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z5806 u38 38),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3512,(R (R Z6729 u70 70) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z5478 u38 38),Z1912,Z1912⟩,⟨Z2870,(R Z6038 u70 70),Z2870,Z2870⟩,⟨Z3706,(R Z6965 u70 70),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4151 u36 36),(R Z7338 u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5052 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5619 u38 38),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3175,(R (R Z6330 u85 85) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4764,(R (R Z7586 u94 94) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1405,(R Z5160 u38 38),Z1405,Z1405⟩,⟨(R u40 Z2469 40),Z5741,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3317,(R (R Z6563 u98 98) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z591,Z4856,(R (R Z7767 u98 98) u122 122),Z591⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5275 u36 36) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2687,Z5828,Z2687,Z2687⟩,⟨Z3566,Z6806,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z760 15),(R Z4964 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1983 40),(R Z5511 u36 36),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2955 113),(R Z6080 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4464,(R Z7415 u85 85),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1282 u81 81),(R Z5070 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2330,Z5660,Z2330,Z2330⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6430 u108 108),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4782 u84 84),(R Z7635 u94 94),(R u65 Z450 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5188,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),(R (R Z5760 u36 36) u38 38),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R Z6654 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z671,Z4881,Z671,Z671⟩,⟨Z1796,(R Z5300 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z5864,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z6836 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4986 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2040 40),(R (R Z5542 u36 36) u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),Z6124,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3811,(R (R Z7034 u70 70) u118 118),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7116 u118 118),(R u65 Z24 65)⟩,⟨Z978,(R (R (R Z5012 u36 36) u38 38) u76 76),Z978,Z978⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5575,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3093,Z6244,Z3093,Z3093⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4696,(R (R (R Z7451 u85 85) u98 98) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R u82 Z1328 82),Z5126,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u106 Z2381 106),Z5702,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R Z6488 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4821,(R Z7684 u122 122),(R u106 Z504 106)⟩,⟨Z1513,(R (R Z5238 u38 38) u84 84),Z1513,Z1513⟩,⟨(R u49 Z2597 49),(R Z5787 u36 36),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z6704 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4912 u38 38) u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5453,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),(R Z5988 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R (R Z6931 u70 70) u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4052 u76 76),(R (R Z7165 u108 108) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1153 u24 24),(R Z5031 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,(R Z5598 u36 36),Z2231,Z2231⟩,⟨(R u63 Z3127 63),(R Z6300 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4749 u76 76),(R Z7567 u94 94),(R u79 Z341 79)⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5722 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z6532 u94 94) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z567,(R Z4839 u36 36),(R (R (R Z7726 u94 94) u108 108) u122 122),Z567⟩,⟨Z1619,(R Z5262 u84 84),Z1619,Z1619⟩,⟨Z2652,(R Z5810 u38 38),Z2652,Z2652⟩,⟨Z3522,(R Z6746 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4932 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1919,Z5485,Z1919,Z1919⟩,⟨(R u88 Z2892 88),(R Z6050 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3722,(R (R Z6969 u70 70) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4209 u84 84),(R (R Z7343 u94 94) u98 98),(R u65 Z130 65)⟩,⟨Z1256,(R Z5056 u76 76),Z1256,Z1256⟩,⟨Z2300,Z5630,Z2300,Z2300⟩,⟨Z3188,(R (R Z6342 u85 85) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z415 1),(R Z4769 u84 84),(R (R Z7595 u98 98) u118 118),(R u1 Z415 1)⟩,⟨Z1409,(R Z5164 u38 38),Z1409,Z1409⟩,⟨(R Z2503 u108 108),Z5747,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3322,(R (R Z6568 u98 98) u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z622 15),(R Z4860 u36 36),(R (R Z7810 u108 108) u118 118),(R u15 Z622 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5280 u38 38) u84 84),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2696 u84 84),Z5832,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3577,Z6815,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z764 15),(R Z4968 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1993,(R Z5522 u36 36),Z1993,Z1993⟩,⟨Z2966,(R Z6091 u70 70),Z2966,Z2966⟩,⟨Z3763,(R (R (R Z6991 u70 70) u94 94) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4568 u36 36),(R (R Z7424 u85 85) u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1287 u81 81),(R Z5092 u36 36),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2343,(R Z5664 u36 36),Z2343,Z2343⟩,⟨(R u63 Z3233 63),Z6440,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,(R Z4803 u36 36),(R Z7640 u94 94),Z460⟩,⟨Z1452,(R Z5210 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z5765 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R Z6668 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z685,Z4892,Z685,Z685⟩,⟨Z1800,(R Z5304 u84 84),Z1800,Z1800⟩,⟨(R Z2775 u22 22),(R Z5914 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3618,(R Z6875 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z4990 u76 76),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5548 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3051 127),(R Z6132 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3817,(R Z7063 u108 108),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7074 u85 85),(R u1 Z5 1)⟩,⟨Z926,(R Z4998 u76 76),Z926,Z926⟩,⟨(R Z2107 u42 42),(R Z5554 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6152 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4604 u38 38),(R Z7431 u85 85),(R u1 Z201 1)⟩,⟨Z1294,Z5104,Z1294,Z1294⟩,⟨Z2351,(R Z5674 u38 38),Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z6450 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z480,Z4809,(R (R Z7647 u98 98) u108 108),Z480⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5222 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2541,(R Z5776 u36 36),Z2541,Z2541⟩,⟨Z3417,(R (R Z6682 u108 108) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z693,Z4899,Z693,Z693⟩,⟨Z1812,(R Z5310 u84 84),Z1812,Z1812⟩,⟨Z2806,(R Z5954 u70 70),Z2806,Z2806⟩,⟨Z3635,(R (R Z6886 u70 70) u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7125 u94 94),(R u65 Z32 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5018 u36 36) u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2191,Z5582,Z2191,Z2191⟩,⟨Z3106,(R Z6254 u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z308 15),(R Z4737 u76 76),(R Z7464 u85 85),(R u15 Z308 15)⟩,⟨Z1361,Z5134,Z1361,Z1361⟩,⟨(R u106 Z2387 106),(R Z5709 u36 36),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3263 127),(R Z6500 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4826,(R (R Z7691 u94 94) u98 98),(R u15 Z517 15)⟩,⟨Z1553,(R Z5246 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2621 113),(R Z5793 u38 38),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z6712 u118 118) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z730 15),(R Z4919 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1899,(R Z5467 u36 36),Z1899,Z1899⟩,⟨(R u127 Z2850 127),Z6019,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3691,(R (R (R Z6941 u70 70) u85 85) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4092 u76 76),(R Z7295 u85 85),(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5043 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2240 u108 108),Z5606,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z6308 u85 85) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,Z4756,(R Z7577 u122 122),Z353⟩,⟨Z1398,(R Z5152 u36 36),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5728,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6548 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z581,Z4848,(R (R Z7736 u98 98) u108 108),Z581⟩,⟨(R Z1631 u24 24),(R Z5267 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u36 36),(R Z5815 u38 38),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3542,(R Z6781 u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z752 79),(R Z4955 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5499,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6059 u70 70) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R (R Z6977 u70 70) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z162,(R Z4241 u84 84),(R (R Z7352 u94 94) u122 122),Z162⟩,⟨Z1264,(R Z5062 u84 84),Z1264,Z1264⟩,⟨Z2317,Z5649,Z2317,Z2317⟩,⟨Z3197,Z6404,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4774 u36 36) u84 84),(R (R Z7626 u108 108) u122 122),(R u65 Z434 65)⟩,⟨Z1414,Z5170,Z1414,Z1414⟩,⟨(R u49 Z2511 49),Z5752,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z6596 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z648 79),(R Z4867 u36 36),(R (R (R Z7848 u108 108) u118 118) u122 122),(R u79 Z648 79)⟩,⟨Z1765,(R Z5287 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2701 49),Z5853,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3593,Z6825,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z786 79),(R Z4975 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),(R Z5533 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z6099 u70 70) u122 122),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3793,(R (R Z7011 u70 70) u108 108),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3845,(R Z7096 u94 94),(R u1 Z9 1)⟩,⟨Z941,(R (R Z5003 u38 38) u76 76),Z941,Z941⟩,⟨(R u106 Z2113 106),(R Z5558 u38 38),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3082,(R Z6163 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z238 65),(R Z4616 u38 38),(R (R Z7436 u85 85) u94 94),(R u65 Z238 65)⟩,⟨Z1301,Z5112,Z1301,Z1301⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5679 u38 38),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),Z6460,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4813,(R Z7658 u118 118),(R Z484 u42 42)⟩,⟨Z1501,(R (R Z5226 u38 38) u84 84),Z1501,Z1501⟩,⟨(R u49 Z2546 49),(R Z5780 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R (R Z6687 u108 108) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z697,Z4903,Z697,Z697⟩,⟨Z1817,Z5428,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z5970 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R (R Z6896 u70 70) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R (R Z7136 u98 98) u122 122),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z5023 u38 38) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6276 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4741 u36 36) u76 76),(R (R Z7479 u85 85) u108 108),(R u15 Z318 15)⟩,⟨Z1370,(R Z5138 u36 36),Z1370,Z1370⟩,⟨(R u106 Z2391 106),(R Z5714 u36 36),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3267 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4830,(R (R (R Z7696 u94 94) u98 98) u122 122),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5254 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z5803 u38 38),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R Z6721 u70 70) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4924 u76 76) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1906,(R Z5473 u38 38),Z1906,Z1906⟩,⟨Z2860,(R Z6028 u122 122),Z2860,Z2860⟩,⟨Z3701,(R Z6959 u70 70),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u76 76),(R Z7321 u94 94),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5049 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2252,(R Z5613 u36 36),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z6319 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4760,(R (R Z7583 u94 94) u108 108),(R Z374 u24 24)⟩,⟨Z1402,(R Z5156 u36 36),Z1402,Z1402⟩,⟨Z2466,Z5738,Z2466,Z2466⟩,⟨(R u127 Z3299 127),(R Z6559 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z588,Z4853,(R (R (R Z7762 u98 98) u108 108) u122 122),Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5272 u36 36) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2681,Z5825,Z2681,Z2681⟩,⟨Z3559,(R Z6790 u85 85),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z757 79),(R Z4961 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z6064 u70 70) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3741,(R (R (R Z6982 u70 70) u94 94) u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4416,(R (R Z7397 u118 118) u122 122),(R Z167 u36 36)⟩,⟨Z1271,(R Z5067 u84 84),Z1271,Z1271⟩,⟨Z2327,(R Z5654 u38 38),Z2327,Z2327⟩,⟨Z3201,(R Z6412 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z446 65),(R Z4779 u84 84),(R (R Z7632 u118 118) u122 122),(R u65 Z446 65)⟩,⟨Z1433,Z5182,Z1433,Z1433⟩,⟨(R u49 Z2524 49),(R (R Z5757 u36 36) u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z6612 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z659 79),(R Z4873 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),(R Z5291 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),Z5857,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,(R (R Z6829 u94 94) u98 98),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4981 u36 36) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,Z5539,Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6112 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3800,(R (R Z7028 u70 70) u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7107 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5009 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2135,Z5564,Z2135,Z2135⟩,⟨Z3087,(R Z6234 u85 85),Z3087,Z3087⟩⟩,⟨⟨(R Z268 u22 22),Z4684,(R (R (R Z7443 u85 85) u94 94) u122 122),(R Z268 u22 22)⟩,⟨(R u82 Z1316 82),(R Z5117 u36 36),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2378,Z5698,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z6483,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4817 u38 38),(R (R Z7680 u108 108) u118 118),(R u106 Z495 106)⟩,⟨Z1507,(R Z5235 u84 84),Z1507,Z1507⟩,⟨Z2594,(R Z5784 u36 36),Z2594,Z2594⟩,⟨Z3452,(R Z6696 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u70 70),(R Z4909 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5443,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u63 Z2826 63),(R Z5985 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R (R Z6921 u70 70) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7161 u118 118),(R u1 Z44 1)⟩,⟨Z1142,(R (R Z5027 u38 38) u76 76),Z1142,Z1142⟩,⟨Z2214,Z5595,Z2214,Z2214⟩,⟨Z3124,(R Z6288 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z334 79),(R Z4746 u76 76),(R (R Z7486 u85 85) u118 118),(R u79 Z334 79)⟩,⟨Z1389,Z5143,Z1389,Z1389⟩,⟨Z2398,(R Z5719 u38 38),Z2398,Z2398⟩,⟨(R u63 Z3271 63),(R (R Z6528 u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4836,(R (R Z7723 u94 94) u108 108),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5258 u36 36) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z5807 u38 38),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3514,(R (R Z6730 u70 70) u122 122),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,(R Z5479 u38 38),Z1913,Z1913⟩,⟨(R u40 Z2871 40),(R Z6040 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3716,(R (R Z6966 u70 70) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4156 u38 38),Z7340,(R u65 Z127 65)⟩,⟨Z1235,(R Z5053 u76 76),Z1235,Z1235⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5621 u38 38),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3177,(R (R Z6332 u85 85) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z406,Z4765,(R (R Z7587 u94 94) u122 122),Z406⟩,⟨Z1406,(R Z5161 u38 38),Z1406,Z1406⟩,⟨Z2477,Z5743,Z2477,Z2477⟩,⟨Z3318,(R (R Z6564 u98 98) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4857,(R (R (R Z7768 u98 98) u118 118) u122 122),Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5276 u36 36) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2690,Z5829,Z2690,Z2690⟩,⟨Z3572,(R Z6807 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z761 15),(R Z4965 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1984 40),Z5517,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2956 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,(R (R Z6988 u70 70) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4520 u38 38),(R (R Z7418 u85 85) u108 108),(R Z190 u84 84)⟩,⟨(R Z1283 u81 81),(R Z5071 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2338,Z5661,Z2338,Z2338⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6432 u108 108),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4783 u84 84),(R Z7637 u94 94),(R u65 Z452 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5189,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),(R Z5762 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z6656 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z676,Z4882,Z676,Z676⟩,⟨Z1797,(R Z5301 u84 84),Z1797,Z1797⟩,⟨(R (R Z2750 u85 85) u118 118),Z5867,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3615,(R (R Z6837 u94 94) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4987 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2050 40),(R Z5545 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3045 127),(R Z6126 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3813,(R (R Z7035 u70 70) u122 122),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R Z7117 u122 122),(R u65 Z25 65)⟩,⟨Z979,(R (R Z5013 u36 36) u76 76),Z979,Z979⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),Z5577,(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨Z3094,Z6246,Z3094,Z3094⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4731,(R (R (R Z7452 u85 85) u98 98) u122 122),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5127,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2382,Z5704,Z2382,Z2382⟩,⟨(R u127 Z3258 127),(R Z6492 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4822,(R Z7685 u118 118),(R u106 Z505 106)⟩,⟨Z1516,(R Z5239 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z5788 u36 36),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z6706 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4913 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1871,(R Z5455 u38 38),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z5991 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R (R Z6934 u70 70) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z4072 u76 76),(R (R Z7166 u108 108) u122 122),Z88⟩,⟨(R Z1154 u24 24),(R Z5032 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R Z5599 u38 38),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z6301 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4750 u76 76),(R Z7568 u98 98),(R u79 Z343 79)⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5723 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6535 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z569,(R Z4840 u38 38),(R Z7727 u94 94),Z569⟩,⟨(R Z1627 u24 24),(R Z5263 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2654,(R Z5811 u38 38),Z2654,Z2654⟩,⟨Z3524,Z6767,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4933 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1920,Z5486,Z1920,Z1920⟩,⟨(R u88 Z2903 88),(R Z6052 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3726,(R (R Z6970 u70 70) u122 122),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z139,(R Z4211 u84 84),(R (R Z7348 u94 94) u108 108),Z139⟩,⟨Z1257,(R Z5058 u84 84),Z1257,Z1257⟩,⟨Z2301,Z5639,Z2301,Z2301⟩,⟨Z3190,(R (R Z6344 u85 85) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u1 Z420 1),(R Z4770 u84 84),(R (R Z7596 u98 98) u122 122),(R u1 Z420 1)⟩,⟨Z1410,Z5166,Z1410,Z1410⟩,⟨(R Z2504 u104 104),Z5748,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z634 15),(R Z4863 u36 36),(R (R Z7811 u108 108) u122 122),(R u15 Z634 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5281 u38 38) u84 84),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2697 u84 84),Z5833,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3578,(R Z6816 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4969 u36 36) u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2003,(R Z5523 u38 38),Z2003,Z2003⟩,⟨Z2972,(R Z6092 u70 70),Z2972,Z2972⟩,⟨Z3764,(R (R (R Z6996 u70 70) u98 98) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,(R Z4577 u36 36),(R Z7425 u85 85),Z194⟩,⟨Z1288,(R Z5093 u38 38),Z1288,Z1288⟩,⟨Z2344,(R Z5668 u36 36),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6444 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z462,(R Z4804 u38 38),(R (R Z7641 u94 94) u118 118),Z462⟩,⟨Z1464,(R Z5211 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z5766 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z6672 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z688,Z4893,Z688,Z688⟩,⟨Z1801,(R Z5305 u84 84),Z1801,Z1801⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5915 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3619,(R (R Z6876 u108 108) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4991 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5549 u36 36),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z3056 127),Z6136,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3820,(R Z7066 u118 118),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R (R Z7080 u85 85) u118 118),(R u1 Z6 1)⟩,⟨Z936,(R Z5000 u76 76),Z936,Z936⟩,⟨(R Z2108 u42 42),(R Z5555 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,Z6158,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z206 1),(R Z4605 u38 38),(R (R Z7432 u85 85) u118 118),(R u1 Z206 1)⟩,⟨Z1295,(R Z5105 u36 36),Z1295,Z1295⟩,⟨Z2352,(R Z5676 u38 38),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z6452 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4810,(R Z7649 u98 98),(R Z481 u42 42)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5223 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2542 49),(R Z5777 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R Z6683 u108 108) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z694,Z4900,Z694,Z694⟩,⟨Z1813,(R Z5311 u84 84),Z1813,Z1813⟩,⟨(R u63 Z2808 63),(R Z5956 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3637,(R Z6888 u70 70),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3875,(R (R Z7126 u94 94) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5019 u36 36) u76 76),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2192,Z5583,Z2192,Z2192⟩,⟨Z3115,(R Z6256 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z309 15),(R Z4738 u76 76),(R Z7465 u85 85),(R u15 Z309 15)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨Z2388,(R Z5711 u36 36),Z2388,Z2388⟩,⟨Z3264,(R Z6504 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z518 15),Z4827,(R (R (R Z7692 u94 94) u98 98) u108 108),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5794 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z6718 u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R Z4920 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1900,(R Z5469 u36 36),Z1900,Z1900⟩,⟨(R u127 Z2852 127),(R Z6022 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3692,(R (R Z6943 u70 70) u85 85),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4100 u76 76),(R Z7299 u85 85),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5044 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2241,Z5607,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R Z6310 u85 85) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4757,(R (R Z7578 u94 94) u98 98),(R u40 Z357 40)⟩,⟨Z1399,(R Z5153 u36 36),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5729,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z6551 u98 98) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z585,(R Z4849 u36 36),(R (R Z7743 u98 98) u108 108),Z585⟩,⟨(R u88 Z1649 88),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2671 u36 36),(R Z5816 u38 38),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3543,(R (R Z6782 u85 85) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4956 u36 36) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5503,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2927 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3737,(R Z6979 u70 70),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4243 u84 84),(R (R Z7360 u98 98) u118 118),(R Z163 u36 36)⟩,⟨Z1265,(R (R Z5063 u36 36) u84 84),Z1265,Z1265⟩,⟨Z2318,Z5650,Z2318,Z2318⟩,⟨Z3198,(R Z6406 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4775 u38 38) u84 84),Z7627,(R u65 Z437 65)⟩,⟨Z1421,Z5178,Z1421,Z1421⟩,⟨(R u49 Z2514 49),(R (R Z5753 u36 36) u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z6599 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z4868 u38 38),(R (R Z7851 u118 118) u122 122),(R u79 Z656 79)⟩,⟨Z1782,(R Z5288 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2705 49),Z5854,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3594,Z6826,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z787 79),(R Z4976 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2025 u104 104),Z5534,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2990 u42 42),(R (R Z6100 u70 70) u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3794,(R (R Z7022 u70 70) u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R Z7097 u98 98),(R u1 Z12 1)⟩,⟨Z960,(R Z5004 u76 76),Z960,Z960⟩,⟨(R u106 Z2115 106),Z5560,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3083,(R Z6164 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4620 u38 38),(R (R (R Z7439 u85 85) u94 94) u108 108),(R (R Z244 u70 70) u85 85)⟩,⟨Z1304,Z5113,Z1304,Z1304⟩,⟨(R u106 Z2375 106),Z5683,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3251 127),Z6470,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4814,(R Z7662 u108 108),(R Z485 u42 42)⟩,⟨Z1503,(R Z5231 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z5781 u36 36),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z6688 u108 108) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z704,(R (R Z4904 u76 76) u84 84),Z704,Z704⟩,⟨Z1854,Z5431,Z1854,Z1854⟩,⟨(R u63 Z2820 63),Z5980,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3644,(R (R Z6899 u70 70) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7143 u118 118),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R (R Z5024 u38 38) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2210,Z5587,Z2210,Z2210⟩,⟨(R (R Z3121 u108 108) u122 122),Z6280,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4742 u38 38) u76 76),(R (R Z7480 u85 85) u108 108),(R u15 Z320 15)⟩,⟨Z1371,(R Z5139 u38 38),Z1371,Z1371⟩,⟨(R u106 Z2392 106),(R Z5715 u36 36),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3268 63),(R Z6522 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4832,(R Z7702 u94 94),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5255 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5804 u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3508,(R (R Z6726 u70 70) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4925 u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1907,(R Z5475 u38 38),Z1907,Z1907⟩,⟨(R u40 Z2862 40),(R Z6030 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3703,(R (R Z6960 u70 70) u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4116 u76 76),(R Z7332 u94 94),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5050 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2261,(R Z5614 u36 36),Z2261,Z2261⟩,⟨(R u127 Z3165 127),(R Z6320 u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4762,(R Z7584 u94 94),(R u88 Z385 88)⟩,⟨Z1403,(R Z5157 u38 38),Z1403,Z1403⟩,⟨Z2467,Z5739,Z2467,Z2467⟩,⟨(R u127 Z3300 127),(R Z6560 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z589,Z4854,(R (R Z7764 u98 98) u118 118),Z589⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5273 u36 36) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,Z5826,Z2684,Z2684⟩,⟨Z3560,(R (R Z6791 u85 85) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z758,(R Z4962 u76 76),Z758,Z758⟩,⟨(R u40 Z1978 40),Z5507,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2952 113),(R Z6068 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,(R (R Z6983 u70 70) u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z174,(R Z4436 u38 38),(R (R Z7412 u85 85) u94 94),Z174⟩,⟨Z1274,(R Z5068 u84 84),Z1274,Z1274⟩,⟨Z2328,Z5655,Z2328,Z2328⟩,⟨(R (R Z3224 u118 118) u122 122),Z6416,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4780 u84 84),(R (R Z7633 u94 94) u98 98),(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5184,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2525 113),(R (R Z5758 u36 36) u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z6624 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z660 79),(R Z4874 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R Z5298 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2724,Z5859,Z2724,Z2724⟩,⟨Z3603,(R (R Z6834 u94 94) u108 108),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4982 u38 38) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z2038 40),Z5540,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3025 63),Z6120,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3803,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7108 u98 98),(R u65 Z21 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5010 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u106 Z2169 106),Z5573,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3091,(R Z6236 u85 85),Z3091,Z3091⟩⟩,⟨⟨(R Z269 u38 38),Z4685,(R (R Z7445 u85 85) u98 98),(R Z269 u38 38)⟩,⟨Z1317,(R Z5118 u38 38),Z1317,Z1317⟩,⟨(R u106 Z2379 106),Z5700,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3255 127),Z6484,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z502,Z4818,(R (R Z7681 u108 108) u122 122),Z502⟩,⟨Z1510,(R Z5236 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2595 49),(R Z5785 u36 36),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z6700 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R Z720 u94 94),(R Z4910 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5445 u38 38),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2829,(R Z5986 u94 94),Z2829,Z2829⟩,⟨Z3663,(R (R Z6927 u70 70) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R Z7163 u108 108),(R u65 Z63 65)⟩,⟨Z1148,(R (R Z5028 u38 38) u76 76),Z1148,Z1148⟩,⟨Z2229,Z5596,Z2229,Z2229⟩,⟨(R u63 Z3125 63),(R Z6290 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4747 u76 76),(R (R Z7487 u85 85) u122 122),(R u79 Z335 79)⟩,⟨Z1390,Z5144,Z1390,Z1390⟩,⟨Z2401,(R Z5720 u38 38),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z6530 u94 94) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4837,(R (R Z7724 u94 94) u108 108),(R u79 Z557 79)⟩,⟨Z1606,(R (R Z5259 u38 38) u84 84),Z1606,Z1606⟩,⟨Z2645,(R Z5808 u38 38),Z2645,Z2645⟩,⟨Z3517,(R Z6737 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4929 u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,(R Z5480 u38 38),Z1917,Z1917⟩,⟨(R u40 Z2873 40),(R (R Z6042 u70 70) u85 85),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3718,(R Z6967 u70 70),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4176,(R Z7341 u118 118),(R u65 Z128 65)⟩,⟨Z1236,(R Z5054 u76 76),Z1236,Z1236⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5622 u38 38),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3182,(R Z6336 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z408 1),Z4766,(R (R Z7592 u98 98) u108 108),(R u1 Z408 1)⟩,⟨Z1407,(R Z5162 u38 38),Z1407,Z1407⟩,⟨(R (R Z2501 u104 104) u108 108),Z5744,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3320,(R (R Z6566 u98 98) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),Z4858,(R (R Z7789 u108 108) u118 118),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5277 u38 38) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2694,Z5830,Z2694,Z2694⟩,⟨Z3574,(R Z6808 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z762 15),(R Z4966 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,(R (R Z6989 u70 70) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4555 u36 36) u38 38),(R (R Z7422 u85 85) u122 122),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1285 u81 81),(R Z5072 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2339,Z5662,Z2339,Z2339⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),Z6436,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z455,Z4799,(R (R Z7638 u94 94) u108 108),Z455⟩,⟨(R (R Z1446 u76 76) u84 84),Z5191,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),(R Z5763 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z6660,Z3376,Z3376⟩⟩,⟨⟨Z678,Z4890,Z678,Z678⟩,⟨Z1798,(R Z5302 u84 84),Z1798,Z1798⟩,⟨Z2755,Z5869,Z2755,Z2755⟩,⟨Z3616,(R (R Z6838 u94 94) u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5546 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z3049 127),(R Z6128 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3814,(R (R (R Z7036 u70 70) u118 118) u122 122),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R (R Z7118 u94 94) u98 98),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5015 u36 36) u76 76),Z980,Z980⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z5578,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨Z3095,Z6248,Z3095,Z3095⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4733 u76 76),(R Z7453 u85 85),(R (R Z273 u22 22) u38 38)⟩,⟨Z1341,(R Z5128 u36 36),Z1341,Z1341⟩,⟨Z2383,Z5706,Z2383,Z2383⟩,⟨(R u127 Z3259 127),(R (R Z6493 u94 94) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4823,(R Z7686 u122 122),(R Z506 u76 76)⟩,⟨Z1519,(R Z5243 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2607 49),(R Z5790 u38 38),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3462,(R Z6707 u122 122),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),(R Z4916 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z5460,Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z5992 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4084 u36 36) u76 76),(R Z7168 u118 118),(R u1 Z89 1)⟩,⟨(R u88 Z1161 88),(R Z5033 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2236 u108 108),Z5600,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6302 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4751 u84 84),(R Z7573 u108 108),(R u79 Z344 79)⟩,⟨Z1395,(R (R Z5148 u36 36) u38 38),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5724 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6536 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z575,Z4841,(R (R Z7730 u94 94) u118 118),Z575⟩,⟨(R Z1628 u24 24),(R Z5264 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2660,(R Z5812 u38 38),Z2660,Z2660⟩,⟨Z3536,(R Z6768 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4934 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1922,Z5495,Z1922,Z1922⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6054 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3729,(R (R Z6971 u70 70) u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,(R Z4221 u84 84),(R Z7349 u94 94),Z141⟩,⟨Z1259,(R Z5059 u84 84),Z1259,Z1259⟩,⟨Z2303,Z5640,Z2303,Z2303⟩,⟨Z3194,(R (R Z6346 u85 85) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z421 1),(R Z4771 u84 84),(R Z7623 u108 108),(R u1 Z421 1)⟩,⟨Z1411,Z5167,Z1411,Z1411⟩,⟨(R (R Z2505 u104 104) u108 108),Z5749,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),(R Z4864 u36 36),(R (R Z7844 u108 108) u118 118),(R u79 Z645 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5282 u38 38) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2698 u84 84),Z5834,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3579,(R Z6818 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4970 u38 38) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,Z5530,Z2015,Z2015⟩,⟨Z2978,(R (R Z6094 u70 70) u118 118),Z2978,Z2978⟩,⟨Z3765,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4579 u36 36),(R Z7426 u85 85),(R u1 Z195 1)⟩,⟨Z1289,Z5098,Z1289,Z1289⟩,⟨Z2345,(R Z5669 u36 36),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z6447 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z465,Z4805,(R (R Z7642 u94 94) u122 122),Z465⟩,⟨Z1465,(R Z5218 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z5767 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z6674 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z689,Z4894,Z689,Z689⟩,⟨Z1808,(R Z5307 u84 84),Z1808,Z1808⟩,⟨(R (R Z2777 u22 22) u38 38),Z5918,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3620,(R Z6881 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z917,(R (R Z4992 u36 36) u76 76),Z917,Z917⟩,⟨Z2083,(R Z5550 u36 36),Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6140,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3823,(R Z7070 u85 85),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30166 ok30166)
