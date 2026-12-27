import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067521) (lf 118760543928356) (lf 57349)) (node (lf 15944730714125) (lf 878301994572759086) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575901) (lf 9150485866255372320796) (lf 4362575901) (lf 4362575901)) (node (lf 16913244316) (lf 1004411579963850794) (lf 16913244316) (lf 16913244316))) (node (node (lf 9740205138888510980100) (lf 3326245) (lf 127554758180906) (lf 9740205138888510980100)) (node (lf 270361) (lf 1116998271643877440) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 963870381587398710) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 1044950575089516626) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3539287) (lf 990910678431400004) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 7084333429808762830864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893198023) (lf 9298276015816687157320) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 14496628744) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 878301992559493136) (lf 1677910035) (lf 1677910035)) (node (lf 135801968418967) (lf 9297996766251510611992) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 990896930777956364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 990873288056274964) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1335435) (lf 3195139) (lf 16375513124) (lf 1335435)) (node (lf 121506572230797) (lf 1080971124630487086) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 12819251250) (lf 1925349) (lf 1925349))) (node (node (lf 13490069641) (lf 3359031) (lf 7748515317645549535288) (lf 13490069641)) (node (lf 1368227) (lf 131952334995532) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 900822185693216826) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063176) (lf 15570821224) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187983) (lf 3260771) (lf 120959567364166) (lf 1187983)) (node (lf 16174669969) (lf 7896071233846752313360) (lf 16174669969) (lf 16174669969)) (node (lf 1728595) (lf 1135026961187029076) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1044912086343516172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 1134996725959720976) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 83568521478168) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278171) (lf 891817739512496148) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 7305793440084505690132) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 8117459196424061763622) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 1135007172595253302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 8855337970971087274030) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 12819333180) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3547567) (lf 120958627840056) (lf 13624500363)) (node (lf 1368201) (lf 136352529055828) (lf 1368201) (lf 1368201)) (node (lf 128107668906121) (lf 105558754033728) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960527) (lf 81372987424776) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570453523) (lf 3178869) (lf 120960372670546) (lf 5570453523)) (node (lf 12550824083) (lf 9298275985030361579536) (lf 12550824083) (lf 12550824083)) (node (lf 8929206034056095482002) (lf 860285394489851912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 6936777489418304241676) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394325) (lf 107212584943640) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711688377) (lf 9150666008041444212760) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 105015306240036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 8117513229723985657876) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 6936804527508742930474) (lf 10134560903)) (node (lf 1269911) (lf 1116994973108994106) (lf 1269911) (lf 1269911)) (node (lf 97926090784102505085681668) (lf 9298276001523035996206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 122610043633734) (lf 16040927463) (lf 16040927463))) (node (node (lf 85771370446980) (lf 3359055) (lf 120958896275516) (lf 85771370446980)) (node (lf 129205167055019) (lf 6715299469142098378768) (lf 129205167055019) (lf 129205167055019)) (node (lf 981897982089117834) (lf 9298140903429819285568) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202318730371182) (lf 8117414143935113560072) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152768077972) (lf 7600842268271616311320) (lf 134152768077972) (lf 134152768077972)) (node (lf 47834326425623) (lf 1099000913752653832) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554777) (lf 108861046964236) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 878307490923020316) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 837755297698627612) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 134153237332004) (lf 6241820749) (lf 6241820749)) (node (lf 2105583) (lf 11408850980) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 286739) (lf 1056881) (lf 1098989367538040868) (lf 286739)) (node (lf 51129237020685) (lf 878307492130979886) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559227) (lf 1080949679992700956) (lf 12953559227) (lf 12953559227)) (node (lf 23623368796) (lf 12819185706) (lf 23623368796) (lf 23623368796))) (node (node (lf 84122371432583) (lf 3309863) (lf 972886383109128242) (lf 84122371432583)) (node (lf 10805813401) (lf 109964249628744) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 1080963973643927606) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 1099000918718709842) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3490139) (lf 8560280149878373056580) (lf 1187857)) (node (lf 11745452199) (lf 7084369458605781860368) (lf 11745452199) (lf 11745452199)) (node (lf 13893165199) (lf 131948912214092) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 127552476479496) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 878307490117713936) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 864774696976515096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 14966423564) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615675) (lf 972868788909555732) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7231889380094826070054) (lf 7158066364012550996100)) (node (lf 121506840682645) (lf 1135014320159031342) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 7084387489496965791790) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 891817741928415288) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3277113) (lf 9002893914660080746552) (lf 5033271307)) (node (lf 1368103) (lf 138551552344140) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 102260219150394) (lf 13490512009) (lf 13490512009)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 3211625) (lf 8117513259410799607882) (lf 10805715085)) (node (lf 16174817425) (lf 900799095412162576) (lf 16174817425) (lf 16174817425)) (node (lf 63228026200147) (lf 9150666044325327929434) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980582645) (lf 6936723446222775697420) (lf 16980582645) (lf 16980582645))) (node (node (lf 31338296188937) (lf 783709901133471768) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526455) (lf 1134990677303197720) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 945860935041040404) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084829) (lf 8560172037099036901396) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 9002956955159259398182) (lf 13221601413)) (node (lf 270351) (lf 900822190994817082) (lf 270351) (lf 270351)) (node (lf 565315) (lf 95663149383726) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 945863686705791044) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3293509) (lf 134152767569976) (lf 42333143932939)) (node (lf 15637733513) (lf 1080981571400237142) (lf 15637733513) (lf 15637733513)) (node (lf 58829174317131) (lf 1116998268757835840) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194343) (lf 9127100424) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3342709) (lf 134154512400466) (lf 12013707411)) (node (lf 12416606357) (lf 7379400274593406222360) (lf 12416606357) (lf 12416606357)) (node (lf 64327135158341) (lf 1004410478170505224) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 972875385442549772) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394313) (lf 1080947480969371672) (lf 119307817394313) (lf 119307817394313)) (node (lf 33539064487979) (lf 7379481341585722294300) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 122608700391460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 990910675210174484) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 8560136020396645777450) (lf 13355835527)) (node (lf 1237135) (lf 900827140743299136) (lf 1237135) (lf 1237135)) (node (lf 125907571875973) (lf 864791189114060854) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 14966898758) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973575) (lf 3490127) (lf 972886384317087812) (lf 1140973575)) (node (lf 1053937981793255562) (lf 684626313834856464) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 109956800544840) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 972885280778911752) (lf 1974511) (lf 1974511))) (node (node (lf 10182981044251920580612) (lf 3383707) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 9297942723055982067736) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419007622332438) (lf 860280996711710732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956283609) (lf 115458116829196) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85232590957988797898440714) (lf 927848736091652124) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7010609527555859234970) (lf 7379562406379015110684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 1004410480183771174) (lf 6241755165) (lf 6241755165)) (node (lf 2056431) (lf 1044936275599491108) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204357) (lf 17249050865) (lf 1098993765584617508) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 927848737299611694) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 981870486714220572) (lf 16980091067) (lf 16980091067)) (node (lf 23623368736) (lf 1004410480989077554) (lf 23623368736) (lf 23623368736))) (node (node (lf 13490004103) (lf 3359023) (lf 9003001997752602951730) (lf 13490004103)) (node (lf 12953329817) (lf 1080973872671359048) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 9298276005921082507318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1769663) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035172900632860393480) (lf 3408225) (lf 9003056050843736145988) (lf 10035172900632860393480)) (node (lf 16040452263) (lf 9297978747454954586128) (lf 16040452263) (lf 16040452263)) (node (lf 13893181585) (lf 1117012562409111628) (lf 13893181585) (lf 13893181585)) (node (lf 68727597867123) (lf 7231790286609372577804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282175639) (lf 927848735286345744) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354006221000) (lf 1004393986301149204) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255135803) (lf 7231925398996240449556) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7231952430489609371686) (lf 2483101701)) (node (lf 103914386137229) (lf 878307492667850806) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 864786791067549742) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 118760075100216) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3506491) (lf 9002902921859335503928) (lf 9597722763)) (node (lf 10847144907794593103878) (lf 1080977173353726030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012101) (lf 900825483691229248) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 7231754255613330292744) (lf 16846250155) (lf 16846250155))) (node (node (lf 1319057) (lf 3285391) (lf 120959835799626) (lf 1319057)) (node (lf 63225878437907) (lf 79170474967056) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020456222141603906) (lf 122609103093823) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 972868788372684812) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 837759151089598488) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297241) (lf 1116976278525345816) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003542139091) (lf 990896931314827284) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 972886381095862292) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1098997067475222566) (lf 1006706695)) (node (lf 516119) (lf 927848738104918074) (lf 516119) (lf 516119)) (node (lf 1614019) (lf 9150512897748741242926) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 13154902084) (lf 1892455) (lf 1892455))) (node (node (lf 5167620109) (lf 3260743) (lf 107764756545596) (lf 5167620109)) (node (lf 15637880969) (lf 1135026963804553306) (lf 15637880969) (lf 15637880969)) (node (lf 99739700883462732043010058) (lf 9150512907644345892928) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 6567806576947399835656) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 3449251) (lf 15571026024) (lf 12013756563)) (node (lf 16443138197) (lf 8855139800492854706200) (lf 16443138197) (lf 16443138197)) (node (lf 51132995510293) (lf 1004418174752014344) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 8117396131735627300876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7969714099905612644488) (lf 1135014318682636312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 115461539381284) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609204125884) (lf 8560280123490093989908) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 108863060230186) (lf 7305658333200028598407)) (node (lf 8191210140627507527822) (lf 107215269232704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 8855301946572114755638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 122610043666506) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239495) (lf 3277139) (lf 972888583340376132) (lf 3154239495)) (node (lf 2885984269) (lf 6420169578360718196752) (lf 2885984269) (lf 2885984269)) (node (lf 1495245658989871172) (lf 1135017065582264392) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1990771) (lf 972886380290555912) (lf 1990771) (lf 1990771))) (node (node (lf 10268876947) (lf 89620667195420) (lf 10268876947) (lf 10268876947)) (node (lf 65424633258023) (lf 819738700702728216) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 882810539720867852) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 1098997065730392076) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 8043645193033766928412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 122610043371558) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 12616957988) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204359) (lf 17248952513) (lf 134154915053604) (lf 1204359)) (node (lf 86322065875085) (lf 107214061338670) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 9150566931048665137180) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 118760075051058) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3195187) (lf 103366441533496) (lf 110511187370117)) (node (lf 303139) (lf 113262784528460) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 8855301948771138011194) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 14765514844) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224996691971768328) (lf 3514795) (lf 115462009143366) (lf 1224996691971768328)) (node (lf 8781505959233624260750) (lf 7379562399781945344016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13826064528) (lf 1117005965339295822) (lf 13826064528) (lf 13826064528)) (node (lf 13724936103172250681428) (lf 747674506507878412) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159239) (lf 981891930814890000) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331224) (lf 8855337958876459368472) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1117012018962432152) (lf 860288693830090772) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 972885282792177702) (lf 4630618117)) (node (lf 6936696433977169445004) (lf 107214598209590) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705568800) (lf 9150449847353957941294) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 12819300408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3440961) (lf 115461069619256) (lf 11476787339)) (node (lf 12282290311) (lf 119857706909780) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 8855337980866691924032) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 666607514057605128) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3482023) (lf 990910679370924114) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 9298086833846011674640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1089990970954113218) (lf 1004384089891045384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 6567806579146423091212) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507017) (lf 900827138058944536) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515673) (lf 9150548914451132366872) (lf 1515673) (lf 1515673)) (node (lf 138003407855819) (lf 14966489108) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 8117477200926966628372) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 6789203553321033809962) (lf 4764852231)) (node (lf 1319063) (lf 963877535123947578) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 1080959575597416494) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3260747) (lf 111063291478076) (lf 702640716170477700)) (node (lf 32438747488267) (lf 1135043456478969976) (lf 32438747488267) (lf 32438747488267)) (node (lf 129207314800843) (lf 1116998268757901376) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7748461248061741924360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 3219847) (lf 9003056064037875679324) (lf 1220629)) (node (lf 16443220117) (lf 6862972505321892069400) (lf 16443220117) (lf 16443220117)) (node (lf 12544200348022960848916) (lf 1044940126038065160) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259515496) (lf 103363488743436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7969822190145161560200) (lf 878301993364799516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393267) (lf 819740899725983772) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294557) (lf 127556167467044) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 9003056024455457079316) (lf 974959) (lf 974959)))) (node (node (node (lf 40133852209157) (lf 3178789) (lf 990910676686569514) (lf 40133852209157)) (node (lf 4362346525) (lf 963877535526600768) (lf 4362346525) (lf 4362346525)) (node (lf 47833655336967) (lf 8855337975369133785142) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500755017) (lf 1099000918181838922) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745239183) (lf 3359063) (lf 8117513256112264724548) (lf 11745239183)) (node (lf 164930771042316) (lf 7600761199080276983824) (lf 164930771042316) (lf 164930771042316)) (node (lf 1695823) (lf 1135017065582329928) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 8117513223126915891208) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10268876933) (lf 878287698908119056) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 7379535382582227583000) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 909832137485139980) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 134149814779916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 900805692481929244) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832844956) (lf 1099000915765919782) (lf 14832844956) (lf 14832844956)) (node (lf 9445859000902036996286) (lf 990899676335603748) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 155653) (lf 8658034801) (lf 13288128548) (lf 155653)) (node (lf 18143888187405) (lf 837765199141748782) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389140541) (lf 9298059818845317169180) (lf 8389140541) (lf 8389140541)) (node (lf 1827035) (lf 118760074985514) (lf 1827035) (lf 1827035))) (node (node (lf 9740205143286557491204) (lf 3162407) (lf 134151828045866) (lf 9740205143286557491204)) (node (lf 4362346513) (lf 1116999922857476160) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 1116992771199696950) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 14094426194) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13892706439) (lf 3359067) (lf 1044953873959944260) (lf 13892706439)) (node (lf 11142328850567594852390) (lf 7379481334988652527632) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714443) (lf 981897974504865868) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 1098997065461956616) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 837759150552727568) (lf 1677910023) (lf 1677910023)) (node (lf 135801968320663) (lf 7379562404179991855128) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1044940126306500620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 9932406804) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3219847) (lf 6567806593440074252326) (lf 1597579)) (node (lf 121508719730843) (lf 1116988376039227438) (lf 121508719730843) (lf 121508719730843)) (node (lf 516155) (lf 819750795330633774) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1098983324385181746) (lf 1990885) (lf 1990885))) (node (node (lf 13490135177) (lf 3424567) (lf 972885284000137272) (lf 13490135177)) (node (lf 1400995) (lf 131954482479180) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 8855337977568157040698) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 15571083368) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 3309923) (lf 9003002008747719229510) (lf 88520417976457)) (node (lf 1581201) (lf 8043645186436697161744) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 1117024657037197396) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 9395535884) (lf 16712114419) (lf 16712114419))) (node (node (lf 13745439023113) (lf 1135014318145765392) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515703) (lf 981868287690899480) (lf 1515703) (lf 1515703)) (node (lf 67626206978123) (lf 1004411578487455764) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 7748515297854340235284) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 108862791794726) (lf 10000343173)) (node (lf 8117414157133615890572) (lf 1135014320695902262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526433) (lf 9150485876150976970798) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 14966816828) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 9003002001051137835064) (lf 7453250302387237781643)) (node (lf 1908903) (lf 138549404860500) (lf 1908903) (lf 1908903)) (node (lf 8560262138234951729288) (lf 963875879145537600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927727) (lf 9002677715489687502856) (lf 7449927727) (lf 7449927727))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 9003002015344788996178) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 6420169582758764707864) (lf 16308986035) (lf 16308986035)) (node (lf 51132995625029) (lf 860288693024784392) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7231925394598193938444) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 963853888912646168) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 9298239960631389061144) (lf 136902151184537) (lf 136902151184537)) (node (lf 8191345281055680184474) (lf 122607492284452) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 8560235087493820203028) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 7231952432688632627242) (lf 11208302727)) (node (lf 1269903) (lf 1116999922454822970) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 7379535399074901999670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 990900782491205702) (lf 16577798375) (lf 16577798375))) (node (node (lf 85771571798148) (lf 3408207) (lf 127555966140476) (lf 85771571798148)) (node (lf 129204361715851) (lf 7084234350616960499728) (lf 129204361715851) (lf 129204361715851)) (node (lf 1053955576127045770) (lf 9150666030031676768320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723048) (lf 103363220307976) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 46731190509573) (lf 3506557) (lf 46731190509573) (lf 46731190509573)) (node (lf 134153036513428) (lf 783709903683698712) (lf 134153036513428) (lf 134153036513428)) (node (lf 1540295949585891398) (lf 860268902083624972) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 136905775456473) (lf 8117477196528920117260) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644179) (lf 900827138327379996) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 8855274910680699322396) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 134155384815652) (lf 8389369941) (lf 8389369941)) (node (lf 2105567) (lf 11945787428) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969217) (lf 118761349333028) (lf 77978150488493595035746308)) (node (lf 51131384569877) (lf 900827139535339566) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 1116978477548535836) (lf 106115557187741) (lf 106115557187741)) (node (lf 23623073824) (lf 14966669354) (lf 23623073824) (lf 23623073824))) (node (node (lf 9731907719) (lf 3326247) (lf 108863597101106) (lf 9731907719)) (node (lf 10805813393) (lf 109964249694280) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 1116992771199762486) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 120960776134748) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9346855575561) (lf 3539291) (lf 120959433146436) (lf 9346855575561)) (node (lf 11745452175) (lf 7379517363785671557136) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 136347495596108) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 134149546344456) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 900827137522073616) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7896071238244798824472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 1098983321835044876) (lf 119311441666201) (lf 119311441666201)) (node (lf 8255332411) (lf 91269397528596) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7305676356389798494246) (lf 1089541)) (node (lf 103914654638221) (lf 837769597188259894) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 837765193840148526) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 1004411580903374904) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3309881) (lf 7748524324844804292664) (lf 2885804043)) (node (lf 30239724199943) (lf 113262784577614) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906183) (lf 1135009369000869946) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 630578717038575624) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715085) (lf 3260777) (lf 115462277578826) (lf 10805715085)) (node (lf 131954281660560) (lf 8855337954478412857360) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033483997203) (lf 122605479125012) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712114405) (lf 7231871351402665394188) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330320810210796666888) (lf 783715955561054232) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115288719513) (lf 927825091759816728) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765696388745191374874) (lf 1004418175557320724) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 70926889558109) (lf 107762072190996) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 990910676418134054) (lf 13221666949)) (node (lf 221207) (lf 900827140340645946) (lf 221207) (lf 221207)) (node (lf 581699) (lf 1116988373153185838) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1004418178778546244) (lf 15638241477) (lf 15638241477))) (node (node (lf 1946296333) (lf 3342661) (lf 7748515319844572790844) (lf 1946296333)) (node (lf 1515657) (lf 1135024766928781398) (lf 1515657) (lf 1515657)) (node (lf 58829979623499) (lf 1135012667535753280) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 6272640657369000624136) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 3252619) (lf 1044956074325377116) (lf 14161191059)) (node (lf 16443187379) (lf 702645109854011416) (lf 16443187379) (lf 16443187379)) (node (lf 46734814781461) (lf 1004411577682149384) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 97865930522636) (lf 16577650871) (lf 16577650871))) (node (node (lf 119309428072601) (lf 1080971123154092056) (lf 119309428072601) (lf 119309428072601)) (node (lf 32439015923739) (lf 783712102170083356) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 108864469516324) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1044953870738718740) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 103365502009386) (lf 11208417415)) (node (lf 1564823) (lf 105558217064483) (lf 1564823) (lf 1564823)) (node (lf 125357748953282) (lf 7600923349557583544374) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911015) (lf 1098987173548294214) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3539279) (lf 8117459212916736180292) (lf 3154255887)) (node (lf 1053944578863022218) (lf 8855121781696298680336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 981894675969966152) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952553) (lf 8117450172732132589576) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796951) (lf 7379517368183718068248) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 860285394758287372) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 990910674673303564) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361555) (lf 89620667334684) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 864776895462899740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1004411579695415334) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 12348489764) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335429) (lf 17249050817) (lf 120960775323684) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 95663149137955) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 1080949679992766492) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 891817741525762098) (lf 843877) (lf 843877))) (node (node (lf 84122371432581) (lf 3408175) (lf 127555295051826) (lf 84122371432581)) (node (lf 12953329809) (lf 1080973874818842696) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 7379562422871689527354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1827032) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1224988445433233416) (lf 3440993) (lf 134153572876356) (lf 1224988445433233416)) (node (lf 96218744414351) (lf 7084387473004291375120) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174932113) (lf 1135026961187029068) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867093) (lf 972858892767887372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429659287) (lf 107212048072720) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023607) (lf 900803493458673688) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311374549144) (lf 860280997248581652) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980599027) (lf 97866467393556) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 103365233573926) (lf 4630585349)) (node (lf 121506572181645) (lf 900827140072210486) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 7600923345159537033262) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 122610043519032) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3350935) (lf 111063023042616) (lf 10403029131)) (node (lf 10847144912192639614982) (lf 1117005970372755534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 7600959383852160712768) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 972854494452875272) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3375473) (lf 9003002010946742485066) (lf 1204243)) (node (lf 11289668611578869858322) (lf 981863889644388368) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438002440724053245970) (lf 122609640030271) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 8560036924712169029644) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462613) (lf 878304192119652376) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581241) (lf 1134990677303263256) (lf 1581241) (lf 1581241)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227422780) (lf 8117459186528457113620) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 9003001991155533185062) (lf 2617319431)) (node (lf 516111) (lf 102265520816186) (lf 516111) (lf 516111)) (node (lf 1630403) (lf 9298086850338686091310) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 14966882372) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 972886383780216892) (lf 81000833945388945089052676)) (node (lf 127555698213000) (lf 1135026965952036954) (lf 127555698213000) (lf 127555698213000)) (node (lf 99740291179273090748661770) (lf 9298086860234290741312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 6936741458422261956616) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 3506553) (lf 1099005866923688040) (lf 14161240211)) (node (lf 12685090965) (lf 9150287705672744402968) (lf 12685090965) (lf 12685090965)) (node (lf 64327672045589) (lf 118760074706952) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 8560117989505461846028) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7969822190145161576596) (lf 783715955829489692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 7084369465202851627036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 122609640030244) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 120956211920916) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1122313) (lf 3473695) (lf 111062083518506) (lf 1122313)) (node (lf 1318945) (lf 927848738507571264) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 9298023804341949300790) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 13557555274) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301985295) (lf 3293523) (lf 8117477227315245695044) (lf 5301985295)) (node (lf 4093992973) (lf 7084252365015470014480) (lf 4093992973) (lf 4093992973)) (node (lf 12249052438445024641036) (lf 8043708267617806041160) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852679251) (lf 108860778528776) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 138549404860483) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 8855256894083166552088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1004410478438940684) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 120955675049996) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8855301932278463594524) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 1004423674323501094) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 891820483057057828) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335431) (lf 1157563659344281792) (lf 14764703780) (lf 1335431)) (node (lf 103914386186389) (lf 963877534318641198) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091037) (lf 9298140883638609985564) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 122610043469874) (lf 942187) (lf 942187))) (node (node (lf 13490004101) (lf 3277107) (lf 9002857885863061717048) (lf 13490004101)) (node (lf 319523) (lf 13086916684) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 9150449853951027707962) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 14967079004) (lf 16712081641) (lf 16712081641))) (node (node (lf 79724190736521) (lf 3539297) (lf 990910678565617734) (lf 79724190736521)) (node (lf 1581231) (lf 864770298393133072) (lf 1581231) (lf 1581231)) (node (lf 16107815056) (lf 1080981565829988436) (lf 16107815056) (lf 16107815056)) (node (lf 13724918087124272316500) (lf 882782497342259212) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642887) (lf 1080953530431176720) (lf 14429642887) (lf 14429642887)) (node (lf 1405189058732695606) (lf 9150485864056349065240) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 136354006106264) (lf 1004403881905946644) (lf 136354006106264) (lf 136354006106264)) (node (lf 16846315739) (lf 101165002326036) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 107763280150566) (lf 2483200005)) (node (lf 8117288054694580748428) (lf 963877534855512118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559225) (lf 9298023799943902789678) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 1098983324787834936) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3473729) (lf 9002956965054864048184) (lf 13624270987)) (node (lf 15503646887) (lf 119859854393428) (lf 15503646887) (lf 15503646887)) (node (lf 15638143177) (lf 9150485886046581620800) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 7231790284410349322248) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 3506545) (lf 14497235026) (lf 5570224147)) (node (lf 12550856883) (lf 1080943082922999824) (lf 12550856883) (lf 12550856883)) (node (lf 981902380672499858) (lf 122604673597448) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 6936741460621285212172) (lf 16712130803) (lf 16712130803))) (node (node (lf 119309428007063) (lf 89620398833688) (lf 119309428007063) (lf 119309428007063)) (node (lf 2039993) (lf 9298122867041077215256) (lf 2039993) (lf 2039993)) (node (lf 120410684874907) (lf 1098983322371915796) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 111060607123476) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 6936777505910978658346) (lf 4764917767)) (node (lf 1319055) (lf 981891933633462330) (lf 1319055) (lf 1319055)) (node (lf 46734412161093) (lf 1116988373153251374) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 945864786217418822) (lf 7449927751) (lf 7449927751))) (node (node (lf 702640716170477700) (lf 3293515) (lf 1044953873423073340) (lf 702640716170477700)) (node (lf 58827831894059) (lf 1135043458626453624) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439435) (lf 1135012667535818816) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 101164197019656) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 3375485) (lf 134155183489116) (lf 15944596496403)) (node (lf 103366442500244) (lf 7084333434206809341976) (lf 103366442500244) (lf 103366442500244)) (node (lf 12544308438262509879316) (lf 12818907144) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 972885281047347212) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 837759151358033948) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 9150404801462079504412) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 516132) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093889000144529899582) (lf 134150351650836) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 14496907306) (lf 40133852274697)) (node (lf 270365) (lf 981890282822516800) (lf 270365) (lf 270365)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 118761350226002) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892722831) (lf 3408215) (lf 8560235113882099269700) (lf 13892722831)) (node (lf 164930770993164) (lf 702640712344371216) (lf 164930770993164) (lf 164930770993164)) (node (lf 61028197556295) (lf 8855401035659521736776) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 115457848393736) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 783715955024183312) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957911) (lf 837753098675372056) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 945860934504169484) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 882786895388770324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373275) (lf 1134996726765027356) (lf 14698373275) (lf 14698373275)) (node (lf 4094124061) (lf 900805693018800156) (lf 4094124061) (lf 4094124061)) (node (lf 138553297944732) (lf 860285396771553322) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 1044942872669356068) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155655) (lf 1056889) (lf 990902974870536228) (lf 155655)) (node (lf 51129505521677) (lf 878304193596047406) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 85767544733724) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 990896932791222314) (lf 1827031) (lf 1827031))) (node (node (lf 9740205143287027277830) (lf 3211559) (lf 7748515314347014651954) (lf 9740205143287027277830)) (node (lf 270353) (lf 1135012670153392192) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 1135007169977614390) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044872) (lf 14966997074) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13892968591) (lf 3391835) (lf 14497120324) (lf 13892968591)) (node (lf 11142328850567594852366) (lf 783705505637187600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893197967) (lf 117653516222540) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 120955406614536) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 878304191582781456) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 864774696439644184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 9395757068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 7231871355800711905300) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335443) (lf 3260675) (lf 6789167522324991524902) (lf 1335443)) (node (lf 88521223348365) (lf 1116999921649516590) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 9150404811357684154414) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 882810542673657912) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3506487) (lf 8117450199120411656248) (lf 7379382255801213173892)) (node (lf 1466531) (lf 136352529055820) (lf 1466531) (lf 1466531)) (node (lf 14564270279) (lf 9150485882748046737466) (lf 14564270279) (lf 14564270279)) (node (lf 7449960523) (lf 1099005865245966440) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940489) (lf 3342691) (lf 127556637229126) (lf 9731940489)) (node (lf 1974465) (lf 9150449830861283524624) (lf 1974465) (lf 1974465)) (node (lf 63227757764691) (lf 1135039055815114836) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549875) (lf 1098955282677268492) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301641) (lf 702645107102547992) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 1080947480969445400) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 909832138022010900) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 972885281584218132) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 972892979373686822) (lf 13221568645)) (node (lf 270363) (lf 864793393975787578) (lf 270363) (lf 270363)) (node (lf 9445602264933595545760) (lf 9298059828740921819182) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564517) (lf 1004411581708681284) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3195205) (lf 127555697705016) (lf 1155085)) (node (lf 12416508041) (lf 138551552344148) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 981890277923455040) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 882780298319003656) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3277173) (lf 127557442535506) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 6715317487938654404632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 1004403881100640264) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 7305712370893166362636) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280490633) (lf 981891931351760920) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622809) (lf 9298275989428408090648) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 122607894986788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 115458653700116) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 101166478721066) (lf 13355786375)) (node (lf 1564827) (lf 1135009371618508858) (lf 1564827) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 837769591886659638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1004423676470984774) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3440975) (lf 134153036005436) (lf 1171471)) (node (lf 837765199679471754) (lf 7379382255796850196496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1053962173196812426) (lf 9298239982621621616704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202318730371176) (lf 7305793433487435923464) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 10182728842672787832836) (lf 3539325) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134153036562580) (lf 8855220865286147522584) (lf 134153036562580) (lf 134153036562580)) (node (lf 1540295949585891350) (lf 122604942032908) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 136905775325369) (lf 111060070252556) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 89620667269148) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109979) (lf 9150422815860589019164) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 1004400584578973734) (lf 6241820701) (lf 6241820701)) (node (lf 2105535) (lf 891813885987192868) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1106053) (lf 1056833) (lf 990907372917112868) (lf 1106053)) (node (lf 85835946946058649289785356) (lf 95668450983982) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472891) (lf 1134992876326453276) (lf 139101174472891) (lf 139101174472891)) (node (lf 193522637176864) (lf 1098983323848310826) (lf 193522637176864) (lf 193522637176864))) (node (node (lf 10268778631) (lf 3326251) (lf 115460666966066) (lf 10268778631)) (node (lf 12953329821) (lf 963880284506996808) (lf 12953329821) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 1135007169977679926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 127557845901416) (lf 16712016103) (lf 16712016103))) (node (node (lf 18143082815497) (lf 3318163) (lf 9003002007648207601732) (lf 18143082815497)) (node (lf 16040452267) (lf 819734302656217104) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 138546787287116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 666609713080860684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 89619861962768) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 8855301930079440338968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043033) (lf 105013292859412) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255266907) (lf 9002758786880050085908) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 872488965) (lf 3326211) (lf 93469628776486) (lf 872488965)) (node (lf 121506840682637) (lf 878304194132918326) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 9150422825756193669166) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 945860937456959544) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3359035) (lf 972886383511781432) (lf 5033287691)) (node (lf 10846928735012479320070) (lf 963883583041880142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 1080966172667183162) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 6124949611188743929864) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187981) (lf 3309929) (lf 14497169482) (lf 1187981)) (node (lf 1466419) (lf 9150485859658302554128) (lf 1466419) (lf 1466419)) (node (lf 63227623530515) (lf 14965792804) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980549861) (lf 7305658327697637818380) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345598996) (lf 783709902542848024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639129) (lf 9150512885654113337368) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388745191309338) (lf 118760074805268) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227619420) (lf 9002893894868871446548) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 882786900221427845) (lf 3522833) (lf 1044953871946678310) (lf 882786900221427845)) (node (lf 221199) (lf 102265520750650) (lf 221199) (lf 221199)) (node (lf 614467) (lf 1135002771931103278) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 122610043617348) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3162439) (lf 972885284268572732) (lf 42333143965709)) (node (lf 1908921) (lf 1080983770423492698) (lf 1908921) (lf 1908921)) (node (lf 58829979639883) (lf 927847081992372288) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 7231871349203642138632) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 3375481) (lf 14765719644) (lf 12013723795)) (node (lf 12685041813) (lf 702645110390882328) (lf 12685041813) (lf 12685041813)) (node (lf 64327135158293) (lf 1004413776705437704) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 7231952416195958210572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119309428007049) (lf 1116999920173121560) (lf 119309428007049) (lf 119309428007049)) (node (lf 94902964506261946789871642) (lf 7600842270470639566876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241869909) (lf 122608834625572) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606779068) (lf 14496727060) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 8117450191423830261802) (lf 13355901063)) (node (lf 1826967) (lf 105564055633984) (lf 1826967) (lf 1826967)) (node (lf 109964384813188) (lf 864791189650931766) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781959) (lf 1099000917913403462) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3162451) (lf 108864805060676) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 9150269686876188377104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 1080973869248512072) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974505) (lf 107761266884616) (lf 1974505) (lf 1974505))) (node (node (lf 10182981046451145187332) (lf 3473791) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 31339772698647) (lf 819738700165857304) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 860288693293219852) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238713) (lf 1044953870201847820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 107212853379100) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 7600923335263932383260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 1004413778718703654) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056383) (lf 891816085010481188) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597573) (lf 17249018097) (lf 127557845188644) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 95668451049518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 1116978477548601372) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 1004411580500721714) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3506479) (lf 134152364916786) (lf 9731907717)) (node (lf 864779649611399312) (lf 1117002671837872200) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1646665) (lf 864793388137316410) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 134154915668084) (lf 16712016101) (lf 16712016101))) (node (node (lf 1224996691971784716) (lf 3473761) (lf 972892981521170502) (lf 1224996691971784716)) (node (lf 131403384971431) (lf 7379535378184181071888) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174882961) (lf 1135039055815114828) (lf 16174882961) (lf 16174882961)) (node (lf 112434676557187077582389332) (lf 8117234002149041668108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 963877532305375248) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 900803493995544600) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006220952) (lf 860285395295158292) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599019) (lf 7231952420594004721684) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 121508719730837) (lf 107214598144054) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 864786791604420654) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 990896933730746424) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3375425) (lf 8117513249515194957880) (lf 11476770955)) (node (lf 12282355879) (lf 1135020368882270286) (lf 12282355879) (lf 12282355879)) (node (lf 128107668906181) (lf 900825484228100160) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498567338) (lf 76974940848136) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812111379) (lf 3408241) (lf 127556905664586) (lf 1812111379)) (node (lf 11289920815357227327522) (lf 1116971880478769168) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020455122562727954) (lf 860264503768612872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 91268860657676) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280507029) (lf 864780748853870616) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526425) (lf 8043744270026546003992) (lf 12953526425) (lf 12953526425)) (node (lf 138003542139083) (lf 1044940126843371540) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020088513050675216444) (lf 108861583835156) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 127554489745446) (lf 4764803079)) (node (lf 10551816850932691550222) (lf 107214866645050) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663171) (lf 963865983540953134) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1098986074036666436) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720907) (lf 3342663) (lf 108864268189756) (lf 86321394720907)) (node (lf 1400875) (lf 1117024662070427760) (lf 1400875) (lf 1400875)) (node (lf 99740291233316286277107722) (lf 981890277923520576) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 93467615510536) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 3539321) (lf 16376332404) (lf 14161436819)) (node (lf 16443220153) (lf 9297861658262689251352) (lf 16443220153) (lf 16443220153)) (node (lf 64327135043605) (lf 122610043125768) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 101164465455116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969822186296669536392) (lf 878297595318222876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399648939) (lf 7379517370382741323804) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294605) (lf 14497079332) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 9003001981259928535060) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 8117513241818613563434) (lf 13745036271623)) (node (lf 2214830105) (lf 105564055699520) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 900819986133090358) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 14966931530) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3342675) (lf 111063828348996) (lf 9731956875)) (node (lf 4093943821) (lf 7379400270195359711248) (lf 4093943821) (lf 4093943821)) (node (lf 1495245658989871116) (lf 981894675970031688) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7852679219) (lf 111059801817096) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 878285499884830736) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 9297978751853001097240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 891817738975625228) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 9003001976861882023948) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 14698111123) (lf 14698111123)) (node (lf 4362575931) (lf 9150449837458353291292) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766813) (lf 12819152934) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 945863679390810148) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1098999263142838308) (lf 1597575)) (node (lf 121506572230805) (lf 981891932828155950) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898730652) (lf 9150666010240467468316) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 990896933328093234) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268844169) (lf 3309875) (lf 7305793459875714990136) (lf 10268844169)) (node (lf 352291) (lf 117660831105100) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 9298023806540972556346) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 1098999268176199772) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956877) (lf 3162467) (lf 1044953874094161990) (lf 9731956877)) (node (lf 1433745) (lf 7600923328666862616592) (lf 1433745) (lf 1433745)) (node (lf 131955221397648) (lf 1080983764853276756) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724936101522781798484) (lf 891789696731217932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429905047) (lf 1080971122617221136) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058262908952) (lf 9298059816646293913624) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 9002839851673342902292) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 8117414157133615939732) (lf 981891933365026870) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197728441) (lf 900815588086579246) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 1099000916973879352) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3506497) (lf 1044953873154637880) (lf 11476885643)) (node (lf 8486322024707295297670) (lf 131952334995540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 9298059838636526469184) (lf 14564270217) (lf 14564270217)) (node (lf 7584211023) (lf 7748299118475156291592) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 3539313) (lf 1098997070428012626) (lf 3422773267)) (node (lf 12282388627) (lf 1116971880478834704) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771729391762) (lf 1004393985495842824) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 7231889365801174908940) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 107212584878104) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 8855419023669752184856) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 1099000914557960212) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067049149) (lf 9002920916466635718676) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 7231925411090868355114) (lf 4765048839)) (node (lf 1564833) (lf 1080966176089964602) (lf 1564833) (lf 1564833)) (node (lf 55531042086981) (lf 1135002771931168814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1004418178912763974) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174300680324) (lf 3342667) (lf 14497054780) (lf 79174300680324)) (node (lf 90068884532267569981440010) (lf 5756068777307456864272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461643) (lf 9298122889031309770816) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723048) (lf 9002839845076273135624) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 46730922074131) (lf 3391869) (lf 134155988795496) (lf 46730922074131)) (node (lf 134153036562610) (lf 7379481339386699038744) (lf 134153036562610) (lf 134153036562610)) (node (lf 12544308438262509764628) (lf 14966390792) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259417144) (lf 8117450174931155845132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378251) (lf 878304192388087836) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393259) (lf 7084387479601361141788) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 1564708) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 11140382756) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9739988966106397196292) (lf 3260709) (lf 120957688315946) (lf 9739988966106397196292)) (node (lf 2214797329) (lf 981891934036115520) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 9298059833138968330294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 122610043732050) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3424599) (lf 115461874925636) (lf 11745222795)) (node (lf 1433647) (lf 9150287701274697891856) (lf 1433647) (lf 1433647)) (node (lf 1504262753983479822) (lf 9150666034429723279432) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846332147) (lf 9002956938666584981512) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 878297594512916496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 100617327796375) (lf 837753099212242968) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 118760074739724) (lf 135804116066455) (lf 135804116066455)) (node (lf 9187586568371679461560) (lf 945837291111481364) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 8043681221830785957916) (lf 8389107771) (lf 8389107771)) (node (lf 138553297944732) (lf 860288695306485802) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 13153894436) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155659) (lf 8658034753) (lf 13556596772) (lf 155659)) (node (lf 33537050976269) (lf 864786796906020910) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 981870486714155036) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 1044940128319766570) (lf 1827023) (lf 1827023))) (node (node (lf 9740205143287027277828) (lf 3260711) (lf 107764085456946) (lf 9740205143287027277828)) (node (lf 532513) (lf 1135014321366990912) (lf 532513) (lf 532513)) (node (lf 127008023109831) (lf 9150512902146787754038) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 1098993770618060882) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7600842263877932630150) (lf 3473755) (lf 1098997069488488516) (lf 7600842263877932630150)) (node (lf 11142328850567594819598) (lf 9297942718657935556624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714439) (lf 119852807913548) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 864780748316999696) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 7600923333064909127704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 12818939916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 7748380189865518874644) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597587) (lf 3285391) (lf 6936741474914936373286) (lf 1597587)) (node (lf 103914654638229) (lf 1135002774548742190) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 9297978763947629002798) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1004410481391730744) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3522871) (lf 107764488110136) (lf 2885787659)) (node (lf 1315106069256880132) (lf 138549404860492) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638012103) (lf 9298059835337991585850) (lf 15638012103) (lf 15638012103)) (node (lf 8255266891) (lf 16376127604) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731940489) (lf 3178857) (lf 134153707094086) (lf 9731940489)) (node (lf 1974417) (lf 9298023783451228373008) (lf 1974417) (lf 1974417)) (node (lf 47834460741651) (lf 1135043453861691476) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028069) (lf 6272640659568023879692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 878287699444989976) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622839) (lf 1116976278525280280) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 1004413777510744084) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 8117450179329202356244) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 115459861659686) (lf 10000375941)) (node (lf 270359) (lf 878307492936286266) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 927837185985052718) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957195) (lf 3260741) (lf 9003056044246666379320) (lf 1140957195)) (node (lf 15637880999) (lf 981902379597906006) (lf 15637880999) (lf 15637880999)) (node (lf 50033081294923) (lf 1080969471202000960) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 118756382900232) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 3309941) (lf 9003056058540317540434) (lf 10403094675)) (node (lf 12685090995) (lf 7084252369413516525592) (lf 12685090995) (lf 12685090995)) (node (lf 51132995624981) (lf 882810539452432392) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 7748434228663000907788) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007061) (lf 1080947480969109528) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 7084333436405832597532) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 107764957872164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 9002956945263654748180) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 7748479281151949111338) (lf 11208351879)) (node (lf 1826971) (lf 1135014320964337722) (lf 1826971) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 13289119814) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973579) (lf 3457359) (lf 7748524331441874059332) (lf 1140973579)) (node (lf 1053944579064422562) (lf 684626313297985552) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478159274122) (lf 9298276011418640646208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 7748515291257270468616) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981046451145187346) (lf 3359103) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499191) (lf 9150368770466037219352) (lf 1499191) (lf 1499191)) (node (lf 1540295949585793046) (lf 1004393985764278284) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141303956283625) (lf 8117513225325939146764) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 107212853313564) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 9297996768450533867548) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369933) (lf 1004403883113906214) (lf 8389369933) (lf 8389369933)) (node (lf 2056439) (lf 118759604289572) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 14093533220) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 107214061273134) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 7896134290838605381660) (lf 12685107357) (lf 12685107357)) (node (lf 193522637176864) (lf 860288695843356722) (lf 193522637176864) (lf 193522637176864))) (node (node (lf 110511187370119) (lf 3391789) (lf 14496972850) (lf 110511187370119)) (node (lf 10805780625) (lf 981894683016511560) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 9150666024534118629430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1769535) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 127556503011396) (lf 10035172900632860393480)) (node (lf 11745419407) (lf 9150404794865009737744) (lf 11745419407) (lf 11745419407)) (node (lf 16174932169) (lf 981902372551442508) (lf 16174932169) (lf 16174932169)) (node (lf 2007157) (lf 6789068428839538032652) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 107212048007184) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 9150449835259330035736) (lf 1515577) (lf 1515577)) (node (lf 136903761928345) (lf 122605478903828) (lf 136903761928345) (lf 136903761928345)) (node (lf 8255266875) (lf 93468420816916) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 97867675353126) (lf 1409359877)) (node (lf 121508719763613) (lf 864791194952532022) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 7379562416274619760686) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1004418177973239864) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3391803) (lf 8560181064089500958776) (lf 5033517067)) (node (lf 10847144912193109418018) (lf 981897981551394894) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14564270277) (lf 9150666026733141884986) (lf 14564270277) (lf 14564270277)) (node (lf 16846250187) (lf 6567671468958578475016) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187977) (lf 3342697) (lf 1098997069891141706) (lf 1187977)) (node (lf 32439284424723) (lf 9298059812248247402512) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026183699) (lf 122608700391487) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863588) (lf 7748380185467472363532) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428900450345598984) (lf 878297595049787416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622839) (lf 1080947480969510936) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 122610043224084) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619388) (lf 7748524305053594992660) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1105927) (lf 3522835) (lf 14496874534) (lf 1105927)) (node (lf 188431) (lf 107214866579514) (lf 188431) (lf 188431)) (node (lf 680003) (lf 927837186387722286) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 1044942878508122180) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 5167521805) (lf 3211591) (lf 8117450201319434911804) (lf 5167521805)) (node (lf 1908873) (lf 1117012567442522202) (lf 1908873) (lf 1908873)) (node (lf 58829174300683) (lf 8855365002464456196160) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943823) (lf 91268592222216) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 3424633) (lf 1098999269853921372) (lf 14161207443)) (node (lf 16443220147) (lf 7895909108658213191704) (lf 16443220147) (lf 16443220147)) (node (lf 64327672045637) (lf 945860934235734024) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 7305739392490930634764) (lf 2039929) (lf 2039929))) (node (node (lf 6789122479188201341064) (lf 1134996726496591896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665770) (lf 783712102706954268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869901) (lf 122609103093796) (lf 6241869901) (lf 6241869901)) (node (lf 1139548161054572732) (lf 1098997066267262996) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 107763548586026) (lf 13356032135)) (node (lf 1826959) (lf 105558217089088) (lf 1826959) (lf 1826959)) (node (lf 1026930679425286276) (lf 7896071254737473241142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 1004418179181199434) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 3195219) (lf 7748542345840383574084) (lf 3154239499)) (node (lf 4093992997) (lf 9297843639466133225488) (lf 4093992997) (lf 4093992997)) (node (lf 51132458639373) (lf 1117002666804346952) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105585) (lf 9002893888271801679880) (lf 2105585) (lf 2105585))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 7600878297068635340824) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1004403881369075724) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 14496661516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 864776895999770652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 1004418176765280294) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 118759872757796) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 17249018049) (lf 1769508) (lf 1138823)) (node (lf 85837127663781805736230924) (lf 95663149309998) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980123837) (lf 1134992876326518812) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 945860937054306354) (lf 876647) (lf 876647))) (node (node (lf 10268778629) (lf 3162419) (lf 7231970454783723536440) (lf 10268778629)) (node (lf 1335331) (lf 1135017070347386952) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 7600923351756606799930) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 134155385634932) (lf 15638241481) (lf 15638241481))) (node (node (lf 1224996691971784712) (lf 3490145) (lf 8117513257211776352326) (lf 1224996691971784712)) (node (lf 131403384971407) (lf 9297996761853464100880) (lf 131403384971407) (lf 131403384971407)) (node (lf 16107815112) (lf 1080977167783460942) (lf 16107815112) (lf 16107815112)) (node (lf 13724936103172250681444) (lf 81373255860236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642899) (lf 981874338628845584) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 7896107267041817853976) (lf 66524816023577) (lf 66524816023577)) (node (lf 1117012018962432152) (lf 1004400583371014164) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980599003) (lf 7748461254658811691028) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 7748515307749944885286) (lf 2483134469)) (node (lf 121508719730829) (lf 927848737836482614) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601568) (lf 8855301942174068244526) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990819) (lf 1044940129259290680) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3408193) (lf 8560235107285029503032) (lf 13624254603)) (node (lf 15503581351) (lf 117660831105108) (lf 15503581351) (lf 15503581351)) (node (lf 119310502109321) (lf 8043681241621995257920) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 9002641686692668473352) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3457393) (lf 134153975529546) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 1134986279256686608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410953375891) (lf 860268901815189512) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798679) (lf 9002758782482003574796) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462601) (lf 878307490654584856) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 8855401009271242670104) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 12819005460) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824769596) (lf 972888580119150612) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 134151559610406) (lf 2617368583)) (node (lf 1319067) (lf 963872585778118714) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 981880382318870574) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 3162443) (lf 8117477222917199183932) (lf 86321394720901)) (node (lf 3959808043) (lf 1135039060579942512) (lf 3959808043) (lf 3959808043)) (node (lf 99740291233317385788735498) (lf 1080969471202066496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 7231925392399170682888) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 127558113624156) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 6715398552731947221016) (lf 16443187349) (lf 16443187349)) (node (lf 12544308438262509879364) (lf 990896930509520904) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926621024313) (lf 9002839847275296391180) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7969822190145161576584) (lf 819744752848519196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916399648923) (lf 819740899189112860) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605909) (lf 14967046180) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 127553281785876) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 115460130095146) (lf 13745036271621)) (node (lf 2214830097) (lf 107215269298240) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 900819986669961270) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 1098989372571549770) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956871) (lf 3424597) (lf 972892981386952772) (lf 9731956871)) (node (lf 164929563033612) (lf 702640711807500304) (lf 164929563033612) (lf 164929563033612)) (node (lf 1495245658989821964) (lf 1117002666804412488) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 7718199347) (lf 972892977360420872) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537345173) (lf 734172510832263184) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730988573316399126) (lf 7084387477402337886232) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1004411577950584844) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 127552744914956) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627467) (lf 1116982328255512604) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 9298023790048298139676) (lf 35738222026781) (lf 35738222026781)) (node (lf 16913244378) (lf 14966636582) (lf 16913244378) (lf 16913244378)) (node (lf 1958079) (lf 118760409694244) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 15570108452) (lf 1204363)) (node (lf 103914386186381) (lf 1080959579020197934) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 9298239962830412316700) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1044940128856637490) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3326259) (lf 7453367412465659838520) (lf 110511187435657)) (node (lf 417827) (lf 119859854393420) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 900822185156345914) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 1099000919389798492) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 3195235) (lf 14497136710) (lf 9731956877)) (node (lf 1974447) (lf 864770298930003984) (lf 1974447) (lf 1974447)) (node (lf 16107765904) (lf 1117012562409111636) (lf 16107765904) (lf 16107765904)) (node (lf 13724936103172250566740) (lf 118756651335692) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7896026202252887867526) (lf 1116999919636250640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405189058732695576) (lf 927825091357147160) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 103364025614356) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 972886382303821862) (lf 4630814725)) (node (lf 8117414157133615939724) (lf 1080971125167358006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559201) (lf 900815588623450158) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 882810542942093372) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624369291) (lf 3522881) (lf 14497022008) (lf 13624369291)) (node (lf 1515687) (lf 131954482479188) (lf 1515687) (lf 1515687)) (node (lf 15638012041) (lf 927847081589702720) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 8117233999950018412552) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 3424627) (lf 8560280157574954451026) (lf 5570256915)) (node (lf 16308953267) (lf 9298140877041540218896) (lf 16308953267) (lf 16308953267)) (node (lf 1089990970752647314) (lf 860280996443275272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 93467883945996) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 927848735823216664) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 9298140881439586730008) (lf 12953526425) (lf 12953526425)) (node (lf 138003407790235) (lf 122606686879780) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 972892978165727252) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 7305712387385840779306) (lf 9597689991)) (node (lf 1826977) (lf 1080971125435793466) (lf 1826977) (lf 1826977)) (node (lf 46734412128261) (lf 9150666020136072118318) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 118760544919622) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771571798154) (lf 3391821) (lf 8560280145480326545468) (lf 85771571798154)) (node (lf 102816082649227) (lf 6420151563962208682000) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053962173398212802) (lf 8855419045659984740416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 202317723713640) (lf 972880882732335112) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098981675520901268) (lf 783709903146827800) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1761367) (lf 1098983321566609416) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 107761535320076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 864780749122306076) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393243) (lf 7379535384781250838556) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 1826852) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 846770192460890148) (lf 2105591) (lf 2105591)))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 9003001993354556440618) (lf 79791760533807327459983364)) (node (lf 4362346521) (lf 1080971125838446656) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 100061195894838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 1004423677276291154) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892706443) (lf 3490135) (lf 9002956971651933814852) (lf 13892706443)) (node (lf 25841409253391) (lf 9297861653864642740240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262753983447054) (lf 9298239987019668127816) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16443662547) (lf 1044953869933412360) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 819744752043212816) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 8855274908481676066840) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 122610043158540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 118757188206612) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 819750800632234030) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 8855337961075482624028) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 882810541734133802) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 1098986069003108388) (lf 1056893) (lf 1056893)))))))
set_option maxRecDepth 524288 in
private def p35624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4142959c5e325094ac601e8464a55f229447fc91911fd228e4a888a2a55b019c13852ab83de08e2954c71b254f119446489469f1b04dc81e4f859f0a3e32952c30b01720ba2951c6eb128d4a8633786670ef14a7e031806f09854a76037867109254a6e15287990f260d12080c10101fa00a2232c44908c94a66216874103220e2294bc80d0c194a4e40685e502c249cc9069290a0730fdc9495037a06e15342a48fa4a06f3efc2aa90f69f131e5c2fa87ca8a7b115c29e4f87a07215547c44f859f0a3e1c2aa90369f0b15342a48f84a52b1004949c5e525094a4613c83f7251f077c108528d8a9a43e2945c5550a9a43ea944c1f901ea09c247dc8052506148c481890512d2257c48788fb0c1a091e1238564a50f20142f2927304f6246c108886d918221b2942c28724dd4a0e0f387910a4616aa940c09f24ff0a3c0e7527d8f320faa902c0cb240a083a7becf7d1fea3dec2a38ff888e30114238527b8c0a164293cc6c90d8e18e293bc42d03220e1293ac913129f25444a7527384f6179430652599faa44342a59142a0931f7c3f387c6a07b112401e8169245e119229ec70b0a792f9692c8bf507ea2f927c6cf8d2092152c81e52719b7a3a242a58e568a7b055429e526f901a18348fe917c95072a0c1fb8a62a4db11543598638a36f011c8db43ed88560fb2935c25704c2073a446c8b3111949a612f826d039d499e92d828904c208f2932c14b0a7d498e3028594a4c30d1401482df03ee0fba92fc6030c0a14e292ec66f0cd61fe219bc29f066d496e14481cea4b30fec2008c9aa4af115c0a5853ca4ab1e641f64f7da4aa3df42a18f80a4ab15442a5900ca3e720448f9525390261112928c4570a79493e32b80550d06020c926c92d1077243441d524b851e075a8d2c4290522105c2224891a34a2242924c0eb060d0fbe21583eea48f10ac3cc83eea48b07bc11f52438d66030417552418c7e1a0a91fc6d50da218e2230c44908c12ca659480cb17f148f691e9103093643a291ec49d0932447291dcf731eca13a47af5239893a18fc23252378fce1f743bf523589da13ac885523384ae09840e848c9921a232242bc25704c2075a375c90d10ad1b9e37586e70ff148c622484ef041247348f8922f9196216645988589e0f3be478385491dd548b62778eb4a45748ac2a985471df948ae77c854d1e0d48a640987cc926b1afc21380eb0609176e3fe87870bb61ecc370895d12be24d221bc7ff08420a1c2018436a44f1afc3705225900210d2307c8090c1d488e071880f0ff1488622986070c0a124a44bc957112d07667fe8645222507560ea825903b1487e0aa854086e710941b9521d8066118c03f921b906a23128fdc42123f548660198462a42f02dc270521583e207b427052138c0a462401481eb04e148464b48890a41f183c107920d922221964af8864a4170a44904c19303ad038e3ca87930c71037e06f800f01c5481e05b84e2a40b093408a52038f2e17d43e6520183c216b28ffc0b709c947f645e89179232245a8fdc287087147e602391ab005147de3c881e707a147d621587a123e71b1c3fc446f8c0610ac3d187f88487012c23742418482095c12151f18aaa04dc0b542a78c820a9a8f7c65f00ba11f28f6c08112b321ec41ac959106947ae02a81a1010547a609680dca3cf0a6443c82a68f031e643fc477d8f021f7c3be51e590221f1a8f1c299054d4786312861f0952123a8efc04123ad477606c8219044a09c28edc3db04e14766115812301b1475e09280dca3ab1d2c0ce838891af235c4ab88c2a3a7235c4ab8878a3a3008c0078470a39f06f40d88270a39b190c01e855508cd11ce31a862308e5472e2a6813902d547263a5819d0b05471e13d82550c1a21bc4b4890ea38b113c37981390a69470e43e8855926221528e0c75f0ece1fe28dfc04908dd46f60c38733035e1d748ddc85d1232254a8dcc7970b8946de05a80d8a36b1d8c3b887f8a367115435980c109c546c622884af08dd46be22884b508e146b605a830905d146ae0a3814504e146a68d48031005611b480b51a9806600c47fe51a18afa1d32441d1a111051f4630386d70a191f3e3e787dd0fa1222e0c883a5039d20be417888aa34f2224469c90d11a511b6228846ca34b25a449948cd92ae235a40fc81f1199468e46691a192ae249a236c4af08d923c60c98270904f209c478519f8cae11ea494c6831047208c494489b904e226a467c823119d4676228846ca33711442384885910a256444c519588a211ca8c8c033006200b401591911e364654790519992b222128cbc64b232b1144258846e91b711443268472905720ac46d519390061d6a8c8cf1b0c963c828c7c9571105463608c918b922a212649c8848a313065c0cd8028a30f06640ca8028a30b063c0c68028a3071e5c0f885c4a30303ac08b425384a609343c483d30f6645fe456896912b545f62108436a2f71afc8bcc809050a45de3078831922a20c449b86e0821f032c087517585420c4c172517384b2098411f5171851206440eb516fa16613ac853516d8a9e150c85d4ef1892e1274778516b8a462a728b4c7e50fba07bc1f6516780ce01ac1385165875a06440ea5163809211ca754d1631d5200b40188f0c9d53458c75c80371d51458e017803500763aaa8b0cf6f09de45328afc2870869) (ReplayFast.packedGroup 6 0x4d6635f8830a6af1f7c3f387cca6ab238427e47438e861fe29a9c4c726a31b1427e47058e0a1fe29a7c6c506094d361469244a6971a0c9a4c82310f54d1e07586bf10994bbe20292eea68b03ac08a53438ffe18329a0c40526194cfe16a8934a67b077c99dc78907a523c630288f0a67320048be87b3124a22da99bc283019e4bfa99ac17502de00a2999c2d707a5247e48f933191fa159a997c07b022d49be14383f324dd4b1e96386e0a65b0a1403d932b8c224ad40d752fd8d7e4bf298ec0cb26394ca6024919ca5fb202c97e532784c646e2992d1e326472204465532180f6046498fd18b0c214c7607582d7022a24d498dd21110854c6613481cea62f1e4426385aca62b461c1c5531381e613fa988c277019603ac35f87fd10994c3e2f592d4a61b09e42f5926ea6171e8c2e452d584f6032c95e92d5122a09344248114a61311dc983c7390316159a982c19107114b4635e92d0a60703ac97f5301808e036a97fd17d25c2045297ed2e7127a1b8297dc1fb0b8d2596432887090db1ecc4368964a5f3079c3c883d290d3084c4348114a5ef096c13481d0a5eb06441c552f385d20fc2978d2e122f94bbe400917ca5db07c42e352eb8ce2124296ac27b25a94b8e3fe92e325794b163c489670d7e0b5c4999211115a4b1418252e9a4220c12485c1fb0f46171a372c85f12151b7e37287d50dbd4b9e13c92e4a5c7244448a892512624b8a972c80b22f94b8e3d987d70dc14b8642588bca5bf0a1c96ec80d22fa4b6e45e92d9922e184296bc80d22f94b5695e920d04254b4e48b8894a5a303b427e52cf83be084a966c2132597483430652c98f2e171a49ec8bf12790bee06882faa58f4b0c30852c5849a0f4a961c91712750c1e362830690d3212443452c18f0e16aa954c26903ad4a2630692618f66493e4928910a493462c08b5239923a243a918c82d121d463614280cf231a1832913c05f00c209c2912c82910dd48768c692bca4330954490484d822a1b84426893ca41f190c9545205890216128f9c0ed022d47c63ff85eb0c19477648b860ca3b30a9493051ad84ee48128cfc04723b9457e2e7917a91f71ccc47d496f8936493a4b6c27b241d25ae224921c92d3201430649678ffa489a087c277021d257e301928892bb00cc91c49578f2a47ca4a8c4272491252e2109224928b112490c493f807a48c249cc44b233d0a9e14c82a6926f01048ec4919807a47c2486c2a323590cce14f83328873108421c4305884e0c1216ec29d05b9135e22684d692130a0c8c0447d889611f21bac42506e90ace14d82b2855f0a6c15742b185360ac2156c29b05590c1e21383068603109c18044d3889a134a1bbc42506ed0f3e21183ce8607109c1814339853e0ce219ac29f06692306210915e886b108421a4433884210ca231c44908c5119e22484668a67113c299447b889611ea23fc44b08fd14c62278530909f230442741439182050a45fc8c1117d229e46088a690bf230442f484d9182213212ac91904a921ae48c886a91d3246447448b392322422425c9191095217648c885c801722cc005488191662202420c8b3108120f6459883c913f22cc44f4829921a20a2479c90d11e524c649c893691cf24e447346f992a21be247bc95111ed23f64a888fc924b257c4ae490592be241246fc95f11bd22be4af88ae911f257c447491d92d22472416c9691059240e4b4890291f325a447c48e192d22382456c969115922864b488a083d324c40f4492392622512454c931115120fe4a5883e90eb255c43a481d92ae2072476c95711d91f6e4b687da924325bc3ed491f92d61f6a48ec9670fb51be649f86f88c3b248430e4877923e187243ac91d0c3921ce492861c90df248c30e425590ea0952430c87304a9213e43b8254905b21bc12a41e990c207a20a1c84f0285002e416800a905320a40054825904a002a410c8210015207640e800aa57f012c8ca43cd88460f321e8c42307a10f4e21183d289a3113426844d5889a135229ac44f0a694a9615192a4a52f0a1c94b527d885649f2238c45108e146e630191b8a4a710a4929516388a2458a936c2a324d949562159254a4cb115c93251a5876a469295ec2850c1d47ee40691faa42b115490a521788aa485a90fc70b243d47fe22a91fea39b11248e651e180ca47828fbc42323ed481e22a9206a3df112c8f74473809211ca121c451048546fe22891bea35f192c8d751838bea460a95dc04b08d90c6621783188a1b181c28642e585460b92174c2a305d10b9e15182e68b83180c2e0446b88a211aa273c45509cd138622a84e089bf115426f4387885a0e1a1c5c42d07150e36216838c8a73115c29c43f188560fc21f5c42b07d50fa621583e8857b0a8415e42eb85460baa8bac0b922e9150622b85408a77115c29d449188a612422c3c6050b0d161630285848b0718142c14385885a0e121c4c42d07110d16152834485db0a8c176449388a6124a247c453091d122e229848a891b114c24644e388aa138a272c45509c914fe22b853e8aff18142bf45818c0a1602222c4290889172630185c88b8b180c2e245c38c06170a2e3c6030b8d4a76229929ca5330ec494c525f88ae497a921c2a32485472630291c8a3ab10b48ea51978092465a95cc04b11b54ade0d692b59226216e4a8885a90e321c412a4f879f0e)) (q (ReplayFast.packedGroup 6 0x52c601988cb118a20f44118083072a4902a57cea70a9e3a62a48c42b085a10bca38c2e728e20b926ecc83b2935354e6a994911b8f3764320863f1b8d376672786471bb15246a488df4a95b0bbc70354ab86ba08d40be54a986ca529c1ae4dff85de37faa53c42b085a52960a48344a947049ca50c043038a12f405251bba37606b2a4fc6db0d0152762d785389f1b15547c65497807e525c8f1549b80aa020a6a1cd5f0eaa350aa4cc03b034e50129a4d3490cfd525e43d882328454dbe9b791e2a92b1c047535491a9223a82a49c0b505d95246a4882c11ab55246a3d8e671bba00c432b849b00aa524440f847d0abe0a9c43f887b1076208c041868303421d3c2ca8e90a92300c443c82a6a91b10ac217948b8d6603041764e8d9196397e44082a69bab23fc4904d539bea51ec216842f1aa6187c31d86210c46192c32682bd009e005c00c80631ab65234753842b085a0d147108e5f1baa12bc7464dd58dea0a7c24a842b085e0bb46ea948b1c11375643c8dd5291f00c4153548b8cae112ca45548d9bea354c217842d0c3e0af4006919ca917207c43a89390d5213e42718e72a9034d243404e03801a466a6a9ce031bea517c1608d529c07380c6fa87e5085a1fcc214807328be11ac2589481257e36b415f877f1c62069c5c28b6d07262e9aa44cba72907520c641548780224652a42d2d91149520e1c8839519915206135825d257e0742701ce031be94d2e320934b054d50be4ac8082919f233c4104ae195c20e4c5714e5f895e397a70bc137285d380ea3d842b085a10bc8ca846b001a003c008802b0096011402482bd0c5218ac32882ed095e35f472f8e031b1a0bc46c94e039c06112c0538d53092a385c6eac4af1ba9385e02a842b085a0d1414c947f103e207423e8139026e157c9288e16a8ff20cc0678080a8fb20a443f547b885a10bca3cc67100de0af2a3bce311d2a1d5474654758076069ca1754738d321ddaa38c629002e0af2a37c0a528db005c06d546b825a0caa992c03f0c8e4c9423354699102478aa33c74f0b3551963768516a8c7192c95f54618b5e47faa2fc4af08d551762b5945b80ca1242a2cc0af0d521352a2bc56b0b2551562598470a8a708dc215842928a31f1420e544f8b5e17daa1ec1ff287951363269162984330841ca8b5aa89712c423554498b5e17e2a23c6ff0e5d511625a94438c9611aaa20c42b085a50fe0aa870b068950f63d3841ca35f012c8d7543b99c60e546385439885e10a4a1bc6ed065550d6215842f286150ce0b492a30e355056a0a91e2a86302d4172542f82d2470c153542d8936195c02a847ca857193423854298076509e0b49425a386478aa11c4970cae4902a10c42f08520caaa0fc56b095650763328490a837193425b8470a83304bc05254158e36248c43e44b989725052a0bc6f50e3550563258470a8271bfc9325411a3164d72a07c4230f12247297fc28325fd5036143828516391c163848704a8171e243d95409819a09dc109535181e64d42a03c0310c8a5016041940392b2478a230c0530066020c90d8460a8030a049ffc1ad10b6244c308539b83f61e8c2e252e18ffe4e6a07ac0f501ee00a2049c1ed03d6024c044802883bb4b8421c40c98192077410943d183be1e241e853fd901a4d729b8c28526e14fee39c818b06e94cf620382d726794fe62f58212a7ef061c3998564a7eb0cb4387836290db0ffc43653f3a30e00a419e8388a3f302d415191f8a7e309ec0f085d325994f6e1ca93daa7df0e540c2873506e9091e39993e512a6245c47f82470c214fb692182a30b9202f40fa82eb0c6600a29f5c19d0b0d4fa63c39288a7cf0a040d753e58e661d6a9edc18527b544c60f5823882a748ec91a9130829f054c0a78270a7c744b47b784eb22094f862868516a2c3458488053df89664e1a9eec5e70bd2178460b4c81830a061c64053db900a4cae140932aa7b30ed40e753d783de103c11c53d5885607bc13853d383de0fba9e8c8090f0e17443d953cf851a4f361d99252a7970ad418c539583164e5297cc3f505ae4be29e4c6a105a54f1e1e993c122f94f1614392d785ae0fd43c881e725ae4f0e1e993c1915e22da9dfd38b08c54d7e209935ea77b0a1c96b53bb83de49529dcc263254a0fba9dbc2770ffa03349a351f1a3e24ed68c58114a6db2024142936c90c3218408a53b3850a4c7c08b53b180820362918c187246218429d7c05305654eb603d81aea7571ac417553a984f647c29d3c7870f654e9602180a4832b06541c253a391ce24529d0c5e305024e6a9cfc19d0b094e762f192e2a737183492787b098a303b40758c50a5131ffc944539988ae11542e15397849e045a9cac73906e54e4e0fc85c6a6631ff413b80cb1099239699888e491d7213c475539183ea09c2436c1df0f1221b4109538f83c60f429c6c84111954e2e3419389904623129c3c04523394e1642d88b908714e0e3368490a70307c4138537f83f60fb297dc2e905ca1acc97d537d91fa244a9bdc161041d4de68c59344a6ef24144885375a2fa084c9b9c86b11794dc60768114a6df4c8c232536d8d7a4dae076884ca6d323e44878610a6cf035c909533b83be4cea448c8910dc14d960f581ed00514cee1ff933aa6c71bfc92b4861909221829b0c90511c54d7e0f79246a6bb0a14308535b8c22) (q (ReplayFast.packedGroup 6 0xda41668e3a86e3191c01f8d5323c61bd409b887910fe21f444b86eb1192248c19b8339123205a4233871d0e360da41b883cb04ea17cc3fd82130eba253c4334e258c8e3892710cd531c4231941b483551c713196215842d085e319416b8c229c9f50940b54e3782821bdc29a4e2d9c82361c6ee82ef286a38224aac49d0105227e45f895481570ce444f887280af0a6c05580570015360e31086310e5d20be41788ca9ab30abc6a1c619066d254e0938dfe9167004400f91e8815b02b46ee46e5894e1a8234ec1ff239502b605686471ca102b6a20842b085a1b9434e88b3007e254c6a18d7b1ac604e42a580ad1b161c041a583451ada004400c91e310fe1bac464816908ca06840d38495014a34d2056c8b30d3a1b944a98d431ac651046bd854b027200fc37991e3015a21fc43e86eb1246360a6a1d4411b6e350c7408e2d0a9604e401f91e3015a21fc37588c902d205ac23281a1034e07fc24a8dff1ab138b6a208e810a9604e401f842b085a3a94380834b068a38dc008801923c621fc37588c902d211940d081a7092a02946ac4e25919622046a7c03f23c5350ea208d4f0a9639ec25d8d429a9f00fca2082cd1c4a478c43f86eb1192119424a80df03fe472c0b68e2d0342069c6a78e49808238fe0528e29802e0372712c03f1c4a478c43f86eb02d607fc06f4dff808251ba6cec011003e036a6a3c34518e3007c00880dc92a71a744a9812d1ac5254e6a98953021222cc01f86e52882478c43f887d0dd620ec4918c711a8e36746ff854b024a353a6ffcd53007e04248f1887f107631c43758dfe9c4b04cca5d4dff807e0494a20842b085a353c6af81390e0205aca6a83449b3b51042aa81251a9e04e43798d8382d21c6c21684291ae30e541cb8c6c9a8f354c01f810923c621fc41d8c711b060b3c69a4953916600fc34e86e5288204b46bd8d631ada02b41a58d8a91671a7437294411c9e35c47248d9d007650e46ff8d47015b478c379854d0272113c6a9829b083e21e443f887d11da1bac49185330a6a472c0b4871b0e3a1ccc0c387870bbe078413a87fb0eba46f44a980531166095440e80ad0b59351e084803b1ae2351c6a94dff821200ec6a98e55069638946a3d1e310fe20ec63881251a8d31c602981a700f91a7637294a70c620d3434e8d711c7e31c46ff469d807e1a74707d46912911a7601f94a70c461bc4315835128821a746c18d7b1b16152438d91e30e9e21fc464947708c91a76707869c96af0e4c1cb8b569c1f0b3c7504c71885610bca49469d8692529c31186f10c5605241a894410d3a31c47418d5318e238a4029803f23c621fc41d80471d4a3a1c2a18e9d046605f40d0807d0106042424a8d438dda147a638c03f23c621fc46484650e36125475291d70d3604b428f469d8e9e00fc2168349294e188c31583512882354c21491e310f221fc8c7883b1192383c32e94a328ee11946a18e2900a60204041827d072a0e5c1568c6701d61a7463888031099528e6a982a905a551de24a8e94a3af12548eb4e0f807e478c43f88c9107621e48c78349294e188c3158e0f092a1d3c8ebcd5305520b4c74ac6ed0d41383e0a483512882354c2328d431c1e38a472dc053010538a66a785491abd383e0238d5303420e540be82b30466014c6ab85431a9d350e1a49441065a383c2a48e2c8dcb51041968d530cb2394401f86e506a2529c0a486f106920a9c43c887f10fa21ec8c788c91246208c72d8e291a86014c24e82b3299e0ac2735c27d10064d1a714c0471aa6196433a8e2908ca4904a3b81c502fa08cca574d439a9e357c6a185490e35396e6bd8d8b1cb635b2714c4970cea39ac74a875528ee528c7144e95a3ae3a0e2a48e829cd739ac74a94a380ca528a8ebc71b1d4d396e2a48d378eaa1c6a372ce51288210ac21686e51b52358c72d85491b761c041a28011003e0d2ca4a91d71a6d52566a98675055201cc1694e5b807e112472d8d3728333a344ae4e5b885610b40208e5b1b761c041a2801f23ad396ea208da90de6010401f82a710fe21f4464892308ca1c6c24a84970eaa36846d68d99024e01940e680a48dcb394401f84491aa61964a20829b085610b4153887910fe21f437588c9124650642aa91cd12ba119424a8497292a1b946a78e5b1cf601040938065014a06840e681691c5a04cc3aa83450de21c6a372c8ed02721bcc8e5816910ea14cc29a871b0e3a09d40c384cb0f0e177490087550dca06baa4ac8ed1aa60a6c6bd8d351aea04e4379806510ea14cc29a855f099612342808d78a83300fc153887f11921bac2249441085610b4a4a8d7b1b1604e42a5870112ba11940b483451a6a12540d0801100325062a4ac03f1aa60a9ca20949529723a1c008801f069638b48eb8d4f00a61274a4c54d583fe5352a4ac87f0dd610ac21681390a9605ac0ff9495068a5356008801f025a036aa69c1271abd53460969420a99f21ec411887f10760204041868301d609f40c283950e6a04541b988a3108d53362cf84d4a997126ca4d54c98102493434054c78152134aa62c6570d01530e03194a0a6471bfc9284e0f9c760d447074df5a3c64c8c2314d539bea0b0c6a954c198ce0e5465d54bf8c620bb2a5ec76b0d4152ee09c94b9885610b4a2083450e023a1aa5bc23301b552d6019846524360202a59c8d310dd) (ReplayFast.packedGroup 6 0x5a47c98141067220741e3805305da0c247c541699fb63e0ca47887b104621f449185451fa63f343798fdb1b7236dc12981691afa19fc7da86db091e12442b985090bee147c300828b270105a63aa8f9b068e05a2129cfdb0f4e1c5c3a787551f360ee42cd4203a91e21e446685451fa60a6437980a9089e21d432b8fb5091e13e426b859d040605a617a8f9e80af00ac007800d1ac6015c76081691e2d081e32c8053056105a6310863b0c3e113c7ed8f830de60a640b48fb509360154674947f0cae207c43a81a3099213e42718fba82d31bcc247849109f2157c153820710f23eec476816909c9081e05486f3054e21e443e88cd11da248c129853109da167410342538de613442ce859f040f3f4c2fb87a70e39080e2fb841b0bf105a62ce853080af188431d861f0056003c0068d6d00ae3b2475a81691cbe23d20b4c2990de604e422785330a6a157c2ce849109ca3bcc77a86570152167c7808d5f1e0a11e467484cb0c3a215434e85f880af1bcc09c863b0c3e21446c0805723c621e443f887d11da1bac49185330a6a472c0b4871d0e36157c2ce81ff041206843d3874f0b2e17fc8a640578c76015a0d1c6570936015423d40578de604e42278ddb1fc6364c19b83391ad2251c38e871b0ff61e243a787511b1623d442c91cb02d2081c10182010412068c3d9896112c6228c12a825300ae1d541ba4d698de604e437588f302d214cc6b490169b271bcc44e889711e6250438d874f1b15360630f863b1b021bcc09c8d951282251c47686eb0a66472c0b4855f040e364c0d3849109363f941a38fec9b2b187c31d8d810de604e438d874f0eaa362c47a8859239605a410381a11b2a0d1c6ccc59b217d36562cd8fee9b2703446744d8b8de604e4299855f0b22405a6c0c6f30272478c43c887f10fa23b437589230a66472c0b4871b0abe03440d0874f092233a42cb8d7b8936447a6b5c7990f91214e32c93ae90a31bcc09c8d6b02d22144429885511da20d443e8533054e157c24894cb1e3935ae7b781a10de604e46b588ed1282519c38d4d6d8c7600ac6b68d7b1d6d35f632b849b0d0535ee09c8f2528ea3d5c8f1887f0dd605a40d08f711aeb0eec2cd4d6d827218ec8108f0b28ea43246b68d75212935e68cc88209aeb40841a382f521c935b609c802b0dee385c8f181a110f245544768d6b8a66157c2c94d698abe06842c94d639fae45748a886210c76187c015901f1e123ddc6b186f3027200ac007800d0a6614d42af859d09221394892913500aa02a46af4d63a8d223d26afc2990de604e4227881d001621444a088f502d21c6c29981a11aad356647a885902d1355e2af874f0b2d35063f387df1a6b1cb43e44c658e964faa442c6210c3e1404247886d802e138a433c03700623ac2168c2d123c50f2e8cc887a86e316bc93242db8c8e353a0e6c1cd1ca10b4644b8878855f0b4443c91e30c2a184c19b8885055d0b468c788971ab107367168ddd015a354c01f8647039a35ac6b1813705a235a416d8d6d06d2478c43c918f112e0cdc30c86f10dee0acc6bd804f00a6017469a8d751afa10ac21784ad0ad612449288629003e0bb216dc2db0aaa0dc216dc2db06e30d546c542db815a35ac09b8647007e1bd46a091e285a304dc323803f08920fcc6a9829b085e10a416888671ada0d546c586f506e2196470b91e310f221fc43e889710ea1bac4648923067205ac233871d05b609d42f983cb1869219e6a9836918c90b6641688b485a304dc323803f0a9615442aa8d7b1b0235f46c586ff05a20d546b642d19aa60da48f18879231e225c46683370666186c30c82af05660b64027805300ba34d46ba84ad0ad6123429c84f90b3a16bc26b8d78839b10ac21481cd05a236542a885551c3a219c71142d1839a0b442a88db685a307344368d571b263a642aa854b026e21b4323803f0892354c14d823723c621e4a298ea51d0e0d841688d5f00a6207405794491ced364e6da8db128a636ec6d685491b52191c01f8d5323c6366443c86170ca2197c4668da1095615ac245849109f2006429d859d0b5e369405784d69aaf355c6c98db11bf708dc4a94d998c8e00fc2248d5305361bd42a491e31b5221e443a86a30d5251846d24d939aa61964323803f0a9e36ec1aa8d9906d2478c43c918f112e0abc159800505ae0cca6abc647007e04dc2a8855523c621e443f918f0dd6254c0ff823702ca3a7474581a106aa354c32c8e35292a0da46ab82b30082013c02e8e63024a12b40524d3f84f24dd24a9c12d01bd21b6a1a842b0852364c2a885551c0a3834433c23728a10736a1a8647007e11240e68dfb1b2604dc4338e1723c6068443f86eb119205ac232895d03fe12544a98d3e90cf50d46fd8e0710ce21b46fe4d41885610a443f887d0dd6248c0b5943d0e3921b6a1a82cd1c0d219e09b8647007e478c43f86eb059e05a40d38d3e839b219c71081cd1c3e10bc21486ed28d50736323803f0892478c43f88c908ca257424a84971a8238647098041024e019405281cd06c1219e7108647007e11246db813710ce385c8f181a110f221fc43e88970dd62324491816b08ca119c4ae81ff04ea125471d86f50e3a1c6c19c85f30ff621b271dcd5f29a637fa433ce211b6e0fcc1b88ea51c42219a1e5c33706720da41e5821326e6252a433cd5318ca)))) (q (q (ReplayFast.packedGroup 6 0x195c6c8929d1b450b461688dae88c3174c60542d189da1814301860705a236ac2cf84af08c2368c6878d0308ee33aa230c6050c0e36c2168c6050c06497c29d8623002246c209dc7e30c0a1fc493d8fed0b25002674d8f57001204ec6d68fef1d2e1fac73e854505a108160e3926282773fbc73840099d363d5c7518e6d1b5a0024224863f007213bc09d82051cde39e42a186f308ce230c23088750532373a230c6050c0e196432b8ded253a3962102c4ef00723a8c31f84491b5a181430380a90c3634cc74485a10a9e12744ae85311186232c462881f231e233441e88411046135426982050b4611f472e929d1bde196402988530562118434186810e6a1afc0c287530b4911f632b805509f611f230dc4ef0072150c42c88d708cd1686751863f1b5a18147448d510a9e07143d484671cba231441184bd0b321d3ca11413b9b5a04ec742447d88fa1a0c04187510ea637549fb4531893a18fc02887aa8277186c74d8f571cda002427780391d4618fc2a184671186232c40f88ed108214c46988e790ca6353424e85a10a6a001c002813b027e1c5436082050f1a1eae08594b48f1b23ac27e420589de00e4102810d01a51c56301860703461eac67945a1893a34c427780390c7e150c23388c51046230c8c7881f0c2e1814303878d0b421c540d18e59253a37b402988530562118434194b50d021cd435f81850ea6042c08692188e2b34c438a47ab894a396238ac6c10f1a13bc01c863f0a86119c46389230c36174438a87510ea62474490890f0f56092430846539eae14c473c8e9b1cda0024751861b0ca51eae47484fc8f5318143038e0c8ca713bc01c863f0a86119c46389230ca514c674d8f571cda002427780391d4618fc2a184670a62378c465888100720a9a298cf571d3639b4004854309de00e475185310c7e3a34233465581da4eca298c61b1eae3a6c73680090a8613bc01c8ea30c7e119c46389230a62194e38d81c50c0a1d3c25e85988a633d5c74d8e6d0012150c751859f0c0614c469d849d19e914c67ab8e9b1cda00242a184ef00723a8c31f8467118623b446288230c2e12543418ea30ea61d4430d8d2d0ca634ea004cdad1d4618147238e571c9618f437985450a621d3c3aa8e27038e166425e87a9001219546e440098b3e113442c88d91056209c43780090a691ea630286070cb2195c353cde9253a391232acd2f0d4a3a8c3a887530d4e1f6c4988617006e12542a286f30c7a352432988ef10461b8434046538d4a1a9c4908917092a167c27680a90a6a00143088205021a20dc06945319cae36b472585450de63a8c31e8d2f104a372414c85310c2e1c6c49489428a6315142cf86f30c7a113442c88d91056248c413886f0e2a14c429a86530caa195c3d487ab0312247a412ce571b5a392c2a2859f1d4602a43f187f1092a347c3bc8e371c8a126c6a482c51bd20a6c02e83491c22209401b8dc89c6f36b472580a90c0a181c94e848d1bd2013c032829b1a9200b441283491c2120962268e3702822092736ce6d1c99347e3018d1e8b4b16942d192189cdb3d5c74d8ea30c7e00e47368e21119622041538dd6a3af18143038df1253a3982736c54f1d2d37e630286071bf24a7473651bd825e14727f7c7e30fe212bc745927b1fdb071c3bc4f579eae4ae474d8e750fd6394c7f68da91d093fb62a182d09f6b20249634f9386120af27abcda9018a097c13386031b66369c11d8dab0b3e3d5c60885431b3e36bc73dd41b1cf63a2a7abcda71b6636a46d587eb0bca0b4271bc59f1c6d20de41b80809e3b513412f82670c064ae46d24eb780ba197c23d4eb18c0e12bc0968518904b209c4124e8b8c0a3a2a752c6050c0614ec92f80190c56488274ec519064e145a745c4af0b253a1e93a875c9d031fac3f186030bee17e411b87c89cf749a43b784af24f539de02591b09cc713ac2334e5f846a17e272ac6030c0e030435984e69c77180c2fc4e3588361f22711c6030c0e138426f800f0c4246526cac6050c063652710c4ef08cd387e951871c9c3b0e241c5833f1c330aec31c4e1381e64d3a706c4ad1b25381e3f587e3046a4ae43e44e0582ee17e26fecdbb0c1920fe11980de906f20fc41b4dbba5861b8a6dac49d093639347308db1891a122c006861f233536b630286031b4136a637f925e9b4b08e42fc4da1829614ea6cac457243d35de13e936a9acf35dc94e8d669b2701942464d8b982e17446084d818f4607ec1f74d6d80de4baa6b4c5e30e2625a493a875a9ac7104492a4d5f902a1dfa3c0c8110f0125861d6838a928f4e2434048f5829e4942479c05d0561216605484ed299921561788ed490a31994247469d91e62272168c5210b960b42234c7970b810b462e0859f09da341a0b4c6b309c9015e024804500961934234864b00ae0034007802b02d215347bc800d001e00ac0b4854d05a2408231dc88711360ce2168c00d001e00ac0b4854d0c4218ec09c802b001e0bd417890e521060bac1e383d5212a1bdc168833882d305a47eb461d8b36094c40a87f882d305a47604203839606ec13841698c4218ec30f8f1702d2080a268c5f703e21802265c5f70c0211e60f885c884a7166c39f859284073e0c7dd948f09c621e427c881f034614047da4169889e02a47ed8f830de60a64a478879112e080c30b86a91f1e) (ReplayFast.packedGroup 6 0xec70b4e7f8c7e525a73dc27b27f139e63ff93a09cef0ff49624e7185064c0a6eac27b1ba936ce1428db29a57174c69548d78c7e235a3c0c42b0f0139be14893d89cdb03cc9a94e6983ce4c5a732c2832689398e203930e9c8f191c7234df3833237ca72fc40125cd25860c8896090cf00fc43343d187fe0f4272ec415279d396613c92ee92bb11244ae48c1901a230272ac8132349393e30191829c8f00fc23145a58c7e1692721c5af09c938ee2e692969c6f1d2c9cf46638cc2198c3fc4e218e6a0dca70ac1f10b89383631686250d41382e036848c9c07098412c823a9c0319a42474df780d209c26f9c2b9071537be14580f704e137b61a48347047937ae30380fb04e137a613f81ac9bcf159495793949bcb0a84229867101c537562e9860c9b9f17947e44dbf8d6603042fa84e49b7b1b3c31c4db381d64ed495e4db18ffa1b826d5c7010e5d369e05f85b709c9365e05a82ea9b231f843f487c69acf203c3bb4d618c064e426a6c5cf2579352e14684449a670ef40e94d2b83c224a268fd28326ee182a687c27b042124a613d8212921b20149f248ff8dea0cda477c80505024da49fb48d7892e4ac2162c2c51d251f6e2e88ba88ea7181c096851c8d0704e4a1442c5858a1a0c72946a78076393a351c231236d1a0e695864d1cee36e22a0c3d505c90b1616884970c7e1504162803d08ca232c44091e31bbd150624b863f0c0a36e46ef803f23c6525c43f874f107616540d081c529363572297c80527e1139e05a830905c9133ea268e80858b0b14351852f05a2133c7298da900761904302854b092e39f46a8854123c61dbc43f8595107647aa267c2c51b521a8c32082d10c0a139c2a58e7d292e1d3c26744e78d4600ec320852f1c9a478c341874f09cd1a0e43d88230c82168c30386830cfe125436d91bc89cf1814267c59501461642162c6a3007614bc0ac82d10b46181430186070d4e37a472b854d1c96115c90f853b24be04cc00f86f10c62139c72384cf1a920b141b046a78d4600ec320852f02b20b442d186050c06181c2aa92711d2e14ec92f8133003e1bc431884e71cf2525c3a785950b22133c0518d60899f190414c844b00aa478c43c881f103a21d426781a28d4714bc3518dc90aaa378a351c6a31b52374a2a0ce2f02b2354493485408d4714bc2a58dc88a83498c0d3874f12dd14be16886a30c46497c326852f1d024f7c2a046a3a8aa0b44302860322c61504a43853a8a8305642a08d510a9a358473d8d548a8305647548e230a82374c2a68de31cf6375a2a0c0550936112c32085412806526a2a0c6410532168c0d0815d23c621e443d881d10461a0c3a792631ce202a46bf452f8a5e3a7c2a68e7e8a5f154c2a38e8889a71f8c30287f124d223ba168c2d10c0a181c26942d185a236e42978dad1a0514be33a82d10012235c3ed88ff0062190414c85a3089e15046fc86f30a5e37ac351887523cd1a8e3518753121a3962297c6050c0e14ba2a0c44f05a236e42a092b90d4d150616885410fb623fc018941891d704b48db46a78c0a181c35345418cea002446b8db90c0a180c3038dad1a06150494e88eb1c8a150c68f8e6491d719d400488d71b7236b468186070c0a150494e92b91bf215147408e648a8319d46dc8dad1a0637ac2a08df90a92475c6f484a10275150633a8db91b5a340c00488d7008e180c2a08de90a86347c6f945419bd619348cd84a123ad0b46302860723ae15044758d030a9a152c2a38df912524a746f484a10c9a0b42494ce4508fa3992475c6050c0614ec92f80190c56488473445418a82475c3ed88ff28ea24a415f88ea8a8304e409b85411a061c2c68749299bd6114c3ed88ff006219048f1887b104621f4491887f11921814a3a942711d6068449484950b321d3c3b78df91a661c6a494c5a30c0a11943418de90e9e12842cc47db8fb624a269ed48123c515063028603026604e42a08d028fb712a43ed4d338c0a180c37986f51a06487c687490d8d5224347004d318076478a697c54d0e3534b62a58e629a1f18143038d0e9a57056473d46798c264dbc30986190cf2505268fc2330bf1343e70a929d1bc9340e30286071bde4a7472e4cf38c0a05649348594981f18142c94929858237aa48fc23101bd23fe30286071a964a7469e48ef8ef21652475c6050c0e38ac94e8de691af18143038d6690b3463c4194841807e4dba41bc0530d06220c1584827816a0ba2412c76f04091f6e30286071b251eae41e88d48f5300c402994048ea7180c30380b709cd1d46096851a8e2b08cc71d46a5850a4872055c1410dee02aa30dd389248100260048dde8b47181430386590cae168a004c0091caa186a329c32b057e0c6230dc2f11c15169624e89448b4739a4297d29d1bed00260048db90a5e390c17a8dde8b431274a5845318e6a2472297c6031cbd13ee097851889a736fc94e8dcc899b0a1c406843923fa4a5a23ec6031e3a1f142fb42d19c06123202dc81d0a5e21d2004cea31eae00246d98da705a236f46d98d9f018a097c133823b00b636f46d98d9f0a9e13b43018d0680b711f42a7863d0072388446389231186207c2268d2b0c0a180c2cf85a31b56115c90f8d97053e1bd4a0b87510ea621d435284cd124223fc26985630aca125c02d847a89a7181430385d3181d11f630286070cb2)) (q (ReplayFast.packedGroup 6 0x14fa76ecedd093242a2a9fd53f0b0d55ae0c89556aad305dc92d5531867654c41f653218e6a0e4c9904b0f80820292570cb0f15c20e5c1ca8b08961f2c945768391161d559e2448070a9c71fa43f794e2aacb125ca624b45968e0e4c5a2492983be24a2789cf7f006e3c4aab1d0ad217a125c851523183de48c41f65561807e00ec7d2555f900e10d2aaec5d31989556e0a5817caab313ac7d55321900e4c82a1dc0f700e12dce5b983931719323e647943aaaaf01aca9c503f80aa014c81f5555997233f41cb8b98aaa70a1c13d8281168d4fce6f993f29dbf436c866849d1dbd55462e985e519e9544e3249512aa9f0a045c655458c3e5512aa6c01b002e003415c918700e1552e0378e00aa93196481f5547900e202c67e55458c421b62aa1c63724a10a7e316829eaa731fdc3f487f50fc254e2aa0c0b3016209c28edc7f70fea4874a7591daaa7f01a4247553d8d5a0ba2a9dc0bd04e11b762f086dd25864fbaa9cd25d057947f62f291fcaa6f152c4ae53ffa30a4ffc0145535851205dc1dc9267047a025c04681eb03da00a4152835aa7474e8c30655338676358ca98c261071154be9069466aa5b003400b80e09d671274759552b808e0384a94c01f02f925361ca894c94f70a8c1528a7b26d62912a93c5e70c1908460b085f10ffe084273cc78907fa39e2a92d17f2815548e00b848ea47348e46ea550f8ba607848e354dfa9be1832965c5eb259639ea90ec6ad05cd25363fd827502c21c4c8dd48a5881e0d0c90e48a182c24a1a42ece21114a228448b885d129a25a40d685530eb54ad623b950f0c21343e2f2816104fa01ec30592b51222092c687550fa7464c4a9ffc171039d252e1d293fe913f09e4202894b113e543aa90c62b0c621b628ddc1850e6a46ea9bfc34326fd54560f795149eaf0fac7ab83ecaa3f07dc174551d894a161a14fc6330db102ae14f80aaaa2b1fa420793d32a2a08e2a8dc2811ad154660f7840f06760fb2a8bc2a1054a0e1aa8ac6ad104d084613a860d1226244442d8865042206b271ac7e90fc238d2a89c6610d4136f63698dbcaa230d0c1f6550f8ff61c4c3ad52b58bca058430592b50355543600a802301c1541e1d182b52a0d542e15a83af28315426023817caa0f0cfc1c355058fc21fbc1dd87230ef1540e22b84530afd540615284570e1618e2a7fc22101c153f619f8388a7ff0cfc98252b78502058495b9272a7cb061c47793e50a9a4ffaa7dc79103ce16aaa7cc00d057953c63ff94f0a9ef07c411d54f5820e09c2a79c27b15e553c62f386089a5709ec69549299252182a695c60b122203444328d2aa9df14842e454ed88261f22a3ac58528ea15faa75c0b905d153a692885c8a9cf0a042f085552975539673493611cd9538e2e482610b0d538614081852975537e48880d110ca519a687c8651a1d2396079818b11c953763c483ce91cb11dc39c88e492bf06744af54db82721a9aa13c7fb0e26509aa6cc5ed29af116c27b54d582c20852962c3bb2589534e1d194b8a99f17d497651bba3761d6aa66c3d505cd532e4028610a41b483430554bba56e182aa5cc33b23a952c60ce838ca95f062c2b24d1b830e346a494d20d1251525e02a942d0f571eac040549588120d141b05487a5ce23caa42c7ff0bc61832472c8e509fd52062ea84c721e551fe2918564991f0e5c1c88c8ea8ef0e8c1b25475832e14fa995c185265551be19d8d62a8db03442f49466a8d709841c65469830a3882410c8351041519e13d92cf87f64b3a91ec805247951863998566a47b0a0491e5453901218429f7c8090c114f661fd93d8a47b52149f74ef1a47a3bc2a01d40300f9514632b934aa88300fc233543d8e6a0e543ae54278bda1edaa12c4810db145be8b78f54a84723cc1e5c3cb23c550660ce838aa82f4204837849720e1505601880371d6950167bb8eb509363d829fccf09221e126489253f188261f32088d18b022123ce32f88f2a7d744d47bb84eb221d4fa678091050932447a10bc3d506c1085610a8245042d34d63f487e11a694f660ef92868423092c10853cf972632c41cb8ceea76732e463c839117314e866918cd707263222297cbf30a5e337a9cfd01f1d9212747fe5391a18a3b6c24e90a6a5d702cc9755389808a02929c0cffd1e4613ac803537580c2161a743c8051d0d4dbe29188eea6d707ec1f85369a00e3ff4274901aa437486c043535380a64882441c659040e220c3405321886a227c3ae4eff8e6a35a2778ceff1de23ba298bc06d0ae61242987c80526070a0430852ef801a51b2975c21f01b14b9e44488d323dd475e00791d6a58b1f843f7872b0d2a1de2957c02f1d894a8e24d9002a50708dc06f52718936127487651fda52e47f446052698eaa455291cc79124713a1e7438610a4bf0ad41c54961856a2582918c3490471488601980812436251290fd2750c2148760f783eca43323242d251eb862a1b628f3c0b501b9475e00b80a4a37b444c89b84eb1ef12166019849d00a6081c42c8080a363010406e51a5851608e28c1c503240d251e4a38462905f20bc2314fef826e23fa7f6c01705d13d5e05e82e89e3b0c541734e9f83d6055a055c44f015523d66d488f49d1b0a049184e8984fa4c8269bc63d1a6d347e2e68d1e8cf300fc33c4d2d807a34b26b4c7fb1ad13a062e893e89c2f) (q (ReplayFast.packedGroup 6 0x56961b2959306b90de61b2837906c556762a4920eab2b19048ae55918c7e407aac7c6410c8e443aac0c033241d42eeac085550a9642eaac0d0a90a9a4282057c05d053602bc9124ec3ab023aec75e85491d855606ac085550a963bf2ac0ceef0a9a3b9aabec6f30e3955b60fd8d62aaa3166c2c881930b0d2dbe1c98b6eaa9f0bc484048559d6a2154764554580a647b218ac3152a79550e7bf81a71fcd47b601891ed23c554be7d281a7214554567fe906f05de434290dd18503ad25164a280332435537e17790dca747441496bd1550a9244ea71ac05500a6410a6fec03d0aaa483a648c6f30e2d2f6e385956c971f00ec75d4a8d86b61f141b04a498e5a193a36ecbdb17d20fec649429f825e1f843f486dd08361f342e58e350e520c74145951524060c9c3f78dfd14922e3c14f95030a2232445478a8b152a2a3447d8a4a9bfb106c14583b902ee49ac0968238971f1b7471a8729064e0c74524859b0a220a7a36ec32706461fa43f086b7171e1ca4ac887c90f8e19d420885cb25ae1b7413d8dfca64320246dd46dd97d62fbc5f988090db94b5e3f087e925ad4be613d8928a5af1f1c2e5926f0f9137f6a978cdf901237f25c7c327063a1fa43f08b8f053e2924147809d0772145c66f87cd0f8e0d640e781d52ad634a625d82d299bf0c741938b8f053e292404e95452a420c8c35b85cb0bf234a496b92f904f63ed466f52f997ea563c5ee8bc7100a182416b890f2422384a96bc5cb25ae4a1296cc2d720c94b5e19386b717c646ee1438fb49c1b162c9044d298fd21f84208957d0f912f7e2e98d0697b710041fa8bde971f1fa43f08b8f051e02741dc8bdb0f9a1f1c1ac8511186d2f6e2888bda99bf537c6714ccf84f24c825edc31d17b648745c783b9013a0a3c07d812d0a06141c6948cdf08ae1fa42fc8ccf0b9234d62c888569a53030c0fc85f899bf0ee43f485f9186e05c40bc8ccf0b22215c0eb85c92a864612667c7f711e216cca714c37839e07540c9859097b71b3c2088ccf1a6a54f40119580971f0c9c18e83230fd21adc524845708aa114c22880230c4a009ca86953d025e14447068ccf17b648d42e08b8f03fa30da5edc51117b656945344bdb8b961fbc2298e0d08a2115422b8bdb2b2a3bc2667c7e90fc210446c085f90f992e3e5c78cc898d70e546354c5f88220fba61bc7e90fde166c2358ef117b6172c2e39235177b55445fc4a49825e29225a9c39523752d165a28b5294930c9c19186b714920fcc20d8c37083610445de4c378fde554c96c4bbdaaa656ac5c7d5532b4d29265248327063a0c8c3f487e10d6e1f243e685cb2b3a0a2c90195150a222ef45c78c37100620c64188608986f30dc6638ccf19be553c40293a31cd92ef65de828718be32be40592c698bf34a465792d718bd2ef64038bbd050e4b1a5ded297099a243c1cb88ad16fe2d9497c8bbcaa2b54541a893baab3b1fa43f087c91a6a1f34193831d064617e4abe959d2aa61adcad495ab9f6a338aad4d5530d6e569ead38803258d569eaa794df900a537aacec31d064e1fa43f087c91a6a1f342fc957d0b960c8cace95a6a0d73d6483582f11fe156761919553063a0c9c3f487e10f9234d43e685f92afa172c35b959d100e4b1aad3cbe52509567e2009284aafb1c943fb87e90fea1f843f78d812afa07ec6b182a32a7a1ab41a58dbd002e1b64a9c866305a556765f19284aa270fec64a453b829e14ea5f1c40107ea2f8a5a2c39716892926193831d06461fa43f086b70fde544cacf82871492172c3e683f308364b6696c959c94931adcacf8a490a2d2f6e143880d250a4a5c48d88bf17b610e41cb84011691567e5c78b831972201414092c6949349bc36986cf0fd21f843e48d350e4a560431c8a492a970fd49425513864e1fa43f0959f0f9a1f1c39687252a260d542cd846b05a63bc41508dbd2a95567e193959f0a2d568e16b8e12ab3f0c9c18e83232b3e1adc5c78c912b4e1044ad155a799221b3c69a95812b4b1adc5c795a3aaa62014a9795a1a8a619f46dd4c91883634d4648859b0a0e11ac778559f8b960c9cacf926f1921567e2e5959f08d649bc69a559f8b36141c778559daaa62f6c403917cab373f042a48fa6a6a7191c9a9559987260e5c5b65595ab2a165203cc079035d565e9f792c3a5861b7aacad4e30bf1564e0a4817cab231f843f783bb2b09563615082d2ab031044ac0958d054a36f2ac6c411068656025c7cb8f19c60a047da54df998e2fccac694df193154be6638bf32b1a3264068952e9b9f05846e7558f93be36f45f6558d998e17a45f9537b84ea4dea96cc8bd101a4b62ac5c80d2b134b6c8fd55878fc21fbcac2c7290ef1560e32c934aa9fb1ca43bd4e1d8746545c70e4e198746545c0ce941929fa3862ac0d27d2a3e4952abfc2f1202555f61d1953297b7554c5ed838f2afa54cc5f293bcaafb2d4c20093bc983b202c3704bdb886610e4405840118392d4e5ed839116a555ee27a957991be2442648c7e90fc2544c3e44bc5978a0e4464854258cd25092a77c1db29dd55de2e59244921b201490f890caaeb098413480c3230955ce1429572a4771c4c2f192e0a46b48ec0a9923509de43d2ab9c0cd0bd24b32ab8c05d05655496a92933aaadf0a1c3085557924a1eb2956c7f70fea555c95682bc82230444306556d82aa) (ReplayFast.packedGroup 6 0x205cb1d5677816e47a2a25c64b28951d0e3028742aceb179c94449078e0a0d12473c0d11a7d0926263879103ce39a42d689070492239c27e567383be0f32a19c6f3027250ca9bbc57d09250f5e1eb8344a497323c5e041198086492a089c11304920462427c425030a213a974c26107d936ce40081e10bbe34fa2d6c60d26ee16b2426d2e906462ba44268b4d01960c6c5b18db30bd22e82b38c4a50a1954463ce9510a4531e6491454b58ffa502a5bec63f093a52d2426d2e9109a2ec41e09671176621345d88817051a11142058b7d063639dc5b1484d882a59c45d987fb051a0ecc9d68819175e0c6c4268b62aaef4b0c95e52e9864a2eba426d2e90d7e03ac1428e77109a4d643068b7d018a55dab38d67125d30c8c574493384924ba44995671864a59c28eec80923b959c620c828d24a62ebcb3883c1176159c6401831b16c61afcb388891912224d2b38c2d505ae4d7c5be553b85ca02e4a9d566f8e521df26ddc8091b7657aab36c80926b54c7613b931c9f2b42ec7ca507597b6319225bc4b7270d26f65388a6d005126ee4de89bb005140367b3907505e24032b35c2c11ea54e1613f9384866f050419b56698d1a1a5431c56678fce161a9c6cf2305de3cfa069d38d01a5599615296638c4e0d72655c40307ea32aaa09cbdb28260d72b30c63f0c864572b2fc6290c421a82aecc2a32bb1597634d8815075e1dfab2dc741071159669b28238acaf028c0ea5655a0de3ff41788f5e9af335e41585653824a2c3a89dcfcd220a152c89d5651900a57f2472c6c511c9593e60285eb1a19593605b91deac970a74053881c9c1f1914707957cac9302d4118812d260114d609c854d0de614d2970c5eb04f64b82430c0eb10c1591e2069254ac8b1cfc2bf5629876e58a2b21c42f0daa1fe2966c27b259958c6332848a83f307e4b1841d183260a240e85641894258e2b1fc79b0c7213642e3489f8726227ab1ec1fb0f460fb2b1dc3c305221112902c73f0b124812313c6270c6e1cbab1cc64d08d558de324872eac6b08740be563387664eb2b18c1f500514dce1de81d4886b4dcc21a4087810e18e2b17c2690b0d58b613185c8ac571e5c2e4530b83f64c2ab14c41708891e6e3cd879f0c71589e009802502f954a60079528ac4b0c9c06f545d895a5172b11c01902f9128e251919cac43010c0e280a4a3a7474c26b561f816e0372925c14b00510cde37b833681130224925561d805a0202b0dc65900a6230c2d0918f275d5866a29937d0acd585e21687410ff105a60608168ac1f01bcb07561588361f3ab09c73f0ef15846009802101b9459e8b382bcac1f19c424753ab87ba4eaab06cfd31f5613a47dd560b8e0e1c0c3fc4ff58a8a3fd2b04c549201945fe8bf83d2ac0f1bf437d87f8ac0b09dc20380cb0425175e3c385d70f59580e1419601880645f2affc17302f604021e7d3c1079d38ce14183f522f90c1e07983069c6338cc71882708d23203434855fd917a245c9ae55fb8e7a1cec31c46938872093c45c885b0d2557e640787291f1157de40b83b72759077614181dcabeb0ec497a55f38b961332af8c6991abd07760ee8116abdf1d044b055ed830e1ccc40384391172216c47e894f1bd24fdc2a6875aa8c3061ca3053ad882a352a349c27d27591a2e3458692a60b204c98255eb90124d72af4c4db0a19579e167877c8d271a4c07155e5901e1f1aaf1c80326ba244c48a894f12621d643ec86e2abc30e5c8fd408780421392042c0c50399000604380010109387e32189190dea387aaefc40f27a5577633687f8abb7198c3505233a46608ea76ecedd2161451e2a1854f228d57661508318abaf490c18c48e9857e23a28b8c3ad22e15756141917c908f253c42355d383ba0452ae8c1ef081e08f2ae7c191039d573601d91e3238605927d7cfaf222e154487355cb859e0b340e753c98a8e43ea317c2a10c5e189c9e455c98c561a827eccfd922214bc69788118ab431c041a2559180964672ac4c6af09bd4f1e20a83b51a954c161e09584a5cb200cad048e98582073a457c3ad26091a4614395888d131a4434480e291270fd416b880b0d7e224c1828249049a4f1a449c893242222bc45a83d3048a4b92341ce1326a223a444a416d858a3a8a0b3c6470a961a0a001c16d0006059aa85c5510a963d9a842c139026e4212330c6612979541e28191b2a99f20243ff8ce491f7173447d51eb8d5a47aaa34c6472b21317e3cc8c5ea8331d14a8353bb8e82542a9bfc39528d14dd63d1937ea6271b149894f1d8d5a3c724a5c745129522963ce88a4a3071e5ca674f538e9650627a7c6ab2305113e20993ba80b7113c02d4f4d9ea63d3c24b8f4ca64301949ba4e01a642514a688c5071c0111862308d10ab8f2b245668523157d571635584deaa9f407caa78f76ab87019470055c1890238daadfd2650bea556a6fac647007e37d2adeccc1080230127ecd1470a963f62addc643007a1554953871eab73202441855b794be0fdc4fa5177901245daadac33b24f947ae33591eaab670bd479f55b18c82126c02a91ecab5f3fac7aa82f120c956b683d8f6f05e2405aad5c6690a0e1b62a5dc281297524f649e92e4ab531ca42cd55a78a9e119a49ec93d18393bf62a785431df93e76149841724a53e5e8c2927e9f2b3e547ce85491f2d40f609c854b2079))))) (q (q (q (ReplayFast.packedGroup 6 0x1576b74832b004e00740118015137a054c54389892d9659e48618a732dc6143c131825b04d229a4b15855d14ed58ae22a84572c5515760a98a870b960a14305891311ee116c2ae845308ae29f42fc970f04725b3c0ac87e70ab2161c2918a78ae1f17e40a9841b150d5b3e0a98a871b4b20443e4455d8b96115422b870f0f721f142ae85c902b23692861c989050a5ba4504845508ae033c9a296cf10860b5c4708a471cda430ab3cd6cb2e1d53661428114a1d739b44de4cdf8d361de20a9ca710bce59e453f87ff19be278487596e914125364b6b8a7d29e2243c48888e1124a39b43d98a7307e6143c0a954d98f4e53642ce85f6ae2b0a149dad3b50c19536653885e721d6115422b8a7d2616291c53b94d907fa4a22a6cc5e72cf229fc3ff90eb04e60a141408989136e145453486091222237c49294d90f66031466f89e103e20fccb89c177047159e6b3c85cb2dd22824b88c6bf2b7159e666f89e12dae29f42e89679025a5c3ab7bc6bf22ed59e6b748a090d7e45e44c453b7946206144db50eb88aa115c3c490ea99bf4edcb3c8cdf0a2629fab3cc27b0ffe29c42f996e91412115422b8a730c1a243c48888e1124a39b453e930b2dba291a9dbc27b0ffe29c42f981ff0f4e008c228801508aa115c4c480db246a18342fe891126162194b3c8a4699bf09ec3ff8a710be607fc3d396e914121144229845508ae1afc9db860f1312337c4888511124a29a4b6e8a47261617f4890849722155bc6b7896f713f95ba618e96e8ae1f114422a923514e15c364e2930b13652a3e22a845714964c2c547570b953a213c6328a34ae1326046328994ae0f095c2225705900a1822b81c9930bca1734b80c9792dae2662b7fc80510122b52b7ec2851f695bee146841924a55be64ec8c6513dd5bde2e98ad2adeb115422b8468ade71af47da56f18bd617444f856ef8bd6178c4f64ebb93da3aec4f15679819a59e2b76c5890e7e540a0a9c15314d15bae19d835cadd30c7c7d7851a831306242938564adcf114c22b81930b161602b72c849122a57aab6ec3ff28153ebe36b8faea1d7291c3c390c3a61629f27d7c45308aa04142864fa188a2115c85290b50a92430a3d2c26104b208f20a9d6d302a63ebc87587a52dba5b5c0bb96c704c65b8c7d04fd1a27e152c7e856dd892a18d4312845108a6115c2c99139223644042a48497229e452c34d872e8f4b43ac7d7845308ae5b7c40a873f0b0e098412c826b047a5b741a896d71d3618d401186330dd21fe43d296c107d15b8e22984550d961432b6ec8150d365b72b6fcfaf092a18d4312845108ae1cbcb6f859b2dc344e48808549229d5b7e31a86250e5e114c22b8c65004e0a240bb823d03de0d141dc835eadbb0eec3bc56db953e293c5388eeb278a263c1908a0ea1d73ebc24a914d0f9e4d5c229845721d55b668709399a732406ab62c45108ae44e4880854b1f914e66177907ca1d71ca4aa84fafadae17842e68a9e9dd72034b624153ada6115422b81530bc617344fe846913e1054eb698eeb0046114400a845513ce036c0a94eeb9dd61254228845308aa115c28989e91f5e279c22d910121d643cc23b84c713de27c42c685c10fce5542775ceeb1f5f17844f34eeb88a6009c00a817d1d76144c4f4849508a2115422b8eeb220243cc12985930b0e279c13084c7273227c2775c45b13cd3aee4d38495003a114400a8979014a01ec7d78ebb1dd6152c75f4ebb8a8e150c75d4faf88a2115c75e8ef90aa23b9a7d0c45108ae3ebc22d8fa129022abc55685d50a4643e2a40c45b08a2115423b9481158d3e86228845308ae43ac87385471f413ebe228845308ae2a7c54c8a9d0a4611dc7d756d783e24e62b6ac7e90a195b4eb6696d188a2115491a8a9aad9f4dc498d8e12ad9b04b4b65c023002a0372b61c45308aa03ac07696c2ad93173c54d4ab788a6115c0c28187156d1f4608287d0ad8f0a240bb823cacb70cecb2d56c5abfa38ca55bca3918ca2adab61caab0fa22862b60c31f05d107ae0f5817304791c1e3838538ad7f0a3420a823c842f085c1b256bd85124f52a7bc28929ed5aee1fc923a879f1e241e756b98ed2206a699c1930b1a34cab5bc7f90b725a2ab5ac72b0ef95ace336874b28b55ac61d59276ad5f077c2f483fb01a24b32b56c3f9281530462e785e90bc23042739c4eb1ce5570e336873f28b5563e36595c2a7cf06141ca93e6a9eb5504a7a470d8fba1c32805c72b0c9d3dfe7fb900b0a963dfaa34c7ef0fc21dfa393d58f28d23ff2390c7210e4e18e280cd0150eaa4062934d26922a15aae7e6855522a95aa617482e52d4f1ac41f656a58cda1cfc24952a7a54e1c72b51cdab06b55a8601e8462ad3f190c31f90c6ad3b1bd419c4b898c7e19644a3484d909a2e22420c6471081015e8ce805708d5160e0c9873f0b1a160aa65c5e922ed52c614294ca8c371d2ca5845a5893a186c2d2569b8522573ab49c14f0b5e14ecb3e856f0c625a4ab4cc671057e475415e56978ec21642b4ac1a3234e081ab49cda704e15a4635785b509c95a3e280960ead1b030435982e8ad17582c29f56898176141427056878c423a52b42c62b0c461a82b41c5b7043a17e26eccdd910fd5a0640f81a2acff1bfcb3ec5af0a7d59ee2c79656abeb1d04afa52f18506100406592f0acf3077c1ff8212ac77) (ReplayFast.packedGroup 6 0x1b8608897270f061b82567d0d921a213a48704ab781b6092608881ff0c020c84228845504911b8608881ff0c020c8422884552a1a0926b68923504f62aa41ff923a82231b8408882492dea172c191815307ee4a12370c11104925bd42e584571c9e0c9c4fa86e113d2273635e95b882230924b7a85cb2c56076c22b8e4f08460c840888979100a0a14306891b117e5c7c55b89cd134d2ade22984571d1a213cb7c48219042020a4e6c8051caa38cc0a941118046092400a962b03b6108c1908027003a044455b898f100a09ec9398f3d12362b3c4dd8e5513992b3e22984571d1a5c2a55bc3212d5e201c2ae96fe82230924b7a85cb2c56098c13081db08460c8454d89932d86201413d9573019a471c08883f712da2adc039815302b239bc4e04ac18b2e29da559c02308a2005422a971c954b114422a845721e644a42a58fb8950715d43a64249864209245418abb153e17845528999152a5ba450e4aa58652552c0a94a8384922a0c2ae4a95850a52c406793789507552c53fc5cd2d91298e72a859a933f148ca5745318d7a1afc4c88faf12f90926b7f84230642114c22b824912422a6c5518fcf153e263c47d85cd0f224af42988a9c92430c84229845714c6267c7d78921157e2b34510899d11f6079c0758285159252c4632891b147e147c42796e713952486531899f1f5e29fc0f387911f5e5bfc211832108a611542e786091236245c54189210d6e1afc2868a1912fa147c07288fb050a29dcb678a1b109e162c4d74a838e661cd4b67915f2e0129fe55d8a1d133217848bd4a6389f2146a4e6d03902a50926370899f139a5ba412488318d7a1b145104249adfe092455d8acd0bc220c24fcc45308ae1ccc39a96ca939b5bfc211832108a6115c54d8aa31f9e2a7c47d85cd0f222a749f7853198ca243c2988a348493173c124499fadfe108c1908aab15622abc47d85cd0f222ab43048735122e248435f96e914211b8622984570a225c843f789cc8c1f3ebc4714321954a0c8456a8ac10bc24fbc48a893114fe5bfc3704321933e1454229860f08ae0c84567845508f21f9c4e6d55114ed0c86552899f0a262acc56085e10652054c94b890f11c239b4190460f933e2a945608a630bf22b3c307851315665c9428a8a948c1f27e45318acf03c25ca456d827b15822a942f08ad52dfe183c4b6891b02c222fc4e68e551cbe054a531c9f9154a115422b930b14c62a0cb7f96ae9507298cb9489f904f6267c5608aa50bc224a41948a82ae5327e40688aa495b7180456d4a259eba3d9c2a48f74933f267c5528ac10bc20a1430589151092033c9a28a251f5e4dc4559572788aa115c2e484d10b812b6e31a86250e5e2a94560845108ae2b6c2f69141a282442c2a4915aae4b114422a85d5098e116c879432186422892519ca3300f62602b91c9f52dba2752695c4011a555c8622984552cb937564028dd4ae3f03b407589e91f5e2752b8ed1e924695c6e5108a3f15622394549571984ea09f44bc4a0988a6115c3998a08ae2f102c86d56dd850a59b296dc2870ffe4b6c21b49678ffe259c4ea8a050bd65b7295ac6c525695c3e40c93acae1b0aa4183570988aa115cb86528f87fe4a3a556c45308ae28dc6328aacae03114c22b9708ad3b1cd49bf969d0eb5282639a8a08ad9f114c22b8a0118ca286ab65cac718ca28f2aabd55712215b162e885e7153d477634d82d29277477449d567b88a61154b3cc5170a3e597607d850caae30f14b3d54b79002077279ec0ed01d63cf29e0c6bf15613efe9e083d09a7f032c69f4fb784ce1fe22cfc45108ae167cb6285470aa243da2cfc45108aa115c7d28fb71f7e3f242cf8543296d540e3a08386a1b707bc1f450d3a1a6125c86d54fd82725732a72c00b11ba135aa5bcabb2dea5b5cb778ac49ee3114422a8f71220d4ede3ff950ea5d3008c00a94b6a403069c7d2512f90963992875c33b070e0e143f392e8a1871d04b2e50378a9221027b8cf7109d644ba7e7c6bf0d7a3cf65078faf15312a1e39887332a062a7253fc6bf0d7a2acc7d78a2494fb203ca7e4a798cbe55c253bc0230c665b34ad696e905d129ce228845714e340dc8838fcf0a9644f2534c17703a9291e3f387c893c30a0c4f0811701ca5b8a518c0cf0225278648489e09413290c6328aca93c347cc50849b78b9617ac2e89700920b10942138a008abb0c940a944fd8646054e0a989e109fa5ba450480230c66114400a845508ae0ba42ae8a7d2616291c53b8a7101c20b5c22d80d11e791576b748a090aba29cc0a989e104f6009c00e8023002a174c305890f11c243aa2aec15313c209ec2ae96e91412144cb368a7e82a715740a98a872dd2282422a918314fa2414539851314fe29c435f89898b9e56e2482c153150e5ba448288e3148d2416b748a0908aa054c543918314fa009c00e8023002a26f42e794e491c7008c319856185d24d7a27ec55d004e0074011801514d214444de855d02a62a1cb748a09084e115c53986c501e6238c53e8e4f2dea58ac4f085cb14ee076c12b827b0c16244c487891111ee2384416886509fe13f44828a79030e15840c589b71462027c4458159041e13ac2ac490588a6115c63296e7276d238e5398153150e5ba450485cf098e39b4a7288e311c2291c482890f131227849af82d50d05262690087d31ba9)) (q (ReplayFast.packedGroup 6 0x237c22b84552616277406884f684930c84057845708aa079c98588050c12244449281112e4e299c3c187130f5909169b8898483cf072c0f38513048a17dc0118451002a115406e9234848b072cb7182631f5e008c3198245048f072c2898faf015e0c844c28a95140909161748c5e83cf091c057824914a22abc0f38321100a04441948ab50e261e1c1224329815e294472a841102a634ac4f481ef2d8d092619088050c12244c4a78247039602bc26389f914b60f4c51e84f3049227c41948799102210443e5870f0eb639541c9815286530c844fc81cb02222b4c44f81530652117a124c0af14b6044431a86250aae1cbc124455783de104cb6344f3815e296c0f3c5f903ce17da1e9c4c707a6117e19088050c122454424837313310f4e229845718ca02bc52d81cb08be11742fb83d288bf072c2fc83d38a2a0444057845108a62a3c2c8845b290243a21b9c0cf26e1091e0e580af06e6091c4df84c72e11091e19081cb06e620143048913129e044412383d3098e4dbc55643d38642072c088845308ae28f46328ac707a65ba40a98a1d06522a544cc4373adc609a4287845308ae166c2c08ac0848f0c841ca873503961b6c08880af08a2114c22b88050c125384489815d1146253c53b969d287a1d6c2cd88990c7a15342aa84951046531487341cb822202bc190845308aa115c2f68a5f26162b342ea96ff048e571c6328a3f084a1cd4304890f1236072c2d385a9098e247455886b72cf65c8428696e7133a03944e58285109d072e19081110bda5bfc22b8455015e297c98582472b8e2b342ea86091226253c1b9891111be228c2298c65147e117c22890f121e613cc2fb80c50f32104c22788e3065a054c9bf83931396427c0e59230848f17b422b824715925bfc22f811108aa02bc52f930b159a175419084510c12244c4a7837321f243bc2fb84c70c1e2ac21b9c45308ae319451f873508b62a4cb7389cb030a0e54a73875a848f17b4b7f845f0222115c22a80af14be4c2c56685d506421ccc1b9860911de091c48989cb071e23f447b82890aca155c2ad817f08b605640e9925b097a2a4a1b9c73308ae11549858acd0e262b5c3cc8413089e54641968a3f0316267c48088f9114e243c1b9929712d20e3c0a9827324a5117e2f6845708aa02bc52f930b159a27d40f081110baa0c840118451002a201493985f9121e2384b748a211cda2ac43d880db133a117c0668f5d0a9625b23d8c1110bda115c22a80af14be4c2c56685d508a2114c288972115261fbc22d9551220117b60578ab30b9617b441887b10bf1238e227879910265bec1a587c8906317b455985cb1062146cadc831d0dc120c6adc8faf08aa02bc31984530d6e1afc2868a05254a4d7a3d8c45308aa115c985962b04c656e435b86bd0a1a29422f6cab302220c8431a862508a2115422b872f0bda1c4c8de91132292152c7ed86a9825a4ba22f6cab3015e115422b8a67261617da22fc45108aa115c89490f909d63d9a22ec7992a31111e3f387ca8493114422b914082230c841248abf1006044456280af14aa111c22e96e914311176b6985cb0c12243c470845708aa4c2c55d8e6d0c1e2aaa223c45708aa02bc52a930b0bf25434b684249864209244038111158a115c22a80af14aa4c2c55d80230c66111c4f696c126bd111e0f085dd0802239a124c3212dd2054c50c8329152a264a0f3d6e911c504460578a550f4e115c22a930b0bee5b4a057c0af049227b43d8832103ce1fec08885e7088e054c20a96d30bee5c9c3ee83b31a95111eb56924f252d108e22a9136848b179caab94f0815f1ec40f386350c4a044439783c70642009c00e80230c66111c228862d08a6115422b87130bda09141a296e905da0af4057832103ce108c0a981110bee1804b9387dd2c6502be8999143221a448c848907f20a61bdc0a0845d08be197c35480ae848b20c447d96d7048923ee418845308ae31943d881e706421c4c31a862502221cbc30097271242165447d842302a524867b8823314e523ee3ee93c690631ec40f385ed06421c4c31a862502221cbc8ad81110bed1ec6418824584920c840f389ed0e265bbc3fd878911f60ff491d87b1048a45fa47dc2492dd20b5c4ea483190625b5c0f386350c4a044439783c70642008c3198a9b153e29fc38996e905da283c16b907e9063115422b81110bee11e43ee832103ce2a6c2118153278e079c1908a9b0e26009c00e8023002a39e44dd4791872a546a370c83127822842211c789050e5aea1e9c287100a0e5c9f241e783ce0fcc088824913fa1b841908a09158a108c40283d315a6173447d8acb2e0a243c48e86b70f222ad4b908aa90bee2484b6f850f152d0f4e1908805022209244fe86e11412108cb6b83d30b962ada0f3c111049227f437083211412108c0f396d70b9620141e98ab7956a1824487891d0f231b14b748a2887a7044412489fd15520c8422a845708f21fa47d7972114522a544d141e782222b4c0f3824913fa1b841908ac50b9a5c1448788ad07a65ba416b8a288dc3115422b87830f2211e456945f387ee45f2124c5f307fe0c843fd878903be09ec96580c5049117ce08881ff0dc217cc2118321004600545048aa915a61e444028dd52472243c35b89031cd22ad4b908ab68be72b542f985ef15892b5655485f11535) (q (ReplayFast.packedGroup 6 0x164c53b4329902e205419543158046044431982ed003a00540d080a50c6a009c228862d08a60d1415e8329062a26144c5897d05ae0f1c1e983692052126481543d388a2114c82f849920b90c56088831502a60ca4057801d0c5a0af40138635068a00540d080a50046117c50595f700f6275406c83d288bf044418a8153065202bc00e862d057a009c31a8345004618cc17680150342029422f807b149657dc4f180d905ae032c79c83691e4d117e0578817004618cc176838f078e4eb4011801501b20b5c4ee83d381963ab41b48eae878f3b441b48eca86530074011863305da00540d080a5145a28cc50082d71da90c561c88a3313022804139c909048f212448a93fc822304441c8824704e60c544c08329140220341e38a3326ba462c48443c788ae11549858a3d04fe10840578a391c761734489890f250a23f49088a770b1228ec0c38523105a15940ed87d9060a0b5462f840314850ca67d78a3706520c7c51f43299302202c35e935d122a24c460e431582220e44139845708aa4c2c51e831d14020c541938a3e862b0c5451b827f10161b1496343158a265c8451f86b7131228d2139c38f02222034ab780af0676540c15a965b04c2246c45f80230c660ba41f4824987e64ef2123c11104fe0e441c780af048e3ebc13980ed049228da139c111072209fc1238273063a2602139c111072209fc123838f015e092619d82b52a05091e1c780af048e1d041399533049109ce07280af004618cc229845501d603b4508965b06760c52124c24701ca0e3c13982492dc60c9c4be80f313210c56130850d0fd24bca139c0af004628a44d180f32cb60cec55a8261062a540a124c247071e02bc011827304922884b2d833b01e60984a818ab1062b5c843f4831507e109ce057874101ca114c22a897d136e4a1407983f313225b54a984249849a115c22a930b04922874b6785d1252e243c48192c10a462862124c6bf08ae115498596c522ed091e50080eb01e6260451b85132e4228fc35b8cae8223115c22a930b078e0e3c05796e902a6205c07c81e70222092422296f104e60a4c4f683d30652117c4d1824726860c94488899d124a101c9e8445f81d628a41928e6314410f4e0578817088a0964b2d4329871e5ba40a980f9015e205c0f38111049227b44828a39030a02bc40b84450526115c22a930b078e0ca41e98ad32a1e0c944048ad687a74edc1928e6315990ca64d193b7048d0c863a0838a849310240a9424581d62594b0241e78816352a088c38f01f202bc22b8455261606843a7802708a20054229817d048a17ec2cf811102c23f047d38fb30a9249643b58fd11cfe3e02088c027034200540be80f908ae11549858153081217ec2cf80af102e111414982732dd227f44ea89f1065225e4a4285891226243c4f788fd2422148c0c385650fb21ce44a889d9055243aa07cc0af02a6205cb7480230c661e642068248815f0c8407c80af02220e5c1e9411188be04444f38111153602bc0f3844f065a03e419084c7015e079c3cc81112a3228d2263c281100a1cd40c2885c815f04440578a4e88bf04440578a4f004e03e40d0801503fe05f41408321100a0444228845308aa115c9858a9b0bf205842f28dcf1f823e9c2ca854918ca2d4c51a43d383ce054c20688132dd21e640118633071e0926222825705d20fba122c5cd0bca27c207cc0f9022202bc1908027003a008c00a845508ae293c12289bb261629fcb738a9d04920f4c4c7828512d2244c22f89e70bf2036c0658f6687a703e400e80150222009c01189bb2dce2a741228a7f06420f4c22f89132e09117e08880af149e07bc0f383210e66091454d88fd133e51bc51a43d381f2007400a8111004e008c4dd809f02120c84b738a9d0e6609241228a7f100a115c22a80af149e4c2c24a845108a6279c2fc8dd5222e43e477c891300aa25ac4a786430c7e1d6207cc111015e009c00e8023002a114c22a845701f2293c12289bb261629fc2fc845f0326161c3ef81e70f3210443e640f987a60a2c0f38111015e0c84013801d004618cc00a8a4f048a26ec544842b26be07bc3078a7f15325c1448988fd05d203e44788591153a092454384770ac50f4e26383d30512079c08880af0046005452780dd082607bcb8944c78222279c08880af0642008c228801508aa115c5278a9b048a263c06d930b0bb220140f085f901963d74a85896c88bf115c2c882492271108e7d7851c87a7166c53b4329804e00540be8eba8493044454d916b0489091e22a845713324c2c4c241e783ce0c841248713048d09260f38321100a091c2f19705122224942eb8244848f04445544245822202bc22a8457149e4c2c54f41e782222a6a0e5c7350f21044608885e10396044405783210c6a189422a845703ce1cbc12285f72616299c389842283cf072c08881e7048a091c228845521e9091e22a84572256114422a85490a963ef435491bc848b114422a845721e644a42a4913283cf072c0888023002a11540f38aa506b2401486b82f523d23d8a0f3c1cb08a2115487a81cb08aa115c8958111039611542a58fbb0f8a072c22a90d9200e0bd43548f64839704442f081cb022202bc190845508ae079c2ce930b100a182448a88490492091c528832908b613ac547851504890ca622b80af1c9e0c8440286091222) (ReplayFast.packedGroup 6 0x44422b90ab0a9219e47f242ff863e2b5a013d6e9004618cc17484512d9a595200ec0af0d362afc22880af0776044422b80272142114c84e8a770ed642a407c869b147e10942798a93003a008c319862d08aa3e5485d85450846160c0bb8ac92b8e27d40c58477261609ec5588a5f0c163ebc0ef890f14420af4176882d20620bfc83144238aba272a013c4f3015e1a6c5498a770ed60eec088802708a2005422b85570ab63e548b68fa108460714a554423822211442298edd0a92108a2aec0f9147e0444a70455b815e1a6c55f4557815e1a6c55f80af0d3629dc3b1876b022211442298457217645b42ab85830b0e272c0bf94ba8aaf115c22a80f9004e18d41a2930b065a28fc0888ac92b8e1ce40c58de689e702bc34f84f3022202bc3a7845108a60eec7f390a3215a39fc85e44f3815e163c26384f30a47117c2ae44f381f2044422a8a3f15922afc4e5818b09e6054c40684cd256e178c2e689f515ae460c56644f393962afc05783bb0222009c0118015064657dc4ce80d913ea05f40b080cb1e1d117e088869085932054a3940f9815e0ebc07c82c9064e117c08884cd0b965c0a22fc1110506562a164c0f90592272c13f81112b15091608884530932127485740f982a602bc19196e9004618cc17488170592114c22b8c6508aa0c944e58ac9144226740c3842704fa117c98580f903ce2b3456b89f50bbe0784122445f82224b6452f42c9815e4a64afa819108be0b2486180af07621d04289858f253257d4160832706a2573c12d96e30a31117e0578153078f58ec148834d11d10b261e382c901462a4a164c3c7015e57d41d8845308ae3194088845108be13cc164956289e70444057845108a6115c0e28abf2b8e3e5485590a10ed6125c85b445f815e115422b930b14be4b7c1f983f907ee2b5cafc89f4878f064405783b102222afcab483c723fa27d2211c11108a2114c22b90ab2142126476c43c7832202bc1d8965b2ad256da123c739133d044629182470222100c96f85228223148c088845508ae2744143845f25ba299c1f98401261627f40f785f72d8d0c5617495ac848f091c1e38523062a044405784570846272c4ce8583063a0a1c4068ac914424b7495a840107ea2ac44fa860f14bd108e12383270a460444011801512ea037414392dd07e610041fa8979130a07bc1449712848f042418a84950846147c0398523063e091c4f044238a460a0c08483c7062a1254319842315464b7477583f30a32293cb7187992771108e21185cb0212148c18a849502220e3c01186330a3e0c7c28c82e92dc6098c12d82692c5613cc4e28eeb1a5626cc9af89a689e738140e74423adea0054084802301ba148c1418431062a1254319845108aa147c28c831f2dc648d4174826325ba5b6c1f99246878f0f1c08486db0a4610c418a849508460caa1e3c6db0a460a1c96e845f08020f1c18e852310160a1c96e83f3015e203c2798523050e0c5408880af08ae26cc5028583053e2964b9092b514a10f1e0118633078e26142b089788a4702bc0a988170646148c148855b0aae158cb1489a28ac714c44db95b88ab7148c0a996e9064615741c7899d157e0a1451080af2c76205c2ad8ad7290a2454424934501964f1c4fa455b850a0fcc20696fb14be5c8c06585e51251155e29180af02a658ec14896e907e6205cb6e8a19273a58a451445238aba04444e58153064625d4b7489af071e148c4d9931d1cee269cb7d89d08a47157408889cb02a602bc19189752dd226bc07586bf102e0e3c07c81e713a24cc44d343c79f5e0c5408880af08ae25d44c8899d0b0657bca29899513024df49844315862a148c1e381110a2226fc28a89cb0d7a0c8c8dd81528a470c54057832302a60a1c22f92dd14960fcc2018a9709fb203c279c7291ad50c5608883151372262c27996e902a6282c19296dd152513ce545898b050a4b741f98023002a4a541fa89e3149605dc14481ef01ba08e218ac0af062a04444ba84f313965b74b7489ae89e704444e08285004e007401180150a1e26ec4df85e101da182c48a8849019e04521e3c0af062b163c53b4111862a04441e382810646054c1c884f2878f13f453b81a108a6115c1e34513902a337a27ec4fd098e0c5428983230222148c0a9451385020c54088838f08ae3e740a98391145a28ec51c8d1f252628f472789d889fb02bc34f83150a221454057838f0e820f4c27e831d0dc20444263851304fe3ed2289c0af14be2b2455f8ad70502347c56697270fba1de43878e7886bf584c2c9877c862b0d7c18a84bd14ed131eb7680ae86bf04440d0838f015e18d40138015098e0d142ab880f0e52144c9d6841702fa0d7a289c4c70222144c0a94557871e131cb7481110aae054c19280af06524eb42ad8a6713fa28a456b931d1345156eb8c87ff0c22243c4888915115a249449889671442297c99e89f48aaf0444291c39104fe28b452183f925b9144e1c8827f09e7117c51644c7815e0c5434f849503420e3c3a780270046114400a845308aa0d9c3a084c702a6205c9d6839b02fa036445588a9119221f449587271d52478c9c084631fe63fec6be8ec4898f0c54057869f02220e3c13f84c7015e0f4c96e840314cd131e13f845f87ea4b721e9c80f2b090c56b748314878f31942c9431588a6115c18a8c650342)))) (q (q (ReplayFast.packedGroup 6 0xa8c10a832713e60a8481386bf12e20c8c16589df1da64ef44498053116a1e3c3c58297242203bc182432f85460a9482d82a1204e0094009906106d2275c1ad927702f90a5e1518fdf054a416c1509027052e0b3416590691da61964320803110de21dc4149199065e4eba1d4c2150042004c06c85ed0752277c4bb85a713ee2a544f2460f854656cc7f043d18d7e202444843a9854a0a8415183fb204e416c79d80cb130e0ea44bf836907a117b6009802101b20a9415181e524fa1584835455d81a226320f2c1e505460fa6835812d2c210b661938aa083cb07942f682a50546100c203855d21b6277a0f2c5ed054a0a8c54281e507ea100453290db13f507962f68a8503ca0e3c1d183b9077629044e78ad904fe201caaf82ab866a22e20f2c2a50546085415582d714ca0fa40f781e513420094150801306b60d74b32817d013a215c3b582d2855717b454282a505420a8c813905b20c20da4520862724ee2b641cb89ce83cb0a940f28a410c4e0e8cb3141e5842a17b41518a8505b229941fa82d71fbe0a9482d82a1204e0a0c0758973084e0a5c1b482ab06de0cbc2199061117a0b2c16683b904aa3b4c83489cf03ca01dca3e948e85b317b45428283042a03ac0848427054a008415082a300260fa430781ef03b6290406c89fb0802032c7948f4106d20dbc16c84328c5b1e0c3c3878914f5189e15282a1075e540a312c287050226d2307c2a505420a8c1f583e90fce51aa2f6c3b3054a0d742d3862687530a9415083a9070e0e143ef85d784b211122d4c493098514c61489252842b085418e85308b4f57dc15283b72c76589c1ad4531842a14c42cfc31f0a35160e48795ea8b030e8c1c245639002580a2b0c3f50802276a2aeca8507fa29122abcab913d629d456180cb1b6514c608286d72bb108565068531042a281c94285e1142914c610a8a0707ea100c5018523144d0f0e2f49284876b15c4248438d82ee0ee41ad4215878608541c689ff076a26ac1e18a23072a155c1e8c3b321310f0e191897b05420e344ff82a50042004c1e195f713a603640658f3506d23d2a1e1c3230782008415180132bee0364ad7438d87520a941509503070e0e143ef8259088a085610a8417144d08565118557042a0e345018789064a287c2ad83b51356258c48b930e876b0a9415083b52d6227fa1dac557042a0e3450183b5078639542ae8a2713a61e240ef832312f60f4443589630a62156e3fe87ae87a3032c73d43b5877e15744e9838d14063954513878914460c9450f88030aae085415087af12b622b41e883b51fba0da47f543b58aae288c1df8325143e200c10a838d1406395451387890f5e256c456855d076a156a2aec2a502ee10541ad43b5871a280c01082a10026274c1e8933b06d20bc41da8f348ab7395431390c88aaf0ecc1f9838d14060a941ae835b0aae289c1ff89d32bee189a2abd6fb1caa589a10ac2a50e1e08541f98556842b08544e9870f054a10542ab42158e1e0a9410a8a27082e155e1d9835c876b0c8c06c421583fe0ed410a870f054a589c1db8360842b0ed41c68a030e1e0a941e18a150be20d840ac821510d6258ca5a8531864a287a10ac21501a228321daca230e2628521c6c2a505465c5c4e9840907d2095c1f587dd088a0ed44d582a104c21f9c1c689ff0a46289c1db8a23129a2852088c1fb0221148e15282a3082249f2279c6d1063113263db87d30f69131e1d093ac88ef1f9c3ef84092e0e0fb222fc40b1b010cd639a818510b6228c4a781ad26fe1d6c0f1c15927e906a615986190669069637a84990cbe190c019844900a60a6c1b48a791112221c8cc88d31076232444d88771d6e526c040846311fe0cd436084c901da06a40d281e30f19116e2b58d6c88af0fb41f484558d62209a229c7610ed21fe2228d6b325e9108e2a8854b21690bfe209823c82a71cf43394111854a0a8c3d183f081f317ac3d940af8b92170c3cb8600803b005413480ff0206075c08c81d2802b29dc057801d0b1e03e4057801d098e117c0a982ff002a0444211899513262024afb8187256e25e2211c0af003a131c22f81532dd2005408888092dba286c50c95f7030e4adc4ea401dadd20bfc00a8423003a262cb6e8a0a8847117c0a982ff002a03e421185631caa268a211c0af02a658ec1f996e9002a5b7450c8e55273a28a207cc45f01f10076057845f02a6205c17f8015022220241409453122a2124498801d0a62158c37189a30cea105c3948a4726090bfe1918422848b190c23240f982a60054b7489af2dba0c8c4ba4027850a4d1a011c80928010076142807b272e4cb200ac01509e60bfa00ac027002a2afc22d8aa2802b02bc1dd801d064e04440118451002a115406e916f131d007607c801d004e02bc1dd82450222008c228801508aa042406e916f1e7a0c94a5b815281f3009c05784f301f21ca454b8ac508b62aa217fc523152503e607c852315ad03e622980af0776007417f84f301f2115440795872c26148c564971b0a1a5c8412d96290655108e22f815285ff009c00e80af077604443a78457084642dc17f969f218e11dc64842ff815e1ca417f4477822225244408d4f1fd1108e211802709e6125c18f8a928847009c00e80af077604443a7845308ae42bc855863f05fe1ca485886f30e2e250c411867f08a6) (ReplayFast.packedGroup 6 0x498c93d84c1039d18ee3b58533897649ea276c4ed0c7614ca3edd55d17d5174659b85d116651d4666285d1199513b627686030bb118ee2e587eb0fc6106c3e645d98bb2178c2e68d128c5b061ca0045db8fb62e8a2eccd0d0ba2341a2ebc5d30bd6344a299c4ed0c06145628a85e517bd145660385cd180913b629985150c0e1d4427645158c06181c28a84df0bae39d2168c05300aa0b422ebc6070c06145426f84e91ca613b47588e928b03398424f8e4c8abb003471445578de61bd47258d951c2114563fa87eb0a661ad427685151cea13a47294515809218848df851523cd13b66c484ed1ce914ce3018607242e388c72984ef1b11148e8ce846b001a187c24744778e724e541b785670dee18ec47943cd8bce13321d4c0ed269d0e863f787e10da61b3c109877a81f31ff420380f886df1ce4a57436d874211dca9883890fba175a1b5d0211ef20bc48414249876e3e72109c72b0e4618e2088c1a72865043e09c854b0a650096323803f0a924a9a00dc345068e3602009c215004a03bc00d89a10836148c4c182d70042004c06c82a31e7e009400d89a101de106c2ae8976804b085407580ef07e600840098025082e148c20d80d9021e0444406933713c9078616b80eb112a22f41e6411181de009420b85230836008400980d9021e078408888bc83c309240774111819644bc10a410f821e08540758427054a0a8415183a913be291406582d706da3ce4793825506de05fc2c08a2e821f0a0c13b89de804b006c0778025050609dc542841513f5009600d821505fa03bc0128a650222103c204832b15a227ec0f080cb150a085407580ef07e60dac08780730aae22f443582128aaf03bc1f982a12baa10cc403838f23ba2b621b5cad113f6078406580ef07e621144328213842617642ab40258036085407580ef05ae00940ef89fb082a2a141b588431092484445d83cd860a1f54719436b842a4d140678aa6804b085416b80eb06da085421382a5054209540bf80250b022902012c2a1054600940c2836b06de273c1dc902486db085416b80ef07e622544588297860a1f5c999402581de0fcc10a8427054a0a8415183cd204622c412a818506da273c1dc9058803703bc1f980250036008400985db052e0c9431692df137918b607783f3131a18b41429674931b03bc4c3c3f3133d0a5e14b821505fa03bcb08832b0812264214bc0ef131a261c20a8296930f03bc14b8409130d26369888214930f085473b89da8bb703bc1f98215131a261c4cd86bf0bb6265c088898e930f263407783f30bce4a1419289869347032c8f8499f8bce4a124cec43b0655266605282d2932b06140c3868693272194b024991842a0a8c5508a5d019e0b5c79f498f9cee260a4c5c06d1bed26262c795f0930b032c97f4981882e1f2a4bfc92104750bfe0f782fe92fb04543ea9355108525ee144926b047125e6081802892eb0a1491d497381aa035c3d84971807e50bc16d4967a96611ea4b2c7970f91258e13d94ca92b71fbc3f087788d0f4b9c53c46858d0e184c34246698cd257724a8d1a711e51c861618318802b00543904119802a04624a6c0152cd1021e00a808692870054b1f479b802a1e6a0fcc01503f124ae00a9658925300549b34921802a4d92345c0150d151a2600a8688923b0054afd4905802a57fa480c015262923fe00a921a91f700547cb48f5802a55d2473c0151c39238e00a8e1891a70054aa648ab802a4fca44fc01527fd226e00a9534913300546de4093802a024a07ac01501e9224e00a9334912300548fc4877802a48fa42ec01524f120c600a91d88fa7005491147b7802a484a071c01501c51ed600a91868f6300548c24791802a4622014c015005118e600a86388f1f1cfc699858d06b21dea3c6d02d05e23cd23b1c2651f6d1b861fe94b48d8301bcb4c46618c921982263c30d098d0fa614083e88d530e9cb2d4679901a55ba31ac66d26ed0f5e0a883d687570eacb4d46338c8234c2044c18f0111183e40694ce8bdb1044ada4101802a0bf410a81008ac310c45a244c78d5a476a1f4c5e10c150e3624d949685571bfc47a41e58cd64ab2077c2a307d203bc096860f05de0bcc79140ef81de0fd40f282ab042a15845408a9514d9079615580ef07ea261a077c2a50546079493e80ef0ac22982077c2a50546079493e80ef071a26c2155c3250bd903be2f682a50546079493e80ef100e0c9452240ef81de0a9415181e524fa260c2f682ab098e28aa077c0ef054a0a8c0f2927d071e0e5cb7d8a44898f0a9415181e524fa0a8430d8a5704fa204407784c7148a57b452942ab854a0a8c0f2927d130609f42f68395064a291415584388bdb07940778e5d052d009e40480268b4f0e5c348456183ca0a9439483bb06b90cd61ca833512250e3607782a507190ea652281df13bd0cbe35f893c81df03bc15182150042004c16b832f0752036483543a9864e0a9415181e524fa276c15282a303ca49f41d48215054a0a8c0f2927d25fa29721d4c32314890cbe15282a303ca49f410a82d713b6100452285a714c20c8c4c18a9514990a5e10a82fd065503be15282a303ca49f407789db052e29142b083c314990a5e15282a303ca49f410a832313060f441928a5c81df03bc1d4812d05460fec83540ef8752079407783f513be0ecc7ce40ef865e)) (q (ReplayFast.packedGroup 6 0x48bc12248918432099a412c82511223f1c2a78fa29123150c2a28fac904b566c7ea47fd817a099a3fcc78907fe4b823fac3a31155138e27184e10d5e1712095c12b09811fc639f85890efd1f8eaa18ec68a3b1cbc3f186fb0dfa14723f1d5c90e5d0026004898a8cd3002433444538012114a3e9c00929e91e0600496b68ea70024b45471780125af238ac0092369080e00482028e0b0024a9d46f18012241a373c0092d25198e00496428a77002429d463b8012576a30ec0092a81181e004960a8c0b0024b0346038012459a2d1c0092c2d160600491ce8aaf00246f745338012198a28ec0090dcd13ee004878089db002430e44d380121c12267c00927a913060048890829f00240a744b58012489a23ec009233d10d6004895685a3002492e42c780121f4a162c009238109c600491f484df00248d5426d80121fe2133c00904e1097e13c83f7086a4a42102c2891c06074a0b6c3bf2df504ee004898b091d00966b1872e8013002424a813a80130814012813b02da12fc1338e7d0012152c12f8dd6801313b474d8daf00121c546bf4267827600940b684bf1d4612a4730820500e636a46d68d951d2e36bc70d855511ae099c37a88c31bfa225c9ed8fee84cf08146d48d951d2e269c70d425f9082081610280250c0e12cc27d42059c9a05b601284bd0277009430384fa804b3574012849504be18142c9813b071e13b474d826d0c0655a42fc402584be05b409d838f09da3a6c30185f70bf20094a228e0709a5009612f816d02760814018838f04ce0b6c43f883b004a09bc0d0949b0ea509be3f187f10589009609d82051082180c2768e9b0bee1e9c12f816d071e1f8c3f880250aaa09bc0d082c5a4c6263c3bc426f85b621fc41d864700621ea4a4d8d031b5a3a946d142678c0613b474d85f70f4e097c0b6813b040a00c43028e570aae19148f1887f10fa20ec49187170e9e1d542ca8ea3034222c4a4d8e4484bf04ec1c7816d040a13b474d86030bee17e474b89ab03fe191412f87f51b5e501c002c0052b99097e3d384ed1d3636b47038e7d1c9a0096379802482db3a4c102816d132e0564378863b1d4600241638d7282db04ec1c784ed1d3609b412f81cf04ce11f40b642678c0a12542c989aa82db13b474d8da902760814301816d0c8e17e40ff8db9034e266cae6416d840a04ec1c78e4d1b3e13040d3816c840b375c69d813b071e09b412f8267040a05640d381cf1d161d3c6e485811d4622c43b58dcd1bc612643fe8dfc840b099c3a78d3b1b1e26441028ea311621dac8d78dcd1bc637243fe854909325602133c7f104ce3a8c458826f1b1e36b425d955084df04ec1c78cf284cf04ec1c7826d0c0a097c10281cf0b29081633a815900121bc46b2413b9bbe0b141378d5d027608141638ea2840b14cc018874f0eea3a8c2d1849d269504ee6ae8031058a09bc13382051d4636e42d18825038e498c4d8813a840b1dd425a82051b3d099e168815909da3a6c12f82670c0617dc2fc841b04710b466ae826f058a147475185a309da3a6c267860505a21bc44bb8db9135e164c2ca89b1892a1d3c9a549af9b9212742768e9b0c0a180c2ca85f70e9e1dbc3d395bb1bc51bc627687151d350b4675182d1058a09bc30381a1038e25dc6dc8581291e21fc41d808300fa125408485188b03372431f849d207a374c6d48d951bc6269c6e1451d89761bc2163c64705a212748f681090b010b1613782c5135635546eb8607058e14742c08ea30dda146a2c0c6470c0e168ca47887b1046527c28d451d8c0e39342c084b11d46146ca4786410db621ec41194c4858f0b146aa8dd702120b1c7268581096256c475142c7858a04244d58d551bae181430384590c8e55146f8929d058e130a162c9ab1aaa375c28e82c51d45147630385a305a2523c32091ed10f6042441186810db614724d5cd550c0a181c24a89ab1b6a3a8a4d5c495058926466e98dad1b1d1d4e6fc8e570c8e1ea2378c6ed0ea50b16303946484df09bc136825f04ce26440ac81cf058a125437842c584be09b44c88159039e09bc13382c50de3303c71842c584be09b44c88159039e09bc30282670c0638c42578e27058a130471e92630e9e1bc2162c1591d460b1426949919b8a3514018826f04da181412f82671b3638c44d585910b2a12540d089b11c4e26bc71e816d116238aca4d883510f60b6a0b6cea302da2644a4749b19b3613b474d91af099e00246b749af9b5a38bc24a90369357366c6d68e2f00621d3c4d5876b116246bc71e8e2b1c4e1bcc24c959c935700c42768e9b1d4600242d18d6f2696133c24e8e26934f190c7c6498f8fc618143f8898f0ef526863478638931f1a7c2c946f19bfa1bc437985391c5d0b1612f826d039e0b142d18da90c0a00f431f89a11aa235542a585930b2a12544c749a1807a097c13681cf0b461814168849d134216543a79241125a20ec464808312ba069c2a58e2e934309bc136825f04ce38c473e961b2a6d266e09c8e84896b18143ba84b50b21265e276847d1d3526464ac898c931f1d3c9c58464931b00c472d498386d229e24bbc977007a00cc69c49779b3e00bc6a447f584de09b412f82670fe922c63028607095658c23fec6f30dea1ff46e948959c4a51023fecd951b851fd67188d55034e36ba3f5c03b26951306136825f0ed6) (q (ReplayFast.packedGroup 6 0x10045f043e587ca05441a24cdd8f4653a2639c5eb17f5239665e8cd318e633744728c3a9a934d241534d4584de05f2608d2df198122be19d88ae8a2b304428a4d3b8c0a1cba69cc03d1e1934de3a3867295031d1c5404d33a0f255fc7b54cf399e63b22695c031280528f62a88a3c956b08c455a4c1b8b9a306a68fc06d0326124a5f3cbe71fb933ce6798ed48f1b1e347ee4d13807e2e2255ac34d1569341e835938d05e60bd47f04d0393361072088c61f0c561cba017c02f022133ce1778ee299d73bb478585491df5337e0fd85f899ab537c83d4cafa0ca0bbc84c4be7a05a0bbc8194bdd8f6200a413781d297371ac4173493f97362f9c5ee83fd17ed016649f8058994f1ac413649a7a1ba269c80b4ca185ea3d5264fcca1131632d2648c2e5146e1c12647c2e90c42466a644d0d11dc612748714c87a1320bcc8324c838b3656b263dcf0122a2405cad8911e98870b9c172862123a130966788bf90bd64a146584c1d95722e0c215866917060f6c09d40e1aad2038260bc28f15a249fa5f3c3f508062f9a607ccab192a0ff46654b9b8802101c1fd8c9c97070b9c17286292a452dae5b58cbd07fa324a5b5c40307ea329a5aecb5d17362dac1c98b82980f1814269836297bf1cfc0cf4b7399d630f465893c5193d2d76a608391072e31ea5a9cb85199251846614b45899a3302599c69119612c36a44898f2b322e124c7c98f29052c2e1dc836095b7007c1724ad98aee09b256bc6b50c712b5612e826b039d1d76401875c8f3b190c32390208c7719243dd863a87e30fc43ce8a6495a702dc2864ad182f2227a566c4e922592b2e39f8a7c95931fbc3f0877a958f1d2c3fa4ac18f3a1e844a64a898f2e1072528c42b04da09c454441238fce2b02049c11b0246010404980d514a128ce5198704958b27548eb4ac3a5421de43a082bc925303544944ab98d622ae2560c6b514a52afe3d1936a81c318740704a37802e28da55dc21f0c3a1f4c00680dc95730f741734ab78c0e494255ac3f108392ace20d80de9563187c3014aaf87822872556c00909212aae145823a95531ef43cb958924692a9e168860294b31ef452c4aa5a922096ca7586290c052a8e1d382130ef12a862c581d0953f088c91a4a9d9e02441424e915095371d041d383d29533203c2d1452f81a214ba44ac64711292a5e54b8ff90aa63ffa54bc5510aaa407251eca3d22b52a4e66a85cf19812a3e2a88824951720942aa925895131e7431c47438e861d1c31c4a87964e3a045914a858b36584c2c94a039406339a540c4850ce529fe58f8b3d07262c3253dcb09164a48f45714a778b9a178c6704a7585022b8a539c5e3251129b600a895a94cf527435a4a658f4218e2069c0a901a528065008f0094c33f5c7d5849d1d81297e3038a5d829e494252cc7c304d9263e4c78a5894b755647dd4a59872a31a252bccd7175e0e446444a558aaa154c880448f8cd2123a529c7490e8a18e2528c7b104cd293e2b8929c949b18c41a24a4b8d5e09b2522c8db0ef9290e4918d3694835aac8824a3f9dda56c48764a3d8aaa154c8854a3ba02a3fdc24b900094733b1c80a849d1fed28de00f819e946b15d42cc4a3387b6099a3b2c7650ee609b2517c407172126460368990945b02e40834a2b97e60fec64c4a29851208e2513cc2507222d9a511c501242928869fc92711dda125c7794835906a426250fc8150426287648e8778943703440678af49433032c5f44a15836a07041334a119eda3acc7ad4a0f82e603d2506cb1307fa2c9a505c67301c5282631a85750985281e4fb87e707a5115e05a845705c928168d993e2940731cc1ca8b909403069c7e649ff816653fa4fec56f13f520d641a90e293f702bc2fc49f9907a00024fbc729101e1f224fac26304b608f24f9c7e70fba1de24edc9f313b62fa24f9c4030802300a4f8c22d0442099a4f7c5750cde0e0c0cf858f0e9927b627d846f0bed27ae4f584030802305a4f5ccdb080e2fba23ec0b508fa4c024f4cbff080232e24f3c04923cd11f605a847d044a01ac26049e58aaa21024f1c28911e1278632b894693bf247416349dd8a1a146a4edc4071979251e31f894693b3187c15e49d780a61964a6448958aa222524eac1b90392099a4e9cc2f16ba0e5c62149d18c3a03724e7c69b102a48dc86182d10579272e490826682530524014411d8252047413349c59e4619047bb49c196162cb41c98b18937f07e42e249bd853e0b1a4ddc14d033d26e66478b73249526de6688391190d26ce3228d3093631fcc3f2877a8b0302fc05d8580935f400c7b082f120e116f62de876293570f9c17545c78f36171a176c3e705d9269e17a8f6e933707dc0f98028932f1864388867e932315f49c1471d808e06c40de861d0e3a036c10c84b4931f0e441cb8c828aaf155ca96498b87ea4b7a4bbc25b2631255e216819104cd24666c08bda90e313643cf962d0a191ece1d2956886db0cec204836c8e3b004c30e80471126036a37ac101063109d6184968c848b01ac03382668403127442040598c8600e437a844b026e15548e689a7048a230c4638275241e080444b89231fde0ce438e81850f121fec3d99525124a592c02c8870906b3e7c77190d5120e20d443d86331fe1241e02a849b034e00bc04148b1a4ee3d4c29e48ab8c864ac2122c5551232) (ReplayFast.packedGroup 6 0x152489f4e059dfa3b9c2a28eee984b38142a78c249c0b38148834fa19a1a33041fc8ca89f2b1f7c7ca4dbd8bc236f22e1c1f10b853e5e746851a9f2b1f9c3f787429f1b153c2a190109f03237c27b4861884e21827b8c4eb20111fce3f387ef0fe61d0a612c54521ed246648c943e97f32fe461243eb867622bc3f383ea9edb1abc9034f6b81be05ec11289d08fa708b411087d29ecb48b47764f6387f24b7a7adcfd925163f0c2a48fa89e831024b1d49ab817a26aa79fc79b0b912f865f0951317d533766c093752366337279ec2e72d1a0b94318801f29d133760fd963d06823372600cbd5072630024d1c28513453cee41289ea8eb3201490f88050eb104ee284813a9e73038c3e44cef8012099c09d80ff005131d663a8cb1072633ba5aac41d069a2afa5a3c17712f52ca605c87fc945f06d450dc61d260121b650d8b28891b12345aa8b46891b1004517402f8eaa18f4017448b89161234314886c9917322c1c88cd89e5315b43c046c78d8e13ea536c50504cd1b263dd84528d8f0c9c00986c70d9229b250cca1916313c9e20192b2990b332c642839117513c7e3488cca973b32f45ce839118f92d562018b549d6358f42fb4ca78e7a3ac25e9c19b17a52b4e0588ad297eb1ffc5014bd38206559a4a8c9511d6d2cb6a1a8ca71b2d2b96596839715c915862b08bd3168e0e545fa4f118bce36b25caccf7172a0e5c65a40bb81761392787c6ed05a5030e13480c29e1b429c7aa84ef21813be606780d125be2bca64ad2df18620b5c64a4edd863e5a3258bce1325a64c3a506ca0d08062c9c1fa8b169db31f9c3394ed5a14e430427490b29da70a1413d8adc9da31e246d74b8197022e441fe8b769b2b36541b240db8c3a036a765c35d294a0d92763c00d09213aee03d8272980b56440ea4afb980a03440678afa980b30140658b308af715ec52e4e0bac1e382a68fcd1f09852066148881908893ace4c8850c9cf70a8c73d4eb18fce1cec56b444188822ae41364eaf84b64aa2556c66515593296652898b19753ab695f81d485c70b8c18c4ea58dae1f4408295d69d4703ac92445bd8b7a099a74dc5330c71382e7a9848b1c1619b41c54e97840e216444480cf24313a4eb4693e29d1b1b5c7464cd599aa405a6bdd1511af63c02746c10506313a2e3f18df524023ba2080c2e102012e0620183f517013a1613686690e993a0600696229cfb294c1c34e7b9cf6084a4f3c12d13cd39ee35686b10589321e6438f54828b5424a948147028a04749804caf995e3faa650d09919423faa73ac441087e2ae4a38921d22ea09b41c18a328e3f05441a24719825a479a30ac71f0c2a1c62737c8bb12621b7a734c4752c313986186953c927724ec36f4e5f8e7e357a72dc8bf086d395e40b8d4a9ca70a4c40b8444983717942f18c1a9c9b054c1094e4b85ea3dda5fcccf1196210145fc4d918a8e432a69ec6410cb234f2080c10109e5282e6c88a0a9c5719148ae40879496021c2418e2a9c8b33044c58ca885f3034417c4df784c237da721c22f0446099a71ec1f90b9138ee115821f04cd2f8eaef834482471fbc0914a8f805205460a6815094572f8c5154a8b9502038a412ca8b104a154c5474e318fe61f943bc4e2f9132143252dca5b1e2d38ae52584de8ea7390c318967c8b7b16f43a94e2994961392713c80f0ef1389600a85fa9ae7204c6b94a4b8d56292a01bc03f006d388e3eb93388f97203c3e54e1f867655b270ec3e1297e0d1270dd1031f9615548a94c038bca178c6014d39807234e201bc03700763c4270cc40f0529384628b850d1c0f05a4b1e948a9c0b150c89e425d84ba08e26fec37d06c11d161c387450e5d37e678980351e3d37de12c823893df01ac4f7447da92211f24cbc63d132d04ae01891e2823f047c095498588022612017c54d005d1e3e1de878e803b096c00e492b81de24aa6f8c27f2bd92a9633691a086270c4c55245d78bd2175a390c6d70e410bee20382fa9bdf155470f48e38e96238a438c6cf10e11ece0c887b29bcf201493943e58e120f9231ac06d0c69378e2d7862109ca007c311853e9bbf026c04880a1002600a2168c2a905a135e622694e485370a6c6bc4dd78a9a50ca69fc4011a7d375614492328fd719643f54dd39992332c3898cc09b9f440488385531f492b5e193801315ad0f5e1b083d706c9366e3808d9a9b9b332c2f58bea9b9320143ff8ce69b8b13c4abc860c951f151c54790fe9203545c4804b75872e0e4c5ba49b193be00544d8415182a2099a07ac0ef01e9370e40a877892cb1f3c4b285f895af217456b4dbd8bc6332a6dcc281170936be2f38dae8d131a246d24db59d6a13ac77a4a8ba4b22a2c94688249b674f746d94753829e1d4a6d9d64f0bc617946064bf78bce17a45fb4daf8ffe4984a784dad8ffe555c3064da98bce178466d4da39b1245ca3a1c74304d9337e40884110f3236943e6834b19be358a6cfc8110f99366e37f81569b2b0d8420883449b1f02fc2704d8981aa035c0144929833624a2507c0ef141e0d926bfc7991b4935ce3cb826c9adf1fa43e64d6b82e605ec0144d6582f205c40144d5d81e64eda681c9211a053556088945a9aa31b1c364821312b50b466a982d0953f485454f4d4f8b6a17da689d04b2296404c6899100941f05ec50740c384c2030c3da4be187ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e403f841d06b210ac0e7926b186e3aa40c990530e9e1dac39381f9aa9e21544b789ae80ff0d643948c3680fb0ee4090807d0b1e129425d84af092a0684084839f02f234a415082a91aa6285403f96830bf207e402787272b5e553c42a96550bf61d544a291ed1e4901fe0d0954f10aa59544d7803300fd0e7e1dc831d00fa144414792812b9e063c0c6858b095e34a40268b0b05420af447a853d0c5218ac26f8d9520ba0d1203ec8390772107c44291af0cea16343a781a11a0e56bc42a83f3232201f44d78d8f073e526a03ec67523220684084941d009e01f2442c41f077216343a781a102120b4c6b685fbaa9e21544d78fd51f0232dc6be441f907206d418e832302420ee414783270c5e164447282c32d0a3d4c0bc841f29523b2c13381f7113e327ca1d441fa35e06d414783f3069a17eca1d8ad102b20684ad78855135e363cb2a805513f225c450a8de11b82107c0d28d528bf70c9cb2f96850cca18e42c8856b0bf628543f2842b0fda10743e388850b9217e22fdc3272cbe56ac2c8857107e609946528a5916aa17ea652c1db0b2246bc0ac828f25be329456880bf246a2fac6609287199132961938c9f8912145a472c591077220e44728d0693f3076c0fb8c9f194a4a1c96f8be891cb157c18e81a102120d3416986c12a9e21544d78fd513f250b241cc3b906ca0ee41478c370e9e073c0c9818f063a0c8c0d083f311ca507475481092b5e21544d7805500fb01f41cfc83911524b7c1cf48e5851e30dc1f981cf0326063c0bf8ad524d6573c82982d316162b0c301853d101e187c20e905d0bf6239427c846b104a3f7a82ec601273523967ea88e480ff3e0424d80552b6201fc80d9021106620f440f88cb285a157c2c884af2caa153c232505ba46a3042811c7f30b0d3576177906e996f49340004cb38c060b4a633d68d053e104428682e70c524c5a472d2df18ce23946598c2f196e2fa42128d5c9b1f2154b2a8499135d347e68f902305a516de2db8d8e9fbf5954aa78855135e3f7c4ae50599eee443c277915695632ac41694fd5aa9e215424d89ae8d4318ac31186a11fa9414e556904b9ada0b4a526c3d5149a53327c0c6410c7a40824fcc9f911a917069cd924305d61e7c2e04e2b8d7e258a6f8ce2b23c5305613381511be12fc67c0891088c3305423047db8fb617a45f84a75850e29d281ec26902ae25e281bc2e71a0d3f8e2778f229db31ffc3084ddb899a2c6a6dec7c91db23ce202cd0211e46400c7f18f831bb601626d4c0df045a274260dcda91b7a33023a8c7510bce306a19ac4cd19962e1466487ff05020cd253ac28514e90cd6266896918d20cd45c250318dae146a815c0b1020d2e1e20392888e9305dc30046638e92198a5b7cb6f170d40a62a390a0a04f17ac2f48b36a04b2bdc2f38afe8ff70b4415e4377830a0dda3d6c7fb0f59408e33884c298371d442e78ce08baf175c60d4b3f837e011c0d9817701b5174659f85d09dfb09b4339879a967f179c2e78b3e9b8724746e14ee79dfa3b9a7d2d6a306c9387609c85470d4d2fc62e78bf09a431a7c3be4c6b8b9e179c6904aa38c4e2a8a2abc5570ab926de63589b6828f051cb1a4df1817a38726c5c3971be134de205934c8da71b4c69b4d73885235ca171c8012c0103f607e82e28627098c1894721820a1c8218bc6ad062d34662e5923482530a9409442d985b2004a548c013064e2a4255ec013064e2af223bc18b08ed27f613089fc90d309dc43449678896259a54fc21f153d18ee3e0863a955f205c5574aa38e822a8a504c19b14111476324851c95670c9c5594a939f4a2a4a60dcc1b1b1521d635c86bb10e91856491861497572eac2d38d188b8f171c311925680e3129c0384c6b872e31aa513ca2718713b4e7698610a02b504c2c35013856e0c62808d25f04d24f2a694c4bd1a51402615f8e8d0655401e730826c8afb15f4133500598e2037c9af83449fff0efc2984ffb8a7220924b6c96d049a5c52769c2811da53fe615a832a862f0c5ca754ff58a3612043e84fef856a3d4a7f4c4bd05a53f962a4957c9fc31a446714bbf8b9e2efa7efd68111851fce3ef87f29fb3146c783c4a70a19306614294f2982b17a42e78c1897b32f6460a839317dd38167028f069fab0af41694fd1a9f20b4a7e7c2c31ea5347e68f81d69d5b12cc7564fcb89620b4a7e3c68f05760b4a7e1d4250afd3ef67de851e9f83127c2578e368b8f36840f885c69f7b127c4ee4fbba1a643327c6c227043612d2781cf8d2cc23ffc31e8ffa8b7b15bc2b685bc9def02a414d443d887a206a67ac047077205f2034c0b900d2041a5fecf030a923bda5dec17b0f220872545c7d722ed1d6e54587428bbb20143ad45d5977a175467a85dd17f517562ea85ef17f92b663038ad89d7300cc01e8eb89f730ee46ba4fb7a81632626e6cbf71b99171e92b8da10c56171a7d9d6710a353ebe131825b047125e607f89789f5b054437844478fbe111a69bc4871a6d29b66d38a6c9ee3071c514421d845208741334ad9a4ca16c456c8fa69e4b3dc47924fa98d222faa7d2c5e10b9a3312383c7970e0d3e36b3086450c824442545c7e915153bbe7778f8d1f493e9e30392569dc33b84867849d21bd3bf68a38efc984b3094b704fa59fea3ffa77ed0fb0a8a4442777d01d2c123fe2773d1592212) (ReplayFast.packedGroup 6 0x4b41b181310242341c60a8df72d1a269c0cd84af051e15bc4fe839f0f9e3cea147c9a700fa1652135c75d23da4e020cdc637134d017625795ac80b304b4098831d02420afc191838f07760d1c28b8ea900fa042438185110986016402e829f14b216542af8a0914660aca02ec4c3009a3aa403e81090c024f5c72185950bee157c2b7819b05662ae49f6405987e61c0c2618ea900fa042402e80590836165441a855f104a0acc2b78a3280bb28847819235236659544d7954f10aa0a3c02e954516fa2a5c7c140599e3e288408485a904d6178c42080588e07042463d863780fa166a28bc5170c5f042463d45a982121fda28bc07d071b12bc2cd42b3935e553c1c68854851f26bcaa788552b623f72135d10f147e3ff20ebc73f1acd046e32b865f209903863e390491415027e28885a8813b196415940938aee19b4381874c811307946de407d83ae027403e808904d60ee492d408980fa05dc384807d0a2e035406b809f011203bc04988fa813f1c2404e81d48113145c03e821f0112046c4ea408980fa145c3848089013e035406b832711f60a94317876b06c1027e28b807d013e1c2407080ef046218dc0ea40e18e12027c03e851701ae0a3c07046378e12027c03e851701ae0a3c31b80ef01c325cc07046378112163c28b809f0e1201f406a80d7046223ec1528637083658dc5854709859a0222350c89303a5145e03e817701120b34147809d063a01f419395cb12ee0754935888b12f62aac0c68193097616443b8876b27ae106c58588f5068a50fc37887090a06132a044c09d025a01f40bb808887e3113c75840f5846a03d410e408987e24dcc1f8807d011223fa002c0051a550226350828f063a0224a2f82d30c3e17ea044c6a12b1a0a3c044832700fa49ac5558517039e063c0c6897707e2163444f87c50bee1c8c395889920a60134af48028913f1a84ac68089064e01f49358aab0a2e0a3c0e7818f12ee0fc42c6895b13e626c420d85f70996136c026889e93631b9c52e850d0c564c5a47fc3c512f51a861e283f181120a3c1dc8c3683cb1f843f487c8811301f40bb80890b1e4dca044c07d02ee02220ebc17700f902261dc831d064604840968511051e01f4193965724d6222c4bd8aab1a5217ec0f2861f0cde296440d8d3b0bee11bc47a407fa9d65a9c382407d80fe01f4748407f825e04b403e83b903aa2ac4a31828f2412215c03f84a720a501fe1dc807f00fa327c0ea407f80fe01f44d3407f864e0a3c1dc807d156201fc191831d011207541a683f302f219d40eb81912412215c7578517054623fc35083f127d22ab21f8c68d0d2a2b24286968d09ba0fc44d8841c955b4e8c55646a1a4ae368435084db15921432151c2a32b5901fe55883b900fa0754288869f00fe327e1ac89a680ff01f4191828f063a075c0c8920910ae01fc1ae853d1a0e5a34652407f80fa0754191828f063a075c0c8818d2412215c7578327193e5a3403f8ca5815e14542fc9235184a27e4860407f9b4201fc442881a993f01f4ad64ab180fa0ee4147920910ae2ac48298ab1077201f40ea8179051e0b4c15088ff01120c740eb81912a723abc19385170a1a136c28a85f922992ac61dc807d051e0c740ea817903ae064442b85111a3e0a3c5589194991b19a4248476381de193c79c475d9b6a3bb22dfc7c308790bb693a875c817f140c05f85bf0ec502f605e87630d620bb229bc537015d31f629e836080fb027403e4c778eaa408260bd07523a92fee257932880fb04b403e4b5583f6490a56ac7bf0f721d8a568ccdb191a0e4c6934aad996a31dc5fd8ccf19ed27e663f8d0b072633024b8ccb518ee0e4c67b496f9a0232f41c98c7c8f3b52541b241d98f3a07624b5cd59238925162a88d9091eb573c0e78361031a3eb4a9083448fef3c1480d91212b62455a1f3d505258a22620fbc64d048501f60fb84bb00fa0484147832711ea25142c6831d2d1a0f9c3fb842b05ca005ca0e93e087cf06d450a8705017a0f9c7308714928b0c9cb2f831d05ce0ba421580bd142923d60fb84bb00fa0a8c09083b9051e0c9c0e7926b15aa30dc0c98aad0ed6510c28b804d11f603043e8850d042e4872472d0a508463e62442c7c3259120e66c182e8906b56f460847fda5be32e21f0d2df197907de03e831d2d1a04841dc828f064e0b4ca4881f70b1a163c6b685170a1a55ac3fe8e6083ef0ee4090807d06460c741698327051e20e4a4883e1092a12bc28884a50b1647ac15581f70222206c2fd8d3b036a2854310951f0e0907de39382d329225a34151828f0342042441a81b5142a1c140fb81fb0bf248d460b804f110920d6169968d051e573c9359471015e14542fc84111ee620d417a901a87c3524461b8591036a28543828a3307c207dc3608e611c2122164428df523da3bb2442cec912d63ff241cc28f292220e40da8a150e0a28cc1f0835c9073573c10b94708bf70aa46a995cf24d6180a2dfc5bf09c9137e42a9655093a553a20fcf532bea16421cfc82520b501fe52e9521156d01f603e807f06b2341a03fc07f0b1601f4090828f07722b541559281031a49acae7858f0976144418e839f083e0444659441fa4d60a3cae78725248e0d141ad439f831e49ac2c784af1a52013415082bd11ea18a408884df0f8a46e203fc3b900fa0c8c683828f0342)) (q (ReplayFast.packedGroup 6 0x3f636880fc81b3011c06c8891844a02b44484c19850e554c03e8c1888ef11dc9fd4ead895e3ab2794cf29156d3cf65cd8f3c888310a42204a1b815a286a768c3fd1da13ce60778f38a07b382c71b47f58e821fd26a8c69b07763542803c28126853af659482e893431a5c4d045458a8a3af24f5c3f3048227aa7f4c805101a32ea7f0cc491a12343473b8ca89fbf5044a6c4fc3a46e51a435a4fbf86c2085ca1f4fb3894a3e062808e9c9e770c9c2ae4e3f8082587a467c055119e50b25dfc6cb09d911e6a7184790a1a1f9cb1746ad8d5a1d0a561c26304b608ea55ad08105de407a4bfd10b1e0a12648904979a53a0e1a3f2c19907091e2e40a8ac28bb7176c2f38bbe8edb08cc3e740ada9a2354c15480ad059a09961678f0e815b0c9c3c582651aa60aa406282d30eda529c056862328a91db63b6835c84cb50d43b687ed0fca09942148ab525061f1a3c5d4350db61db41658e9106a6390495d8e511bba0b6ca568f811aa6196443d88230d021274679476d825a50e41ab8e911aa60aa47f48d530552011c748835705a607140928e3e88cf399c73f8ea084171e2c198938e82d7082c2a8803d02d648bc23341b7851201f40098099011e06dc721897e82df05bc0bb840f077a0d920b7c97902ee05bc3b682cf03a925e6144817702de0f140ea92372bbe4f5c03e8da08a334a1458f416f80fa163c0098f3b02de07bc2158a1502ea25e428c4f3b878a0a2421581ef0b1e3a7479d89d501fe477c9eb4f3b8b1e01f428f8f0f0b1e3a7403e851f0d960a2479d88150e7a27b4ae84f9986563e5618482d29e770c7c2fd4f25aa9e26bc24b96549e3f09841328a328afb15f41364d3382a21c7c699837d0c39111609c88ce85270a4c2224ec7a0660bd479a4a8f854a52340608a8e9d671784adc495f92be305a529cd4114a534be31c887701f92a5e3f787e70fbe00340088a96946f28dc59446f38de634ba344c0ef0e521a22758c80f12c93a7e39483bb1c4d3a6e4a689f29d0f08cc0a2ca2f028939661b2835d008e20fc119807d2b2527461348f6b13a2010497b47d38aba1f4c06f457f9f2a15fa708c25b04d2074a5c3c5eb170d0b7e00f800f05be1bd230ad1cd0c2a231a061c0c302460e2a455c5551155381e3608d6c800318cc0d3800092b31924a5e400192b200026dec4a52c1d36e6195843b05a536d624f93289b4301048f34a2f838228ba6cac4a52d1d36463a08e269adf08c44a94a2f80fa28ba6b3d1c3000504ee115813b1c75357628084c29ab33ecc28f4d3981de203c34686951e7134ce01482b9068934ae0b78e9e9a4f1afc7004a478fbe291a12ec26504b9347e3df87b90c0a3a6a680c41b1135336e66d8ace99ef1e649f84ceb88d6467430f8ec699b74da46ae939905de13a48394ccf865632f618782d2993f1f1c64f8ca4996f26c42334cb3857e054a652c9f30f8d327e3ca8793129924a6077892922e531ee1958c1d87825bea60ac2691d652f7e02181d296fb0bc48364b0b9d020f5a564c23b06a608fa558c28523012ab60bd804c954f3a941954a71859a29c254cc07d0a3d2a5e2d18bde94e30b0c7874a3f87d643ac16a82a90601282e5608aa28d271a4c54c4a0987e6281a349c7930f2a253454d41dd84fa01ec40383970d2607724fec17304d926ee9d59006936300dc69c49919f7e39621cdc8a9073525ce1438db891ff39cc6c348fb9ea62c3247ac7f722c1227e3f08d6e910b507482547f78fee441241ad18b02251fde2778f6e829f053cb3f470d8ae611a208dc11b2a9244722c2c4870b091c263e8850d04c6096c1349667154d1c0e131903c8d5b1b4c3cd46698b3654742ca45bfa34a134412045a9a0663a5c868457b8b36269a1f8c5730b310cd616a8d06851f02049268d7c80b30eec02c426b8fbe1c3202cc2cd00b105ce35882e880b30ecc02c834906a604b403e8327057e048418e813102e605ec6838e0702fa08741f882e7243a2e6c3108631232a0cd4adf857b092a0e7c7818109051e1d7471a826a851f3c0c0848e4519d616a4147457b9f72269a19ac81b099615ec136417da2e649143824173863a01641a9812d069201f40be87cf2a5205ca0bec059024204c4137831d06a604b41d9834907460e3c03e817d0c02012c6838e07246a36cc19a41739a0e0b94b1e85f881eb0a2c11f817302f603d22d4ce352441016616680588a771f64743452f88ae07bca18446980da067a147d03b1ffa5514776409f8a2a34ca02cc121063a04b40988059013e0a3a1cfc4a5134d0a3e03e8d0707460d8c60a806d137615cc4d3409f877601641478131025a0c74090832308d2127c25283f3064e56b4b468a33013e09842df8885073e15e429d4469894a0c9c40d95ad013f127c2528511064e2ae4519866900da18d404f826d0af21ab47e1428f87760164098812d063a0484191828f07460fcc1c7807d0836104414f87030a0211a45198c431922319c2bc8a7127c63042234c07d2aa60fcc193954f2b5a16642b8856b14b211a434885a91fc22fcc2978cc68e0701f45c18c82851f0c8c02c8131025a0c74090828e8c6f1664ad6428f864e206c03e828f0a0e320c55c8a33132209b22d4c5170cfa59b46174517acda30e2147c3271036307431b95ac80b30eec02c419b9bee1c146fb84ce80b3016418e83230746) (q (ReplayFast.packedGroup 6 0x35160568d44946f02b451b495f815a257a562c0ad158906de05681b69a6702b46994581815a16026adc0ad1f1905160568144827702b409d47d3815a1f4a594c0ad1651274605689d0957702b455d4d1f815a347a2bfc0ad0afd354e0568e74937702b44dd4929815a24a20bec0ad02f9066e056819a81eb02b407a4c8d815a32320a7c0ad029d1c260568708967f02b459f407f815a01fa648c0ad192134ee0568efc8b7b02b42de40db815a036a5dec0ad177933be0568fa695b302b456c421d815a0872645c0ad1f59301e0568f288eb702b43ad4a6d815a29b2364c0ad0d9127c605689f097e302b46774bdd815a3a1255bc0ad156d2f560568e7a976302b47144151815a0542043c0ad010d29760568a5c975b02b471d49bd815a26f2525c0ad14951d0e0568742946702b45194b93815a34ea5b8c0ad180d2d260568bdc94b302b452c463b815a18ea50ac0ad1429275605689d4891f02b42474765815a1d924efc0ad13bd273e05689ce848b02b41224557815a155a08ec0ad02391476056851c801302b40044453815a114a3c0c0ad0f011c560568714840702b41014705815a1c12378c0ad0de11b9e05686e68c3b02b430e4607815a181a302c0ad0c09180e0568602960702b46f54ad5815a3582478c0ad11e113b605684ec89a702b426944b5815a12d221ac0ad08690b1e05682c68f6f02b43db42c5815a0b12137c0ad04dd09b6056826c84cf02b41334a5f815a297a514c0ad043235ac112800893fb03b47ef498987262f524a5d10b1bea406a426c551109914ee134953e878f2c0c0658bc8876309f49974379832257d494c83c713fa430cafa82bb015a14ec2c68741076227f44c495f514520de43b5881500fa004c4a5872b10ba06445518a4b15aa2d225b7c28911d12d266b68a6495ab096c4744a658a1a3a72514c741076227f494c83510a2527f6afa807d1ff114ee94c834f0e8257d41d8807d0a263fe2050d2e50cfa14ea02cc0ad014201624f1c7250e5a18e24ebc0ad16522f724e5c0ad0512272a4dbc0ad03aa025c5ee448b8a02122a155c0ad0ad60aaa47fc289125521b6a3c91c9253921362a78fda905f140c74e4769815a0162379c0ef0e8243acb75953105761cac3918a648d9b0f8c5cd469d90da01f45a480d11725165e7bc90e505ea408225fc0ad1d79073e04681ce893303342f48bf10c15119e80c8fe680e312fc038442b885635c45b88393109910ae6458bb0862f02b418b89fc84bb1b3481840ad9aa60aa4215825d05a641ac056442f90fa248c379442da70a37a212ece9104ba3ee2215c0ad04ba510a214c9b716de2eb212ec0ad095e3a420e6c7350bb9043e0468097005102b605681cd1d4102b605682cb0ed2356a056ce39015a043c03e84991ca25084215842f1bba0974739948b05e2382212ec0390db6354c5c48e91092e07146db8e67264a15542a88ea7010a3a62087ce51039a02b46a982a905a610b4214846713ae23fc72880ad0072354c0e684671d2218fc12e8359069e36346e083690d3a043c6e58497105e29e2087ce51095a043c2cb469d84ba0d3c6e083591b1a3a446a986591ca21d3c3f68495092e372c2c9810f8abe15ac6e883370dee1a7408749d79ca2073405680391aa6196415482d308ce3a4431f8df5054e125443d88230b361d3c33f812f0db6508247fce311619119e7398ddd1d223ecc25e859b0e9e119a3f6c63f277d1da605681cd1b8e354c0298e51006601cc12e82a91d4212743b48109010220f446582d306a60d548f68d8d115637823b4ce51039a371c12e8ea10ed201cc6a982a9085e36e23b4cd53093a00cc36d896b019e275a24cc1cd2945122609782d284bb38b412e8ddc815b02b46c34165826e059212ec2f51c8107366ee9439021229c416781cd1ca2354c215842f1b0e0bc46ad8e0929160b9417388ff002e4d4c24a84992cbe3a44733876b283e4c947418ea6839b0314056c0ad03990216b2084a51f663a742838509010a5a5c2c885931ada2b543b4876f209a3c3c4f6945b038a27543148e51085e07340628e7304ba0b9c244425d88520fcc12e8be0891310bc2148c951c1102162528e9d0a12141c7d996410ad615cc2b8848715aa27ec042859b0ed61224721845301de1ee42fb900b1e7d12263f695a9099502167d9856b094a3a74283857115aa27ec24485092c8201f428f89e30fda51ec26587c514523c3c1ab80851ee128a603e9621010a28a256acad509a141b63dc87bf05a114ce299877ea0d712dc7484d7d8eaa35f2834cf8305de3e3a272c63109c941962809206a0c711944628823118e248c38d8619248125ae24e8b88827304e44b54da990125c5252acdcf14aa15448a7428f8936015414749ff93fe04746d4419b9f5e066a830d16f0eba069c52d505f98d6176282ecc7906da328a82dd68d0e0a2e6c90e8c1504d9378e1dd877c8f9b038c3e644ff89fe4d84a7d47539bc6465400780110ea5414e2fa8bda9a5f1ba428f47f58c4e1fd2010c0211a5d3c7e1318f1e945f02b45174e87815a3a1a826c58f1531412631f95649ed702b47b542f9880e0be2635c5e118d51c76056871c823f02b408f44c1815a1302803c17325f534ae2f19006831b06346954a71859e29c260ac7ef18291d1e20692288b0b1d1c2c249b188b226c2368c0ff2bd1) (ReplayFast.packedGroup 6 0x1ee41a5826d2df60cac418823905121fcc683872906965bec19588311b7e0c244cc8bdd8e96294e2ca89a693331c041a28011003e006417586290e9a3fd4b2f89988fe71ca41a88faf0e021ee413682a526be54641708dbf0fe62f744ee48318e020d2c3dc87e1054a31c42ae8a53200a0d1441882e10082347c7ca4a53854a294c1bf838101fa27c4185810509c2048a11cc34b2df60cac3f0835104723ebc9eb913103da322c9e58dbf0a3e377c7ec8f948fc31c043f08c23042a0cac1a58d4a98470c9c009885c90ef0024b52421585fa085443b430d861a487234dd2670f4a1a6a60ed6890dcd177620d836484770a2411d8e0304c61772601c80f193d2fc63cc94ec97c701849d249cb8322272a3b6c2310ed929562848266909b373c52a884d1f911e2e18f878a884b062c2128913121e23f441694ef06dd2f7e4c2824d1a7d2f3e6018c7319f12d8e39395152d422314411868521c51ebe3d7914c8dcb0c9c05a855d23be3e4c78744d3975a1072155c4d301be31c41dd877913e61d045f1413b843e04ea0adc4bd0555049e50b812700261b9425480410f624ec40ad8e9c960b127c8df46e58952019458746658c921994372406d80da00640238219044a2fc2566c89127492b1625e8a31a3be285e05880b31589250e25e89d50b351dae3b5859a829f16bcb44814e855715ac6c9850905552266377826c8b0b250c44c86290b0a1434811859b0b72114a2bfc57f2c8a360a509c4af2c71282624f95909123018402f88909303208c824490d93e2254a45bc60719de49942b685b104d91f2e7dc8a848e87190c83146ad8e861ab42da879b0b6219c4384448b8ad6122a0d4c36903511c2663287088f5f2b3488246a18b1e348234dc9f5035d17760d7926a8ba7150c7e245638eaa352223bc2832ba5111e7dd8a3b05de505a1dbcfc304250b1e8d995ac82eb01f400981750362272a107c28900fa004c134805f01fe1a820d7c07d0026025c04689ca82b701f4009850900ca272a055c80b160a17745b1827d015608540ad81af186a0e446118741041e31641db86750d1a1a542238c5d058e1adc7004447876e19d41078c5910162c140d78c351cde158a1dbc1af186a056c2ee8b630722308c0558a9b18ba100c0d792df1869083e0d78c35015617745b1815b0722308c34d8a9b18ba200440a82151aa2168c3c1838f0e82144c387880b160a100c2b188b7124a1eba0d7c32502b60e3c0d796fb179e202c58285dd16c609f40558c590e52105c40480cb1d1230fc34f8e27088e57ac2e589110d4a36a443281a7049a083a0d7c0ab064a57dc5e78c5d18b2202c7318b0482b71f2c61a880b160a17745b1815b187e06bcaf58dca835f01ec13e8913122a216c42481af049e0ec20adc0ab0f9630d44058b050bba2d8c13e83b70b1231540c385d30c1652ec489891111fa228c432890d179e056c0659467185611dc1b68c22921b02ac1e0890d2df631722e9c0ab0ba657dc5e745d38b9602ac40b85eb0ba6317462b87970e5226021dbc3b7189125961e08e56876f02ac3e58c35076e2f3c4b28c1d18b925963e58c350bce24324aec1591bed2436055881710162c141e083251a9631641f992e2876f1f2c61a80ab10162c140ff85e9019a0edc486860101be3d42486c3b70e52348243ac84914611f2e96f83f30156100c1fa8c5d18561ca43cc95f30f95177605583c510ea202c1958e550bb921d62ee80ab0d360c9461a8a0925bd177662e80ab10162c142ee8c591cc62f3c0b78c2b10ea57dc61a487590163bac58245dd864a4b6c61a455b83260a244e58bdf24110a468b184c2815736e4055420d8bd2567a055c0ab10160caa055cc5901562d8c4058b052bd624544988849122224944328c5b05220e54611836d185608345e78e5d18ba1b7c1fe87890eaa156a106c27d0196077c1fd8113034e0832148cc5901562d8c4058b052bd624544248913129e09f462d8dc1042a0a445e780cb1cc64dc462e83b3189e204c20b89650e1e1cb4392890d0bba226462a87310e6a12046b98c1718450a4662c880b160a57ac48a89311226253c6e08c5b1426285c72e8c5d0dbe36c433d87d90bba0ecc3888875217e230c25784bd214e257476d40ab98b2202c58282850522370462d80a3077e383462a95eb1226244448a88fd114624944988e5518ba1b7c6d88e630cee19ec3eb86b9179e05dc3d99569082a49ac11e8c2302fe172c1b78dad0dc202ac3aa8e209b970c9462c4dc1987e316c6dc8dc08cfb2454498867d0dbd370662c867d10162c1440292c326b936e61928c3525be202c5828c5b100a4d7448d88bf186a36e43488393131610046118c2b08ba2f3a6dcc43718b9202e18e880b25be36e2405cdb9080631746e0880b07e6371e1dd8a069b8301f45b18db90b4e316a405cdb900fa2d8c13f832718b219d44058c5d1cde0b8a405cdc10cea36e41938c59101601f45b1827f1cde10e26e0c07d16c636e410a83970722316c611868d0d2a1d044de4db986460c7461a47ab834601543d54db79d8e3c62339d3570ce61f326c6c31106550a9e1538df08dab0cac36a90128a8b48ac7ed85451d7d361e19583a3202135c6a4780311bb114ce59493aa815b02b429949ff815a27fa6b0c0ad20b51c7e056871e8d5b02b4356457d815a15f25dfc0ad177d)))) (q (q (ReplayFast.packedGroup 6 0xf140b78d2f1e1e0ea437887fb036a1ca43c1835b07e60e74510857c81c30aac193806d076e2fec5628f3b063e1bb440a80130dd20f943f380e109c6402c0e38337877a3a720e3c32700da0edc5fd80e1066e056437488150556037c376831f1e762b141f287e716e20eec1b2900b002627d43d28e9d038e164c0f88584866f150c036832701be0edc5fd86e9102a1bb418f8f3b158a0f943f380e109c6115419282ab0a263e7c19b8047107e587c56745138776144c5b5906906a2436a070c543064e004c40a806d0dda0edc5fd86e901be08dc070831f158a0aac1928f3b07ca0fcc1ce87830afb36bc1f040e18d92329432782bf01c1150e37683b7064e2b14036848597f628821ceca21066f4b7c65842ab864e01b41db8bfb158a20543768c7101be3cec18f874f0db61254287858920561ba41928ab707ca3db422a82ab07e608c411b8bad033e0d9c1d782d306fa0e746088f7d090a0cdc3428fd6866f249c49688971192391c7d183371f2112162428685125e22043194485a2ae15449e4439d8e4e58349b48ed51a6221f443d88a910460e7434284d285570c9c06f88150dda0c7c1f287e709c63db43a7848508de27b486d83bb05561254376835119b61b6c2a19069195e33ccb6c81a70bb5150e5b18f9e89c71bb440a87290a2632cc3b14485902a1bb418f83e51eda1f9c2c4832718e22adc19284e30bee1f4c3cf8485075e067a242c327102a004c28984851f8e084a271ccdb181e304464a95152db2150c83344d3834e3c22242cc710de2067c7b5835a87cb168c3b287fb05a50f7eb2286ff28e90ede18f86ed064e0eec2ae89cf05a60c9c37683bb2186357c39e86e50efa004c71f83b6877b17dc3cf86ad0b250a46261864d05210ea6193855d0efa1e2c5628f0e874f01248cb8bfb148907f65d68d9d052a099c30e83df151207f2138c3bb1e1d07461de83b680cf019c81541c78f4a0d6c5ed85870b260de41f296c6824f15c46464107864e037c3778107064e15742879065016e48545e986290c6a124c2bb84e3063e1f4a083c31f093e0c9c1d384a70e4e1574093850f094a12542428107064a071c9418bad043e1ddc2bc86a6838f01b4254849f094a143c09383a70dd21bbc2428325064e157408384d303a208b411081c70af907460e88327071e12540628cd505aa50c4413845519ee188413885771726213405583a9168a4da4420910a8753306c2e88bab1cca4c6c1d444d3864e157424986292d823352242c3a7094a1c3424284d30eef0e8c1938c710aba0ee40cf470d864a02cc05a83a7093e0c9c25387270aba049c28784a5092a124c26985790d4e4a0c66a46a784b207fc6f687a52ba20d546128e452c1a4da435388412109134e05a80b109a50e9e28784a509523c3c94e83a7016202d4b12831f10da15e4269cbad19a90e9e19380df0a1e127c2548f0f253a129c252929f064e1ba4377831f10da041c2bb8579175a09b40e3c45519a9049e28784a509520c9c02381271e1e037419380df253a089430e8579063e21b2093c4a5093e049c1ab8327044a08c4119801314520d2405a80b70c3a436c0e38c25064a0b2666d8e44838f15e42e34127864e2cfca95406d864e049c03684a50a1e0b2497796a5038d0b26036850f094a049c112821910ee071e16483572be101b619381270e3a01b426982250432071c7878d6d2c1e15cc52a41c7864e071c6388f6b074e1c32269c127028a01b63768815064e049c036877706ae357a036c0130e7a2b3403692ee824f1bb41938b03171e049c40a8f3b159a2f4c688826d1b6a004c1dd8f0f07a61de46b68671064a116c042872b0ae629443cd853b165a134c18f8cdb181e30445b98f9f128a3b825c7c6ed102a3cec5c78b039e76129c252850f2d4a2c0a5e9ca4b20c92e3e5668b038776357a566c7e70e7e3232538c6ed1bc528bea15877c92ff017c286494b84da1e6c5d8471d8e3a2b346ff48ed80622e3a2efc361081e1bc229ac03b136621fc375887911da383c29a85df239517462e88e15204e4092449d1d700822c3c9758937096914ee2c385090a7507061c18266836b06d40e0861d002628bc06c80671125250e74e88710bf123ee47d859891cf0a1475194b091b7190cad3485d816a4ec2418c72124861f423f0c97f12951c5e5e98e9c8e1304c458146638cc60082337c41b009d0e0618582e4809f1cb402742398dd209b2027c7290e020a9411c881110ba0e0441890530f720d441a58faf1bee5bec3f0935f03de1c5c19d8dbf063e239c538826d05a619bc3fd94790e9a0034027870911b63a74393849519422c343ae93812932296a473c943134d1f863948701047220441c0883106960d446fb8faf054a21743dc826d063e06bc5ee86f1003e0b9468341af835e55a21c0c2390702367c3f08c7125351f861c0823906a21e949ab843511cd0e0638082a50472217440887b9045a0d2c13687e107020cf41bf89f10c3a3c3c02f804100511f86408831f14e2157480287fb1b420b4a11cc7e10f7e08e24cccfe92e2a27023f0c7e110630d4412047e18e020a943f0935f0e8e02d48ef832b06120b8431c834b05a61a3c28f47e1a6ae1c041a887a50fc202d48f382e500220c241a2834b07151f8644f93570fc11fce0758fde8fc31c041a596fb1b0e401211cd2030fc2) (ReplayFast.packedGroup 6 0x98c07f8505020a0fb417286b483631cac09780130e46029416583a102a618e439683590a1a1acc68340a58e5a0b2c0978013074200ac03285010a1212a4ae180a50efe06f40d889d703a2404c194476383622f8a396cea9136200d425b80379e2600ec6fc4035806e3c6c01a8f7a852f484445682968e2f102470c470d802200341dc83a3033d1bfe136923717aa1dea379c741120112d600b800d126e049497584b48dcb20cc461961d019e118a367c7291a72371a285d1b302d2142c56a46c9a3661acc536412981de46dc05a8219044a04a40148457061609ba217c42f13651ab603e88190a3d1a9e87186899c96407a336c06512fd19a63aa87428cc741b4088466184b209a48b98d448c4b1a7c6c84423820e130a113c8e5084640a210dc21b044e099a30ec28301da25f497f45d1807e3ae22e0c03d00764aba2c3cf0d242e3b522bbc6292d0d155e701925a8a6b3c5c7c182f11f1d10f638a8e9486fb1dcc21e437b86c20df4169415186ca0d8c0a8837b0689128625093290a6a128402b900f1ed2155c17890768aaf128429a9445096e4674007805708d618848a28efb201e523c43c918f05d20bf41848207208d14d6250856b19d513f606085c102d113063b482d289273bec7608f0b0a6a3c12241c5430ac238ac4dc4469a61615dc237441d8146215a1ecd29d0aee21b21c5c3d908390cf68c788971a864eba110c58d24a105d60ba88fe83d712a47c04199892e2e2206bc0b7009247a206ac6ed12b1030e20884fc812b00e4019803f1d55022e8ea84930cda25e2044c80d17e9021e20d8689140d013e0c3947e809b01341c78729009e27cc20d89f6809f013c34f804c809f106c0268729071e021c027877c810f01343948d38809f1ca44078a84809b106c026801308d20e3cb7d808b010e0cac7fc941901121cb43dc87bf009e198c2c38d6b151902261c796fb065650647fc8013148e07946f990111b7e0c2c28f851b1f7a14347838a49090600846b58364810f0e3c0458469009a021c02791d50b2a0d6c11989a6810f2044045831f0bea0134234838f17e236945cd808706ba0d94a09837d0129021e18f881117e236945cd8793148e37cc37685f500263c3c9ef83651cb229240bd93a50112021c0614095948e19a466a408b871e5bec234804d01160cac408935700265854027872d070e0aec3e6408ba6ae37cc44f925f20220964134917309821e92026c41b01de11a41c78199009a47542ca89a70442035c06a87b5023901361c784690332106c077829f067a07ac026808b06fa025407bc7b90f7e09b204ad477141e0872045c469083603bc1c78199067a07ac1c78f5314a501361c784690516106c0458a4706fe0d44495809505a6512c026408b864e0e3c07b8df3148e0dfc04588d30cca0b4a0f5c22101ae03546c487b50aad066620d80ef051607acb0a93570e4a54cc0cc838b07120d4412089f501ae34ca0ccc0ef0332368a2c3c2b90fc911a61c796fb08560e3cb7d858713722c342f08eb327de1adc35f89110a86237c18e8ae1019e36a427b94d709ea039422c8b5d098a174428d8d590a1a4f8c24089f118e211a22e8cd590f5d161e1c796fb064e0c7c53a8ae10a8610ac58685858bc2033c2bed3790c15150e5138b5718410fae2f18ba0852f077c16b8296877b0c7c61843b78196376a1d4c3bd17d61a441d48beb076e150c1d4c38f07520e4c1cb8bd7169601f457b84310afa302496f95eb07e62f8448790eb07d6484415a82d5126a2f2a2bec3a900fa2bdc1418807063e2f2c07584310c224b7c48783f317c2484451f4543864a2faa1dec325076f30241db807d16960ea42d3832317d50ea61de838f07523ea2289c76f0ed10ef61d48beb066a2d2c1de8bd709970e4434843a986462bdc26583a918110ef619a8b4b05020ef42658c0910120c6c9ad8bca877b302c5f592df07e61bcc5f04335866a0ef45f54335899601f428f8c0b086255c4051858f0d3e34841ac8857246e0d441f6833489970c945f584cb09c70e3c34844cb8dda2fac96f83f31816100c5038c0c877b0c94604807d076f2bdc1d4d6dd06362f2a19acbe125bd0aae19a8e128547033423b41b5a0fe3dd4178901c81eb11d43e840059d3a0c8c1618005025a140c16681b4800b3a7416683270cc20c8c15580050d6e19d415183f306c9001619182ab064e04b41678503059a198403e810901ea554c0ff944303b24e043ae8a5b20c20012155c6d7025a140c36791af059a0c9c33083230fd21adc33a807d05860ea407782ab03ca03d41518c0f1eae0edc1a1894c876f23ec65043a987e60ea411a829f0c010ea635b923505450aae03e83232aa60c9c33082cd02620b0c1b2859302f6189409082cf03ca0aac133871712410aae03e83232aa604b42c987e922e615bc41784ca81eb0aac74e8503059a0c9c330812d0fd2079403e836528c648d430084cb0b2613442b780f4873b15bc2c942ab8d6e19d470083f325be0c8c193807d171a0fcc3fe8e9d0a0e140c166812d024204c415586d7059e51148308d8f046a131c63386008557510c91a42a380fa0c9c4b981c79c024b7c66341b5a8861b5c36787ef00fa0a8c1d093e3134e56b485f8b0d299a0e1a070c835296101b6193881500da1bb418f83b71e76037c6388ac517f603842c78379064a)) (q (ReplayFast.packedGroup 6 0x18602f879b2ca61e6c02f804103b245540d0807d038a06e40e48013142e3f6c01481332b9a07fc06d405f859e4574165806320ae03640308fdb00ca449c8aa879b0c6621e440f805f17f6444c24b84ef1cfd017e06c806100c6415c032912700be45540d089d517f643247ed81d9222634c40b388792292463c53c836706d2425438583d681b303641d3911289df355c8f743a7896e455206cc0611fb6018c82b8065224e006432380d922b60b2c8648d3110f221fc8c788cd119229e41b38369212a0e9c46b879c874f11647ed854b22922f6c385967d1f7e167489b91bd28b2420a06ccf790aa213bc9924061a2aa071403083a70b2d018602f8061002e049406c479d859e45723cdc4bd22a91e4609695ae890701f4193848316191e1e20d96268eff33042d38d0a8ef70a7c34946a1881e43ac19d9519057645a43d08a0a8b3f0b347e7456f8e521a8221fc43f06550b2618d80aa84b324743bf41bf84d614d42a89654836701f40df81b3143504a60bb807d077255a420d87a506ca19bc546411d82ee08ea05acf651e09002615f83b3023a08c410c8009063e33541a48456801304b41188219044a0cac7cb80472c3e02d4094830b1cc200244ee411d877604740bb8594823b08c40778047023a1e4405b857305921f4411982590b3d0b2602382330462047412c834901de1e4405a90db0ade02dc5fd835705963ee41d98495065650dc15f86db05923bbc7028ee7006234f45f3411d843204747b547778a36570428f47738cae1964820476f8e021c7a2e3c5c70b8509ae135901a8e8f49a485f472d901a3722391c3c51a4118961d78624835f0ee40d7420f841e3aba18bc1772ae1073e05c8316831f063c0e746f5806625aa351c63d1af902b639e80ac894701f4251445f8612354a12cc25908bd007e007801e857b104c15e4035936200d21ecca4f07b10e0605c83808c2b00fc47645db84ae3c7a21ec4bb087917361158aba8897112c467453788b232da0fac1f50a6d01fe03f82668b7b155430a44a384b62742233c80f1949117e1348928817f292c05f43eb84f62e1a1e8c5bd14bd0e1619d8384874f356c740438da8b60e266b68f0e86f7033c0688afc8273153409c43299c4624f216cc9a3275209344c9891085231afc0139179018a172c69b42498ffe549a033c067175209245c284030522092416c429180ce0fac5d4424980ce2ea41488ba506462b9c1248b7b07fa4e745d0424980ce2ea41f5806717520a445d2832315ce398c1d4840b065258f4196824916be0a3414292bd2aee45dc48987d70d7a228cafb836d1b5a2e7c5d38b6d020a1d54710817f099d0ca60338ba905222e941918ae71cc60ea41428ba30bb61e1c6d695f706522e9a124c06717520a445d2832315ce398c1d486bf07a239dc8bc82d516f6117c2ed40678492019a175c04d07510b1e20092de84930c8c5738291174a09245d3880306360ecc5af96fb26b20ea495e931d0b960b1a124c72904922dec1bd83f3081a0baa1bdc24916f63ac43cc841313ed09261248729009a203c5d095f708362e147c48ba30b9a1332175d2df170909261d48ba10bca0a445d283fb25aa2b9c12482d9a50a2e12163c74716f50af622783270cde35fa148c325170a2e840338f27175102c6201928480cf019c5d08b85009a4a541d440678d222e12022d3df058e0d1405886ed064a011415e90bf161a0c7c1938f0f0a1e0b6402480df23ce0a440338cd5175a0e241bd42d9ab5a269c16a83f303f90b1e3768345064a02c402282bd217e4ca48ce959108d658e49e793872b5a003c310821705d50af60588345071907f696f80dd99922e1465f8b17186102c618f86db05b20c9c0fe804917f6037c06e855d0162272c99480a32cae3f2c4ec92be83fb07f41639591068a011418f84b7233a11ac2c88f0f12ee0034008861f057a319437486ef1d3a301c28642c7895e07f60d0831f03fa12540519657083a3c3c95f850f0c3e128c37692b9068a0c9c18f832507520e9c23392bf0c46188430f8f0f008a0b1c35192571c6e0af47f695ac8d4702bc4fd85151e02446c8a78055280d128e14491710c0507f69ef8c04808b0c9c18f8325008a128ca3c84a10dd21bbc24f960f1ada381c284819d0e9658e4ac8826d06760d9462181fd2b59128e16084a1141207521d3cb351992312c065880d080239c2022cf0f008a128a1a2c3a728960d14257877d25721cb424f84950e9e405c8a89451223d0fb642a95af034e14d21a2d44307da12dc1f6963917f65644250846b233a1884311800f00221a8c1b0834506760bae1758fd4868b0d841a282171fa91a8e674836507e61a8c407881719e24acc65846a386ca33a44f9895b0e9e168c542879d0bbe0cd494a8cb087db510cb1c877c87cf3ad476482f51dc5007e00f80b50de90e86020885d0d4622440944389a3ce247c66a43298e262e82135cf7305e241f20e8cc9316f20e4463141b18fce0d341c441538a06252a052c09510ce3b140168f1a805704bc009872d014a12f40e29621059e0f9c336802b0d5e2efc28f402b859e1cb405284bd025e588400983e72576402c03294c302a60b2c0e2802b04262abc6e18639143a2a9c45283432ab609aa052c2cb2bce0b3c16080a5059648dc39683510e561c8c1ac812f00260e840a986390362) (q (ReplayFast.packedGroup 6 0x335a0fdc27f16760a140bb8289101a05b40fd8d1d0b9e183448d88bf047a10dc692423d84fe2cec17f8e33195907ee0b68177051207c411e89871a4a05b420c81f103f6304c24c8cac883305b42658c1308325b1a265c5e91caa567c66b44998bd209fc59d80cd25f20fdc72a8cd688330fcc20c92df19ad10e62f3918c87f720d49ae432d84fe2cec0b680cf063602ac075832d1a4a0a141e7c7ff0bce4ed2196c0ab04fe2cec63d8a951a4509fe1968d250646335c13f83cd02d909fe13f832319ad09fe03e843104fd0cb603e8baf157a0c8c66b832d14ae0e5c3bd8d22865b0c8c3488cd684ff126452b41d78e52075a0edc1db04fe0bf44058b3b175e09f41fd8cd7065a304c02683cf23f65944691432d975e0cb465684cb2972346a196c3fb19ae10049de88bd10d60cb21fdc31b04ff02ac13f8cd72df60db47ce8c13195a2cec07583fb052e218c196d46d02d909fe218832b00fa2ebc55e829f0d26348c1cb880704fe02ac21c88b5242242fc2cd85950a223d4cb868d1683b7395466b83791a46201c03e8b3b074a06441958ff912c249dc45883850fde0cb465683f51c6622d445691f71a3a393c60981db2ce634fc16a85cb264e4f2a265c4cb06da0cec03e83a51ff249da265d46f08222ebc1b68cd704c21aa46918397100e0cec1d1835b02b210b20edc1db03be51bc6564499975e0e3c405832319ae0e5c69184cb09d6126460944eb975e0e5c691827f071e2af4350804d195a34941fa82d705c622d490888ad06025374154832d2a05132e5d7832319ae0e5c691827f10160e3c55e824d0932304c350804d195a34941fa82d70f124f0c17144998e820c8c66b8abd09320b0c34a868d2a0626f4196833b1a4a26446564499975e09fc54d8d2505c622f448b93a8879f1d0455e82b52832497ca818269065a0cec65683f509321a4c9e58d2505aa0f3c1714499a58a08521c8c691185d0cd60328c8c85931e543c98e9a852305dc144818f12f6025c49542738a3e021e3948a71101e1ca437687cb078a021a0f0c7370cbe159a0eec6d11bbd05b60ee8cc102da1a420eec1dd1a120c6c19180ab2dba2cc20eec16d064a1a44660416d83c233040b683251a1105b60f08cc103ba01f4598831b015609cc0b68fff0752103498e8ca884e702ac35f807d166203ac36d8d0d1fc24cc414883a883bb0784660838f03ba33a40338323166209f41398d0b0d3e205c3f88d05030e57dc1d48afb059203ac35f931d268a21849988ca91086076c6869211267e317a139c38f03c233041918b3100ce1b6c1ca8c7f06360db40558ca91fc24c74b7d83a883c310c416383a904e601340f08d0c84e7077467480a3062e05dc144888b13f107760ee8d0910120cd40339303122a2124139839116620ec407582c887230c8c139c1dd1a120cd4033828104e62cc4b36880a84e70774684833500ce1dfc6608691072231fc3a0838f18220fcc4049303122a2124489885b050201ec74483b104e6031412780ab035656f44ae925e866b077424a8a9883bb07741928499066a077424c832716620f1418f80ab01d60c94660880d130a021c1d44499864a33041938b311a16201c24c93fd25be246c45f8e332b7a0af465444999a1a0c9466081e1880630420eec32519820c9c598806704fa01ec0ee8d0b063e02ac4848849109622ec0f082e31952343424c84cb18fd126637683af0e821b1a0bac1771ba90266047809902e90cd66868cc10e9e30443488fa1080a0e3c0b78334818305dc55040b9817203042864259902e09621ebc51f1a5e22621d3c1c91652043a16cc12510b908ee2f880cb29a908160bb820483d717ac16c4133809a1a42094cb3d15d20e5c58f4051885601f453f838f025201cc04680970266014440692f117b205dc144823b1256172c9374051885601f453f812900e601449d08cd911ce0c7c0554133885601f453f812900e6031409980e119b104a602893a1085601f453f828503d63364402831f015604a4062931f268904a602893a1063e04a20f5c051274204cc18f80c5025104ce02893a1101a10ac03e8a7f050a0c7c05593451ce221241f98401122a2f6430685cb113504a64fc8129085601f40678a7e825310ac03e8a7f015603ac1c7812917b205dcab4897b1c06106c2e5872d2e2904a6215807d14fe27e414280ab0bd24d14acf884919b224544b4405180a210ac03e8a7f2bd624544248113019e27e2028c42b00a20b1c5ec807325be100c0948ad080a310ac03e8a7f050a33644018c6d02662f6406581eb092a27e44b185e90d7655dc352867b2e2a126402891a90b421192099c42b026607ac051812883d710ac03e8a7f050a33644b8867d28a504ce099842b00fa5bf453f413395a23364215807d14fe1f5caf58911122a249449886df0eaa306c3d640db802606e40e48097011a1c144cd8a2d13a9036635889aa80c74c8c63e4061ad1a54f4336405fa0420e9c8aa879b03b2444c030805f034207140e48fdb1a62059c43f91491192018c167915d092e449ca2e856b0c56364c2848a5c80c7444c01f81d908c621048de8a3d0b5e307202fc0612226455402f879b025e58847ed8f79007e076416782c122ba415c319887910fe207c8c788c900c6449c24b88f308c63adc27582f10d05018e8aa879b03d644dc69694572291) (ReplayFast.packedGroup 6 0x188418a40fb80fa03ec2c943db9faa26bc42a87ab2a9d03ee18e80fb025e512c1ed40fbac72128474e80fb289601f48ea819d18ca0554385859b0a7e256c28685bb0e110f761ac82b287b711ac8ce861f1fa10a3e019828e83a34aec0ec812f025a02940e8810909761294159812d0a2246cc16a92bb025e0c8c3b483f300fa0c9c18e8d290bb647ac0fe9235046a18043e188b713f50aceaa78855135e56c463b828e83a304bc3b4834d056607421cec57504cd0ace0988121025a0c8c03e83272b5e0874a8392432366099c6b183dd0a2228d440d826c843b56bc1ed924283a301f4096812f06461da495d916f00ce0d340ac83f3004606142ca91d50d2231a2011c07d064e019c4b981ad10b622e44608023198d0016096828b02ee0e3c2c98253000a08fc8b981f1202900160028121025a04bc0bb821b073a0872002c0052cba0e84ac8812106460a2c137812d02ee166c12987710f0202fc11f83f3081e13f40e8816d190a178c13541d186460acc1f08ed103a10ace096812f1b1d08761c79591014a04240bb83590b26166c2af89f312b63854b2e8169056507960bb8235043a166c2c98573083217dc394880f03ca2fc40bc92432cb9106610e81770b2615cc11a80ef073a11e426d8bbc874305dc0264125824a0e821f1c23102890f761f183dd06b90f061938c1f080233921c3c6ed08450cb60e393a48563113477b423d893635c20e3c1bd0086070c0e2807d002616042828b4881ab1bbc40d40b1878200a405884bb1a4102c63768e530a3d020e35984f2810308dc119835a8053035480b8029092a035416784b10dda02c416186651e0200c481f832d10fe20ec0408109047a50dc16780d51e020354161904f01621bb4161866501aa40fc17e82cf059a42fc01484950962071c041918f056223cc309900129323ec2041c83310f20cb43f18ff70066020a0e3c0b10dda0b0c33280d5207e0bf416690bf005212c41a881c7231e21e480b832d85b644120e3c2ad11e60da484440fd8d7e2542014c1c701aa0b3485f80b101fa08f401482c306b60e1c5ae8b951ea614f4196913a870f02c437680fd01aa0b3c33293e9065b465c4d341c781aa0b3485f80b10dda19242bb80fd01de08f401482cf0cca0b0c0fb83511cfa4fa45ae40fd81621bb419680b1059a1bb416180fd1ea608f401480d5217e26e425886650cea2c340e3812d01be146ca1b840f1d49071e3fb959681fb03f425886ed01aa071c28d812d140a56b20e3c0fd047a1a3c1f980290a22004c53a92df01620d3c11e83f30dda199416182cd0e1e19d40e38ce31c021afc3eb8c392cea1c844188ce705c2278a0e3c7590e621ccc39a838718dd03f61f9823d0dda02c4014870f0cea03f42888a75038e4b7c3ec8759199103f633a802901621bb411e83f301fa12c424a82cf059a035420c831d025a56b496f82d501b910661f9870f14ea126420c83591d15126653a84990d7a380224cd2df19a2578c58e432d8c76147211ec4990646004c05886ed0cca0354324832d09de14c411e83230052132c6838c710aba067c7b544cb89d60c34265453186b213be24c8323002602c437686650c9203541968499016219241668fa509d608f418d832300521bb406a843f1922105406f95ac89d7126418d80b10c92102439786310dfa1c047ab44cb86360c8c376851b093202c433280b91071126618d8323002602c43768665059a192424c840d24a6095c12d851b2c8e491c380968d1c5d126606a831b082e0fd211ec23d082e0b3411e96fb0646037c06a89a6847b192405882c3059a08f220ccbc1176e1ccc3ac42c590121afc37189331c0102c6376869f0a3e1a3416280b106b205e2162c69f0ebe1d9c16680d5000a1bfa0bcc12d1a0d02c6058868d059e0b340968bd507d902c6014869f02f20c8c33a831d08321ca40588b91136a2d6c73b8b771582001416240b18e520a1c0588d2716d102c6058841d8bce019a20ccb8d0e524b6c5e141798d3e147a07ec2cd01aa42fa038c12d22dd00a63768a9900e2106406a82cd00520b3c9059363083a1a3c18d807d00261924b468f3f02ee03f428a914c81fb05dc1ac85310bfd01c620c80d50d3e0b3420e864900e205dc26583590c025b62038ce5500531264392841902f205c406a82cd059e3abc03e801313420b0ca1b80fd0f6201c4014449988320d64166864908321a7c06a841d02ee1264265c5cb0e5e511c37e85c50bad126620c869f093243843a4841889330b3406a841d02ee19243979511127d106616680d52cad0fd666a9431134d0cb6a23857e85ff037c1f3427f81be269a13bd0691f3d089e1138f9a84cb17047bd40d58976035403e876a81ab0b3425d851f097603543338264847b36ac3a24133a6ae10d2055c0ab19ae20340998c13080209fc59d95fd2ba907ee2c78722815704cc609827f1676032c13b816d0bd20c6c2be80aa83b71a54b5a413382662ebc13f8b3b065a335c14181db03f634920edc2ff04fe09cc11e84310d220e3c0ed805085ff09fc0998baf051205dc17f8d25065a335c34892df071e0fcc1fa8317195a01449af92ab0322573c59491b085ff08f413f8b3b02662ebc14281fb83f6172c3ff860d123622fc171413384fe2cec13e81a1065a335c0998cd702da34941248e5b123507ee0fd823d865a))))) (q (q (q (ReplayFast.packedGroup 6 0xc8caa9831d2cda274a011c059000201f42cd80390822008a02cc071077600e436783f301de1a3402c8a7d0e761a54936873100fa0004565829f01160014191955325be003c03e8327198e330c0339679190239a2007c00f025a4f8a06ecb5918520e5c61640d39012262c5e396af186101c6096803900e20164ad6407180e20c740968005064604bc06984832b5d034e3b483551a0d01c601c829f00e2022e313869280e304b40008e9d09f200e414f800f025e04240388a490746029416983db2d1e35b46f286b511c501c603e859f0c6d000600084bb00e204b4ad640718a220b54000869f0cea0c8c01c800500fa01c41c7808b063a034c25d8511000a003c0148a052a5a50c408f8216811701f4aa983271372158458685e9127501c600084bb025e00a43b490be80031444007807d064604b418e80f9057e03bc04582d5236601c428891b305aa04bc00784950072001403e81090906034c91a93eb0eba4e040008a5b0bf254a470f82e481a70ea403380d301ba387c1cb84612b3d022e07c82bf01de0c740988121025a0c8c2888039000a01f40a38483057217b404580d317c23252045c00501de120c288849500720a7c007812f0212341c42a96552a9e022c9c081791fc6406a0bcc5b703822962045cd07000256c429a89af069a022a0a3c0f9057e1e4207cc31d025a0c8c007812f0e4e0b4c260838f07760d546838511092a003c097810905aa46cc07c875d2702551476340f98a2201f407c407180e203e634880dc81df00e402c966e81a72f840fe40c9992a07f201cc323000a00e406482c7000a01f4aa980390192034c6d991770d7e0c745e840d381a60ea420185e70651034e2f5840506510326193860f00fa554c6e6860d22ee24443eb86bf124a032407c831d178d032618e8c3a80730c9c307800500fa554c077849501a600e498192db12222fcc432888f11be249420385eb07d64e9c3c28407198e3a7406880c909ee0bec27c84f523a60b6a077c327000a01f40778bf319ca2e3420393a90bd624446638865111e237c06884f705f6535442040ef864e4b6c60f83c107863452069c32707824b7c672403980fa0c9c2468b51261a2e32002c31d000a04bc01c8005051604bc3b48357025a066c0bc403986aa1da2011c12d134d0016191807d0072013419380d3000a172c30782810c1a246c45f831d01de008c1f9917d03f20a04306891b117e45f44888925064e05fc7db4023800a01f401c804d09a20484096828b04ce46944d3807d03ca06b4011859481df0014096840f134e04b4145840f0242133c9eb807d007201340f28511035a33742fb4005851604b40a380d3064601f401c804d063a07441f980ef047e05f412081f103da35ac10d800514ee3dcc179907c800b0a2c09683f3047e07b40f88241024201f4026800f025e32ac91a88f509c2288c28888d30009086e1408327101659b405541d1a5be01f401c804d01a60a0418e8323064e07440fccc3b2cda33920e8c28b025a051c0698281063a0c8c193817f19321e2453980aa82ff0a047da87d70d7e59d461840d382fe172c18e80d282ff0c7403e8039009a0c8c193817f00fa0c9c143928508062f0cb7b8b6882ff2e34b888b5a828f103c92240d380fa00e4026832701a62f0c2f180aa81a701f41458039009a0c8c09680d3028e10745c8414780fa0a1c197841d16d1034e1f99245170100e63c8831d007204b4650840f15720b9c3148621061a10f485f403983fe003c0978109025a0c74b46916f214e43147aa9391216600e431f80d308c501660a3817f053e01640a38765091105fe3f38e9e828f1ca44078775053e1c5403e868d0d2a0b2479c82a50f0e0d8202cc0590eea1ca4150829f05921c5202cca9b0542203c14f8729025e01f4098814700b20c7474f82c9254205fc1f286030e762c2a0a3c80f0e5204bc03e87691509008e25d817f0b1204b418e802307e6051c2df402389761d3c252800f025e04240118ee321aa438c8688727051d008e01184a5097614440988121001e2a7c13381f9046a07420fcc5110046003c54f840f063a12ec0bf85890e9e1294096812f155617dc79e80a50e4e0fb40fc417f8836281a011c3bb025a04c401193d700fa019c2c484bb025e0fb4186831d05a62e6c648870508a637f2011c02300fa01341c784bb001e1c9c097812d014a12942888131064604240bd831d2b1a086c2c4817f028e46cc1ee421b871e01f42ca8b0d12be2b1a0bfc4a50976003c097807d0b12008c1c7804d063a051cac682350b8e17643f0414782f61444098812d00fa05e40be81470bee337479e4023825a04bc01185131941008e0ac812106460fcc10d817f004507460bd812d001e04bc03e81090cc23c3491a83592366029439382b2835b16240ce81ad06b207420d6c17b035a1444096832300fa0c9c33085cb08f210a44e689b888f31444096800f083345bc8d995ae835b05fc0ac812d064601f40338973161a06b4011885b07e622e4489866123f6172c4b48cc883cb05ec130817f02b204c4090812d0646003c03e85930ae6067474e81e50cc22b241f980051e1a008a1f0c361042e2b6c52643df946e26ea07dc72908cd003e007849f095e512c07d43158e7e0f7a07dc12f0c5d003e007812f2c721da2007c0fb063a04b48ce846b001e) (ReplayFast.packedGroup 6 0x9b42d18131038a3a7428682630c9e02bc7df8ca68057018400a81c9003a205474e832704e605bc26889d50a0a041401587790c9e3584653402b9d3a0c9c0308015003a09cc26889d50a1217dc697801308a61e7c1608e4c802b00740308815064e34bc74e8d5f0efa1d04ae180151c2214340a9816f0512322c0a7818d064e09cc00985f70da2043a00ac77d1cbe05dc9b18014803b01841938d2f1d3a004c00e8d5f2b8600ac04681c70a1a03fc6b2402b803a357cae18327102a34bc74e80611c2214340368205246e02b43be8013063e025c046968d04f2004c4df809e803b0074030806d064e34bc0e281b90b1a07240b6831f037e2ca41748173200e18c42298ffa803b0c9403081a1102a01b41938d2f1d3a1d3c00e81c5037216340e4802b0a0a275402183d1017e1f9c3b08f03104a1f1c4f5811d1df236cc78a8f5d1eea3d9c01e8dd680873a7428285010dce29b44a1827309a100ae036874f0db64fac015938101f2194432c8657071a0b04821401d80c20c9c6978e9d0026357cae180430172066414387d10a1a0ba4107801d12850a1e921816f02a506660368edd2469010e91b8815015a1df472f806100da0c9c6978e9d0086066447a427984f2136410942799abe1df437d8e5f0a7106666af95c3064e20546978e9d00c238442869237015a1df41bc801302a605bc1448c8b029e06348058a1f09ba043a0a9c5f90b5e005691b8815015a1df419380130bf221c400a86008087004c0bb804326c6054c33692350d6a38f47124153811a0cb2030c06d00c256b4193806d23ae0c7c19280611d261df403389a72b5a0fcc1ac82e52cde1c5c9eb92df02da2fe41d48d0f1635018640a806d1d3a0c9c0158727063e0b048eb8d2f0e9e1b6c0a98061294209e4b2a878d2a9e066432c81310cfe27cc4968085119206fc29b427985ca05cc229821683331b6cb2a89af03321e32030c6db00c20194b2a89af0f1a0664aa74153864e0b048eb881500da0c9c697801320162a1474e876108a656a42c983370da6054c91a423f86b214d210dc31f03fb0f841b24125824a46dc00482d2836706cca9541f98e5a19520d7c1af058e2ffa0d7c07d02de09cc6518f6319fd0336200954700fa2cac0668e71188210c40d7807d1656551c0fc824d015617bc69f41f980fa2cac1518cec83e3077c1ff85f10ffe032c96641ed84f217ca0f2c0bd2aa9074600081af017a0caa0e0c40f21d506be05e831d0a3d02f60b1838f017a07040e881ed063e30bc1428191064e19e496f891503ca21240398117022603940d783c683db07440b181c103220c9c1c780eb03da0a0c0f88073230207de42489150cf107c60e880eb071e0c9c05e81c102c606440f681e525bd07b67f482850c2224544248117022a01ccab48a1883cb0644ab48d3513b651bc36e41d1864e058c58c92df1316100c2008b15165e117457a41c1838232ec1938b19279e0c7c54a89d283834f3c18f89d3064e2b947f480cf0fe502f605e93cf017a3fa40b1838f1fde274c19381c115ca1fcc05e83270382033c57241c1864e2c6465d8163071e3fbc05e89d3152a4f3a05ec163071e3fa405e832716323fbc61780eb035a2fa40e097150bd232c20e0c327143102f60e0838f02c607440f281ad0e961bbc374826d017a382c0f640bd8dd21d2c377826d035a3fbc05e81ed982e1e5c0d8c9db25bd02f60d0869d033a1d2c28084a10ad6142405e926b015e27ec2ea92351e2a3d74a85816c817b09b450a81b1017a341a0f2c1c1071e058c19381ad0e963d4c37691651c6e472481e85070a02564437783d715b248d45fc8a491bc907461c78163064e06b406f41c1871e59ac0b141ad9ea606740bb8b6e82c706b40b18b5d00fa0e3c0e08c0102ee106c2ee866f06b507060e08b5d00fa27040b18fe917bd07060d6816316ba172c0e08d011801070663a85ef00a106b64b7819582c631d40c1c403133d058e0c18c2f063e2a645ae415f82c6057c07380e91041060e5ae807d138203ac0c18195050a25bc63a819b819e0f3a0c1cb5d00fa27040758cbb17d2060c7f497150bca01420cacb5d00fa2704075838f08360a4444d80c50b9626620c1ca19019626220bfc1770aad05f60bb94f682f3179cabd8248828f069c10485531ace26ca098c4ad04da15c419a412f9c22156a096d02b1f5d048600980df161e128c2ad411f95c22c34396918c82130c7ca3c40f98c823522077c6c125390376322842e81a71914aca408b878a034c34f808a81a7022c2c7877d0c9a3ab2045c0d301161df40fb864d08e20752045c0d30c96090c04540d3a89601f425b846d2c72003428f878b05a5022e0ea84b9145d01c60c08183105101663ef80398ada2ada011cf530a7a0654928400f951636b2002c5e1169900060008323000a0c9c007802313d21ff2011c00f00460004002807d0646554cb36831d0721003e0118059000a01f41919553001e0c7434880a10a2d003e18e8323064e0164011869100fa01c4000968d198e166c007402380b20c8c002807d064e00e40118a2b25be338c64c8bf3171a077c45080aa80730c7402c8005064600e41b38482807300e4011805900e20b54002807d0646554c04580d301b9022ea29890f24221afc16292e5060a0c0c5f280f1013a4b7c1cd888680730164000800500fa)) (q (ReplayFast.packedGroup 6 0x1c4c06481e5072a31e41b68e79194503260578d98817f01346cc40af871e0ecc056c6911971027e139859a813b0e3c02683a124cd025e22784130cde1f3a047c02905a5023617a8f5e80ff01fc19d87048113203c50e8c030592584c3038a6680cb353c229406182ee1a6a021c90b200e2e6c9c940378002147a01ac2cb005700d4160970f064e004c039802500563d4c0218037009a2b8404486550a1e10a201bc58b006d010e012803d897a42fa01bc177011e04ba015c025014600d42ca90bf009a009401a82c12e1e0c9c039850f006e07040158c0f063e0322015c32714ea01cc39686110056245443a812880571cb430885e11222246c8c68925117e28348be802b284e2c9a01bcb0d0856178408f403585821d3c00e84950d32143c03684bd095212cc3be89a7006a0d6401b40358db656b408d9151140a1fb407c8ff680572c940fc8cd0804b00ac01e81c50dda010c03080350392553c0dc832700260c7c3828025042d00f6376803522a100ee1938e9d182a0f5a01ac03d0076007404b803500560c94046831f00ca07f419380130ec606f459484bf00a204643108243274500f602195ad0077025c02f8043005607149c3809d2caa14d401a803b0eaa010c04b802b270e02743768f0303421b6c01e85551bae027c8e685bd118e23144918823132e1c6a04fc7431e4a403c2459380813b00ac0e28097063e01940fe40978dda005404e8096804b2ae42ed81b903920e9c26384bf0e0a366c229862107aa009204bc097008656b204bc6ed00c200ac04b808d064a010c01a83270026007405e809f2b1e1bbc09887bb1a06275405e809f2b1e1bbc284860523c21cba04ec061063e0d641a7802b064e004c2ed809d037207241d384bf0e0a055c31080ac813b1bb4030831f15720c9401a80bd00ca0d6401d942b00a228ec7bf958f0126226201dc061008600ac1938013007602741a783590a6a3f340dc81c9098e14cc5948453012e0c7cb6080db05ca28cc3108703015b1044a23409d80760194021809d043614d204ec04300560c9c00981c50ec606f40b8810f165256b201dc06500c2010c16086ed006a00ac0d081590076553c10d834f2126454409b941b0e4e02b4a14403b858202bc178803b02b2019401a86db0c82027402f87550ac6037432c90471f7e40b204ec0350c6621ec411887d115221fc3758879112e463c32082c10dda02bc03083f30056068436d834f017e196433f8757013a423ca0d80ad210e000c0689324817f0684817904f1c2e506c05640af80ca010c16086ed006a00ac0d086db138a34c443d8823015e3ccc3c680bf1e620724a0d8f2b2092059c796815b1e5d02fe0ac8f371f7e1d5406e8f2e815f1bb402189c5006a00ec03083f300561b6c05f86590ac602bc1a78f78815f06846988879231e225c43f86eb10fa22a443d88230db6196433f8757013a05641b08f49283602ba05fc6ed00863dda057cd3110f6208c43e88a910fe1bac43c8897231e068436d86590cfe1d5c04e8f491e86072482481671e8a056c7a3409d807604dc0b28369055e0274199839901e20a5c45a81ec815b1c9c01d81a11a6221e443f887d10f6225c37588a9104602bc84980ad20a902be0d086db015e413c81d81c92092059c821815b208d02be01d81a10db634f4056908f210e072424b81672116056c84640ad826e05941b4833320720e6204fd5ad28363c92032c2c10056064497a84510fde0e14032838124862992032c2c10056010c20f95ac80c3010c683802b064e004c18f8061037207241d38b290e0a07cc1a096a880c3269c021d3290086010416086ed00560c9c009806125ea49dcb0f81230c9e0d3c0308043058200ac3768325006a064419080bd08a2107c2234061864e037c03084b5064e3a74365871d00da1bbc20d8c710bbe0c9c8d88a3102423554569406180860c9c38e835b06ca1c0403087e727a6351a030c06d064e1c741b2835b008600ac193866f051201040098111123233540dc8a170b224c8429d87b68087010419391e6806b0c9c01a8a31217d00d60158035039242fa01ace9d0d9600d401583270026010c0308f9b0dda0c9404b95af01724f7c3d880650a0a45bc1d48b331e9a08241db40658a1a099cad78b5502d10186030802a808700ac0218061838a42fa021c035005656bc030838d0c52019413082690085019659496c080c33a7401583270026064c24381d3074e4e1ca2e850b22de07d40b685f9044d00d60158097006a019474e802b064e004c49085090087275485f403580560a240bb8e9d217e06e4ad786cb006a09047d786c90a1900d636580b9006a04149eb82e4806b099c10e850c80570c9c015871d003a320c193802b0e3a1d8c00e831f05820c948eb807305ca166c85f89a7070a0182015c01d064e0c7c16083250dda475c36d80730086224c01580bd00c23d4c04f85990e4e00d4ad696c10c52516c51d91e310f6447c8a889812209027e0398327064a0c7c00e80430056018444982c123ae4e242cd87e50a8256b2030c3f314ea150c57080eb1562210c4249211122a22ec9de88e70c221f54044830508220b5c64d4043803a15ec1938e488057366400ec6ed002b4f7c74e8061003a00540dc81c9005617e402184d914d9010e19388151a5e0054030801d005617e4300879708a6) (q (ReplayFast.packedGroup 6 0x63c10741b7838606da13dc64529b509e6134853a84e7126c3d541e583ca254a11cc6ef047106d680681b51dde28942a48b7c84d75b94a6c403982aa00e210dc721043509964bd804c82cb05941334043ad1a010a113cd6d1441078e9878913129e228c4028395030a4dfc0e681e32801085e1d280188377454480b8fcd0fd6413a0d8c5d10c2a099204bc54b208a3adc88a408992a6106c0d8808906fa025c04482270876254c11b822b094a036c0fe81c1020a14341e884fc8363025c0448227059a0b2c21d89530362130c06d81c1020a120438c870d175906c6044843b00921c640e080da812f00dc044c097011201b416682cb12a606c400a8e9d1442087c2848bad04060fc20d8c089059a0d5432780970dd201b4377831f00fa1b6c15f81990596254c11b800904561254083850f03ca085c1e881bb104a16540b68575036231ac39391571fa61dcc34085c1125a2324232910a812f022416682cb12a608dc0048387002a3a74778850106aa21343d7816c811310ec4a9823717f601f41c7914d0d22306a000c001012d004e009808884c3000436a41258002049212fc00105fd0976000827e84b3004c12c424380260b22120c00104e508ee00989e2845b000421f422780022672110c0010eed0876000837a84370004a1b4217800240aa109c0010cdd08460008d8c80d30004034420f802626da0fec00104b907e60098d6a83eb004c6a841f3802626820f8c0011ff107b6000851883cb00042e641d38002333a0e4c0011ab1071e0008aa6838b000432941c1800240220dfc00114e906f60008f6a8373000476941b1802634ea0d7c0011f790666000855c832b000453d419380022a1a0c6c01313bd05ce000847c82e3004c109416f80261a2a0b5c0131209059e000940c81c7004c071416580261ed20b1c00106550586000829482b70004574415780022baa0a9c001162505460098638829f0004578413f80022c1a099c001160104be0008b38825b000458e412980022bba091c001163d04860008ade823f0004576411b80022c4208cc001168104460008b08821f0004579410380022b7207fc00115c503ee0008b2081e3000459240df80022be206ec00115fd036e000851a819b000458d40c980022c9a05fc001166d02f60008b228027000400940af808e5692056d41523c5027e0008f98813b1bb401b404b802a012a00ec01d0711021e0d0816105d501f6b12807d10220c9c00986ed063e01b404382bf013a143c3e9809f015a2fec2ca8575086a1ba4524875a815b01f411983270aba0c7c11b809d0a1e04b43e980350dda08b415e8423289a11cc0a8409f8772021a04ec08700fa0c7c11b83b9057a0c9c04f83f4810f00d403e806d046608b41938087186e013404f90be810f00d403e8f0f064e31c415e8811063e50c411b8233045a143c3e98087003217ecab586f120da0d8a043c04d195d01f65598d9f0f2e04cc8ff87990f9e204444f832700261bb418f949301be19bc03e82cb057e0d5c043864d160a19ca043c6ed0db61c9ca8a8cf317ce5b6466d86f521c63f5c0b58137212501f61938ab301be04cc6cf8799063e524c015809d195d01ae213921111f20c1c3438a79132a4fdc444882d027e20a200cc191005655a200ac019002a10c405e869080330c9418f8c2f064e2c6400a8cb1152a32ea00ac327064a01f400a8b19196232d41428584802b0eec36d8a91064a1bb403581b100da1ba474e8019002a0b4cb1c92df07e62d1c3958aad015a021c65040ad80da1bb400a83f3168e205486186a10b460aec3fa8cab066e2a8c26e9234810f100c5ce406b8e520eec00cc6ed0efa2054542877900da1b6c548873b12b627ccb09831f1d3a005478783e51ada003400c810300d614348ce82212ad25a3432780871b86250c13540878b961bb407d8bce80fb0c7c61e831f00fa31140438bc9064a0834617407d863e0c946178403133e30f2025c0ad015e01f4595804b0156036c0668bfe815f02fc02580af217e094c05680c919fe105c05883d2819302fc5cc80ad01b62ffc05587ff04224adc1ff818520b902b605680bf815602fc0648bff01ba4a5465c40dd817e012c057881701ba33fc20b872901620d7a06ec04b102e2e6405580c917fe05842f28281015e34ac4888865251e328c20482931656101c11d40c9809657dc055804d19fe178c02580af152232e49d9928507f21a8465140bf8096032405f80dbabee012a064c07d1656012c0558bff0192033672a8f4119fe07c465140c9809602fe0d78cb88097033467e80c91972201c05f8bff015e02ac5cc81e502c2362c2168f9b19f6061463c94b923aa328cac9834d06a20fdc12f804b212e153c84d40cd817e2ffc0648cb9019a33b2064c0c9017e2ffc67e80ab01b62e640b0839518f20db49ec8ca281b702ac67e80bf17fe379c48889250bca395467f8713080e1322064c0af019233fc53190be819333f40558713017e2ffc057827b1ad242fc3fc8eff0e62166c65188af18f102fe67e80af015602fc03e8b2b050a036c05696fb019233fc77f8c7881b702bc06e8cff2df6036c0b140dd815633f405f807d1656178c06e83f312ea4a143c48cb90816328a06ec0bf015e036c356819481b702fc064c0af051205dc0c881d311d2107a05fccfd015e02ac5cc80bf19fe) (ReplayFast.packedGroup 6 0x331c06680c1075204c406580e0809f007400980a3009e01c40ea8177040901c61dc8012809f033400e8cc710120a14308891510922444432801301460ee406681d502b205dc8d683a88027331c40480cd050a184448a891b109201dc6648013049a536408b814100e2032c027407780ce031c6618187019a00746638809050a184448a8849121e238448988a311fa216c12184950e9e518409a8c69131e48f49f38e210c5a014c0f0895100ee04dc9b882b125a104d61218c31056a033400e8067018e330c6638809050a184448988fd28c21d3c12184952de625442ca904e818f033400e8cc7050a090c6188141026a5bcc7da8cbf0d6e041424087d1018e057415a93cb18ca186c752816902aa301c2d780011035057600e8243198e033414288090c22244c0b6813519925bcc65f80c7095e12040a081ff0abe253c4518067092a31a44c7923d030a38840e581cd2802521c6f790ec818f090c00e8cc7019a0a1409a8cc92de632fc240855f00ce125411080c6826b033400e8cc710120a14308814103fe2454424891b0d3e004c2c481d7049a013c08b40c798d2447ca43923c809f1d3c66580cd00ce01d4663801d092a0a1476c96f31f6a244c488891512361f6435d88fd114623dc49288491262004c36f824d0b4a53640638135071e069c1a29105094a1624876816d1836330c49c804f0dc21564468852703d104d612580cd00ee01d41218c31198e20241428a6b14de500409a800b053623541ba81a318d258649dd8cc280e303340c5807103da1b3a038c0cd0316031c026806700ee01d46638809050a33240c68071198618b4b7981aa80e306d42af8cc71992033400e8285009a063433d8067261e246c487818b0216031c03b8075048630c4404849514d629bc65f848102ba50041258251030a06040388c69103a112c15a8fc1041e40d20aec01d197e12042af80cd018e019c03b8075092a29ac5378197095e05b40ae8829103a112c43f820f291e3fca0c5c04d019a019c03b8075048630c46638809003a12541428a6b14de062c664826b13fa063412780e7197e19dc33d9401032e06ac2af8481095e05b40ae800b0536112c465923d2d4231a415a90348357019c00e8cc9261e244c47e849514d629bc5a98cc3127211144774197809a42fc1d18cc900ce31a420d81e28317331c40480cd050a1844135891b049a004a0a0c0cd0752032c0338cc7101206e41358911049a21940fa80cd0752032c9bd816c826301cc6638809019a007424a8a6b14de06840988cc90282332c06083a9019605b42f2826b02bf057c4b640c1803a0334060828902ee330c44595eb0e6631a4489818b11fa15942908e4f198a091c0b641418262332403980cd003a12541428a6b03d60ea4060828902ee330c44595eb0e665bcc7da8c691226245435c86bb031623f449885670aca1b7c02a867b02da14944b34131819a00740fd83170e520ea40f58cca803b00dc65880cd02620074665814103d60ea20a0c131019a32c403688150dda00d40a0807b00ce0f141448b47068a0b4c3c78226828304c418f8c31019a32c400e8ccb0ffe0a14a089180826300dc0a083b9019a32c466494b1122a2124142813100e60c7c61880eb022a0314376890f2422011478782a906020b5426f4131819a3324a58891510920a140988116828303346588cc9296224544248067076204c60758c31063e00da043c0cd050a514c76c860b198e332c2e5872923ca1e5c549401381b600dc03381311986061c0668285198e514c48988fd002611d42b387d91f69004e1218c310dae041427c869f00260ebc9e582b501721bcc04d8f948027125403381311986061c0668285198e514c48988fd121e217c453824318d20dbc9838739109e254407480e727f60ddc1c781410dee0d140b680130356151c043854d001e332a009c69f092a331c4048a6b14de03340398077098620a40058013113a2354665833908f6196ca07413180ce090c61880cd050a09840768cbf0dae00dc2c48131240a065c34f84810b120e3c1a28d210986077418a4261909e4eec6344071909e20b442980711111090e66396dd019908161d481f58bca05b20f6c41b01960ea20dac4f901b506366dd94530fb20bb20bac1770112075204cc177040a2b0c04c8174813b17d40be401d8e52027400e8de282df1ca46f1409d892a0272098c3bb217d00760b7801d006d022e098904a803b1ca41dd8243101e00540fa86ed004a13b4b09808b003a28820b7c6cf07e6163c20b841b082205840c683bb02de172c0f681b501564b7c96a8bee836b1a7c39486250b1e162424a807d0a1e0c7c25e84af02da324420c836b014a5954334954e831b06d4009c3bb02de1b3c20d85f90d3e3a7c39e872912b610442c484a5095e036c524818d10e2136400985b30fa23cf20dac6cf082e163c20d81610822162439486990a1e2a6c25e84af036a57941dd8e9f063e2924787873d0e76180c64885b715ad06d654d807d0d9e105c20d81610e52203c3f387bd0f2e1c1c1ef8515036905be394880f0f8e05bc23341c383a609820dbce11038502660db8098852f0af466f42958c863f92149c7ff087109ee2a6827a851f129c7c0428b801233d2143c17724cd01663f7805880bf017c78542818a8a124a13fc5df06c9083e01986e48387)))) (q (q (ReplayFast.packedGroup 6 0x23478d406b871e01f4036895318c22da41c98019184d01a640683fa80b30e3c1d0826480af0834024404589be01147ea404980920ea419282c700250126192831f0a1e005401d805700920ee400c8f0f28f201aa02bc01300ce1a4496f84010752013405f8ebb189900ee192803b0026200402b81bf00ce0b8c45e89172605015e1dc803b00920c94009850f002a3c3c035810900324d041d440498a1e004201dc50f00764ca401d8057094201247b740578a1e005400886ed0092501201dc50f002a000c01d849d00221bb451091050a12015c02c8f5f0093033c024405992a606640448bad0ae6221202bc6ed0a1e00540088a210006013c18f86ef1912545404684550332049c11c403b8a1e004400a86ed063e015c5108eed1f02142477a875d09d23c146fd890d19e6115401d40578a1e004402480cf1d6a2fec78040498a1e004400a80030dda0124027d39f202e3b2425092a28093143c00885e729e2244449288df0f4e00540018049009e0ee402b90c11e0a1d5424e84c905ea13da02bc6ed0a1e00541dc8f0f0dd21d244bb8057021228842868459098a13c202bc2170c01013e287801129e2246c45f8437064a1d3c7688153002a1bb40278f0f05520654a698d6d0b3235ea024c3250a1e0044a78891b117e10dc18f81331222223c4879211002a1bb427c80030db603c4036941500920b5417c810f00ae3c3c15483030d8603e202bc3b9071e00d41e6804f8f4e0c9437681bf071e143c00a84f9063e1ba4377800301fe179c3ff82491da20e8c489891102a6044442d88fd11be0614995807904e6127498384f71b8a03ec06284c50092013c2868d7b04a6073a027c0c508d2064c1f982f5134e12849c0404987b6137c022c4a12b5900b690683f3250a4b3c20881528057127c254850f2366254c24a86ed0db60c7c55c85db00d208e41ec86351e1e099c0b083c5075a024c2e489fb0a2a48d46894025812a17440b9812480230b2c01240038dda00ac008808921c6000c02487191569000e376910f00221bb44a9802b00120224001831f1fae438c24a901f05de2794840915d069614ba008c02b0596000c008802d092a1bb439380a5221e01146fa8f20808b1bb480f8003092a118c465883d11861124192801308421bb401586890d4e0afc287807123660e3c14c913520aa3c24054935300a62634086881d021610cc0c088bd04aa0d1c09e909280231bb40088002805b000c28786ed00e246cc9f58011895e4542001c02b0596000c192801309c600aa001c6ed0db6012c00880031f022882001c6ed2c7256447eb86ed005a3ddc80f915d0056454400191570ea6015c8a24003936621fc37582090aa6000c0d08d74805b1bb45fd915080231bb48a886ed226a3c2436d804b005a28848928bfb2c72015480f8f7701a602b4054919d1d3a517c43c8057002213e4311881f119a451429f92510b3a157c26b861708fd00b637691350056128488793eb09d2455c0368e9d0a1224341dc83f080571bb436d802d008a3c3c015804b00b2013c8628f091eee01f45fd910f144200cc03786710922116c98b857104f245146ca913509d2455c4f880851d0e17f48ae8fd70b3a069c09c40598dda454437680451e1200b401586db00964314062807500e600ac376846b233a015c3118011228a14fc02c85b1047101d6062905922ae58e4ac8901f22ba051c7eb4073a7d63ecc510402b805612bc027402b80e600b4083802a80e7143c01686ed27d646cc038c6ed2a9d00b60168045808a005425e804f8dda4542022c495004900b601684951d3a1bb4192831f005a01140278a2100ce12547878045021201bc33884910a121d2c0ce823900e201cc0de813b08aa09dc2698cae80e71a9c55c954e80e305844a9826701b2137a027c02d009e01ae37680451441013e376831f064a00b424a8f0f008a042403786710922381c0d6874b2c4a08e40278a4901c5013e1c586a6805b0114376910f1bea407a015c6ed22a21b6c016804b12a600ac3768484805b1bb44a9802b05a60c7c24a915117f6013c0168f08809f1bbc287819911663db4b3b920704721fec023863113de0dfc0f2835a805b1c9c887901f224a431489a805509d252648ab8e871fad007612281f88027033400e80130a1e32fc0768495050a29ac53780771226243c48a894f109247cc9b8802d009e019c03a8071095e01cc66483bd100a238490886db1c260c1c98980a700d650f469e8b891ff901ce00e80cd0026143c65f828500ee245442491f300e6243c908831f18620c1c154827080e3033400e80130a1e32fc1428077122a21248f98073121e2384376807119920c7c618931308ea130c1dd804480e3033400e80130a1e32fc1428077122a21248f9804f00ce01d49b8802d121e23849088913129e03b436d849514d629bc40280711c260c1c98980a700d650f469e901680e30ef4009404f80ee004c0278071077901de06694b1010e3322038c01d0146004c376850f197e243c470931308ea130c1dc8044809f068400e80130a1e32fc066849514d629bc2c7858b02da3324661880529621ccc32a8913121e245447e921110924dc4016804f1862384c18380a700a60624410404f863e004e038804f002600742c780cd198e0a146658dd31836003a038c04f002600742c78cc90146) (q (ReplayFast.packedGroup 6 0x1d3203ac2fd008901ce35e80fc8007000c04f40718006070a037c0032d7101b600180aa80d7000c11640698006084202ec00303e1016600181d280af000c0e440558006071a027c0030381012e00181ae8093000c36c40458006058a021c00302ad00ee0018b7e8073000c5b2403780062f0201ac00316a100b600189c68057000c4e4401d80062e3200dc003006d00660018bc2802b000c0b481c12b8a0712009c0030032036c2828501006e00a400a80130f8a006c0b18ea5063249546df834b05a6028c04d809102c22a3a00dc3b30f8a006c3df8d4b04b9006e001801901b6141401b8015002603dc39484bd0036023c1018443073a165200dc0030032036c2808037002a1f140b18ea51a520d2c92a401980061f1412b80db1b4e0054282808300064f340b1401580061efc3dc82d10476005410980db09ba006415f8a8c80335a0c114801c802b1f143df87b905a2004c30280f71a8249b44a98d068027000c28180da8023000c06d400d9b664bb482f40038036004c18f8003018a01f4036869125be100c0068c610b4e01aa006c1f71cc9000e00a8011092a003400d801300061bb436d8d072b5a26bc1f984bd095e195c42a8727014a595402a94c5128e249c49780cf103e220449c861d098a523c9c04015803200d416c8011097a005200cc0110026006418f86ef00561154a18882713ce254c4598199047207bc31883870d220e3c78789ef0ff607941bf84568057004c3488011002a12bc18f968d0036004c00c802b01da03ac623880d25be34645ef83f308062f3402c8c528057004400a84af014a1254009801b050600ac0fb811525be003400186db05ea400c4f08ffc80570a0c06781f70229005600989a707e64b7a008c0191d3900360098019002200346de84e31e1d00360088019001a583c787838f0d22004a006c011001a004c00c831f002a00ac787838f099a172c021905e80570f6407786cd0471005608395ac802312a4008400d80fa0054ad6849f00320c7c3778b830f32123c0068017191d005603e8019063e1bbc37680390fce00ac2478015002e284426f8a3905ca0bd42088ede80570c7c00c802d00720f64787838f00fa02940098495007613342e59357064a106c015403b80061b6cb2a8b890f1900e603e831f0dd210d427d82e72b5900b603e801b00320c7c37486ed0db6033c016804b093e00e411c843509f62aa481b40398dda0c7c00c801b00260f64787838f0772033c0b78039101a11da01cc0ed01d631442d38b60805b01f424a85231421006e0098019063e006c487891b242222fc21b93bd23f60fcc200838f005a00d478782a9007204bc183813e807301f402c402d81ba037c0a7807d0555006e33c801380360064192802d19a60c7c619812d01d6004c06794d91086484401c82bd192e0b5c18287d52e2a17846664039864a004c00c801b025a033c18f8c3301d653644228865005a334c5f685e928da5c5464b880501863342016c32500320c7c00d8c33025a03ac00980cf02ce0f3a00dc3250036004c01c8849122a0c7c1928133019e0a1407683cf18760c7c1928133005a1b3ca588c38805b106c18f832502660a145e385e90c15006e01c884311c24844192801300321b1407995a3060a0c1c736935105aa131474e803b005a06fc051801a807700641548e9d1092245419280130dda033c14283cf007601f44a98c9d19c200d416980891b0100ee02e8d190c1500e6192801300323a741b9802d183206fc01a8317003603c448788050c1253c42e780c9017a01f404e402d864a00b4051801b121e09240648611100a03c41e2856e80370c7c192813301e61b1437486ef24222384ad18305060e39b49a8815305aa0aa405e84c526162afc787860702aa0eb400d402d864a03fc18f8325026603cc36286e90dde00b4987890f24222384ad183051cda4d440a982d5017a13144858d8108de4c2c55f8dfb007256b2016c31f064a04cc079849500061b6c3428927103e463c016890f24222384ad183071cda4c4c9a88153017a47bc53c84c50f461092016c32507d2048a00cc04f009200ec28780150dda0c7c37483250006004402b80450032032403482bd1832043c06885e9005a097c6bf849d2c723d7a034d68d0a1e310c17382e527c618a421a8017076a02e200cc325063e1bb4287801500760124027805700220114192831f0a1e005401d8049009e004402b80692d1a00642e58d190086310c15e87da80330a142878015064a1bb418f803b0092013c008805700d2033c37486ef0c16244448a886510924d14089811500f603941268b5b0a1a00645e3946d281230a41f9879909f60a5c4d38571011501a60678c3b01d60a14a6c8849122a182c2e58bf70ea2010c0be885500f62e4202bc07d00da032461d8a9519cd006603e831f0dde0ee40bb828900322d1c0bf8f0f031e1ef43fd404f80d2015c01d869125be19e4487891b242222fc027807d00da254c08c95e1072604a410b811a809f0fcc1c7850f002a000c3768071002201bc17a804e80df0fcc2878015063e1ba4001801107ce341c4d38f0f093a0b54b4682a90602039403740718076143c18f813f029e004402c4069901a012401d850f002a0c7c3748003019e3a24034849d0d224b7c7ef83f301ca03ac0358d07134e5a34037c50d0942) (ReplayFast.packedGroup 6 0x170c89d8a010b0e05b2001c00d00520b0415f80350612000c0029430806b0b0415f800d0052002c01a8fc303b605c412c8070806b00b416082bf003200340148359005e00d47cd8a6103a100d6160800d005200b415f802f0032002c01a8a391bf61ebc8828895229900d60e890be805f009c016c2bf005a0014273802d001a0b044a9828d001209dc657800519e6069c0008977050e0eac3b78080805b0114184800d00520b0465e80690016015c66a4019a89a003615f801906ca00240228309001a2fec66a400d857e00641b28009008a0c24161805d001600340a28cd4801b0d94004876d046605dc6578cdb2db22c344f9800c80330b0416182bf0016009c022806900ba016415b830912a607fc1188237175a0d840a6827f0fba00b45fd83610d6a193ca80882502da3b549b4828100f2080400c402d83aa00ea013c41512a5006687e8eed221e3eac0179112801f47a44a980b32d7d002e008800f058209d400589530032009c27c802b0a0226ba015c02910aa553c0d188d5107a241c11f400b80161aac33585030091002e01382c1057e003c014800b082a0162005c02b03fe009c16082bf001e00a43878275005a02dc8f480d704622eb4115803500ba01c401b87e70f061f743dd86af1eda2ec42dc81710072010c0d0805d001e00a439382c1057e365402580511efa002ca7e80831df5010e393804300973e6c7f590c11c3a42e2021c1bf161a3c44027403981ae357400d4037805201c401b87c1007206dc01dc001140242fa01cc45301a900de014860504da00dc3b08a82806f06dc0008a97154a130c5008d98806b1054013402d8056009c16082bf001e09d408e800106b20fb2015c02705820afc0078275046e1f1411a8223045e0fb40008a6912ee23c44ab80650cc617dc20a85b500de00aa013c2c1057e003c014827519e6341c65780b723d2254c0238277034e3354000956912ee0184144926b11e2064401380132d2201bc034807108a600ae03b826c804f341c657964d12a600240028cf3051a09dc1ad81a70ede1ecc000400f801e09d41b580190586553c1608855004e26bc3518927103e068c27c8010804f1404008401da3461a8a00cc2bf2b5d003e05b964d116647a44a98f4f0032003c02380890456087c20a804500ba0b0c65e827f0fba57441b0943f0e3e1714272400f816e47a4023800e803302dc8f480471bf6003e15f836480173f4c2e98faa8013254c002828d001210546a592530fba0c6ca18804723d208cc05b800d2db1001620483b312a607bc0f387dd07de00140238718800b254c18d81ef03ce1f741f7882712ca00146c18364800b204c20687990f92254c109844e8003019c000800b003201b42f0800f006a006c24a801d0d9e0fcc002401d808601b42f080cf001e00d4016802b006e2014070815f2e29003e02684cd1cba0072002c0010086567c00e800b0032033c206803b03be0014434400b8086000414280cf03060f3c00e800581d60c6c01c40018086033c021802700020014022800b1cba2da2005c043004e26b44d482850492179c0cd91770526003c488893b25c6039c35d86b90c7a223c1fe95f7010e2d9c3888872800300440028043050a002c00d84810fa2131400081790086016c02592bc80b7244446f84f5009717845d9400b800a010c142800b00962eec026805b04822e5c0508bb880b7270c021936d000a0a14404849500fa2ed42e78d4d12764634b8a9179121e244412680e701d246a43eb86bb0d72240c46f85ad0b5613dc31f805a8097060c18d8b8a8017010c00d800b11f2160a005c043000a125400585cb0bce178402580011765012e08286d70096024a005d36d050a202495e893b231a5c548bc8911049e039c07491a90fb21aec35c888f11be022c27b84f50c7e016c26280f50ad1001602180cf008600142f48e630015001600d8011000a010c0138b43134a125427c828510124af449d918d22f25c5448989110fb21aec35c824f01ce03a48d488fd11be13dc27a863f098a016c3e88475090215a45a740438132040c021806712c6083435f80ff0636048204cc04300ce20240ad85e1013204a40c180ff2bee047c3898eb30c121f5c48889250f59026602684cd1cba03fa04ac00904620d72049c0570f5d002e40492bd22f255dc067918d1226243c488891b26b21f643eb86bd0d761ae4b8a88ad1206223c46f824d049e039c07491a909ea13dc226849d0c7e022c02d85ab09ae35e446e882b010e21bc198820b00161be202dc44d00b6135c6bc88cd1056230c437852d08c9022e14c829d05ed016e02d88c308ca14ac2949224801718fc24e844d01162204043948f05ee0a741e4800b0126135c46c88cd1246230c14a88ab0285024e2d5805b12820a52045c8dd1292135c14a85aa810f223444082dd291e0bda042c1750131012618880488107451411e9118802b02ec00a407d8002460a027ca0316ea2f1201ec4bd0e8e00f425e84950966013c70d88412205013eab0934b2b060a9c30c82c110fa3e1c52190508003000472e807d0022013cb3b80470836020c00985dc81071f3c109835a80fb106c72e800100fa00440278c86800336fc000924280fb0e3c148804c80f7526cad8827d28a2068ca1694c501da1ccc8c98847022901e67eb901f22ba09ec8a240778c0a))) (q (ReplayFast.packedGroup 6 0xc005800900020d7400380130e8e1df46b78f6f1ade23d411a821c801f0034014800d0012002c0018001217e4414161908f1d1e455488f81a5209d0026004800d0956006a004c00f0026002c00380030002003416180291c6a0d740ec91ed07c6033c0104007802600c40018001000e005c00682c300520d740ec809507c659248f1952d001221e443f821b231e2324011910510a21254723401780264ae40018001002e0d72003c0310016004400682c3005207647b791e310fe23248828e470002000c01881d923c6441499292d70a4221e48c7802308ea21fc46488cd112e125485f908f209e455402981a906d2007c46d833d275e001c30b865d1f0244b4a6384d501e613fa011c003000200149f48df5214e421c8768983207500867bc8f351ebe3d2c6c28f55034a3d8200fc05306d20ab2006c0030019007614793e2802f0d6400a400b8006002a00ac09512a5004e0018005000200641b04003800a000c0088f00800700740098003076600141668011153a210400b83572746052c14593e311ea0dc42d786310029005e0098005059a000c0088a9d057e0b6c43c918f002e03148a8803f0c8e413c0dd8207003e34f200bc013000a0b340018011153a21045208355057e0b6c43c918f0766011417e8016803f551473587a8803b004c16d887f1192003c723401380060014776803107660b3415f8727221e00bc81d40038026000c1ab8001012a06ca001c00100060d8ca26801380263dbc00182f521b9004e001800114264aec1b140038112000c00880051e01000ea25801122a200441aa944b06a6001475482a710f2463c15f83b3209e01d410340018002000c0098bfb003d004e001800128960014009834906960afc1d98ea9008a0a9c17e8879231e005e00286a707ce081c76340138002002ea25800c80070004a2583470019000600b82cd0002005c014801b0016269c00283650d3e00b4004868f0d2e29a400080130036002c1b2814900060014010802302f600741a181010055007600d800b092a0004765943f0c6200741198d97184a01446574023805a269a010c0010026006c24a800b06ca000c19f8023004200740578047044a08640b58164803b00749d18840802f003439382bf00260bf4000800506960d241d1864f0362478c43c918f002e0094385853d123250fc10a82e102a22a0400d40259f0a3d6c1038ec2802f004400788412209004e00983b30089004e0098001002e011400489a6803b00748684017801a0b0c00983510002001402280090162076400b81a1004e0f9c3d48ec6802f34a42cd401380020d94002801880030d341a78000801f125400d4001868e000400d84950016003a000c00500020046005801a801f2904420400183aa003ca978000801f0014774400d802e001600280a3003500169ef80050036125425e800d063600240078e932b59003e6fa9104801b006c04882c1000a0114254801103fa041402a82df1bbe07e40b0826e800b0b2c9ef801b01360b3c25e803d092a0b04254800d220a0b6c4208df510f2207c00884f9002622cc00789ff1bf60014019819d0049004e9f18fcd11ea025c009944e801b006c25482c1097a1254022910505b621046fa8879103e00440fe84f90fa23a3400681691f9a23d42d780968067018c89d402d86ca23ac66a402b83e60b4a013c3bf092a1ab2012c3652b420d6a005c4bb005a011417e8003097a00940058f23203e3f747648e97095e3ff2005c4af004a12f4a0a8003005a0b4c005804505fa12543938027006a00cc015910f1eee37d40679544806b12f4016804505fa002c012802700060b4c24a8eed06aa017c4f283531d8100ae0158033800640ec1a98f8b13ca0d5482b402b8e4e00ba013d0e31dc600ac7ac4025800600b425e800b008a0bf45fd8727006600948718ee321a240cc013820680670b4c0448ff0805f011417e83cb040d009e01983ca804b000c25e80268017129425d803517f61c9c1f9802d008a0bf400184bd001633cc776830b004a3b2477994231d9d002e25d84bd006a2fec001802d05a600bc24a8727008a0bf4001800b221e407c82a9125007e508a005c727071e0fcc001800b20762f9c7ee9043007e04947c589e523c621e443f887b103e20ec411807a8017000c71a804505fa002c10388831006222441d803720063ff4b4a8073006621646bb8954806f081c8c78879025500d601783f3005a011417e8003097a0f9c4e28db70d12081c8c78879015a3c8a017c2f500063f7425e83f3018a0f9c016804505fa12bc25d8ffd1d2e1a22016c3b3000634a2015c0030b51009e04482d2803f279c66a401d811a3ff200cc003011d005e00182d2801b010400f91e88017011417e8659106d000e006801700060c24022845f07aa03bca3c806b0a12141c51983830881000e00680110a12002c2838057000656b200bc00d00060e7c00d400d8006002c00884f90fa2011415f82c305820064006840900161f4400b801d0a19005e00587d1001a0114730801706da54e200ec26304b609a403f8312803321544d795af2a9e341c01581a3003a0daa006c00b1e3a0e042864003805a009c022830f00d2000c0058056800700b400c800d0052002c001929f005e011415f805d05820c3c26189531bf62eb41188085116600040cf84810af2) (q (ReplayFast.packedGroup 2 0xc000835d1ade0d82003c005001a512c43382c3005207648f18879231e006c00384a70011001e00d849500060004006802906c20d74a258007000a37d442080b50eba12ec11a944917f900260018005000e3b6c0008ecd1dae260c77240078006001400c80130002005400b800b001e002400e8006802f) (ReplayFast.packedGroup 0 0x11202e000c0028019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35624 : (runProg 6 (evenMask 217) (s35624,get4 s35624 0) p35624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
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
  intro h22 h44 h48 h54 h82 h84 h86 h88 h90 h102 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3268 63),(R (R Z7260 u44 44) u82 82),(R u1 Z3 1)⟩,⟨Z676,Z4320,Z676,Z676⟩,⟨(R u22 Z1514 22),Z5155,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6316,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩⟩,⟨⟨(R Z164 u20 20),Z3496,(R (R Z7486 u54 54) u118 118),(R Z164 u20 20)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4546,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1796,(R Z5619 u102 102),Z1796,Z1796⟩,⟨(R Z2670 u20 20),Z6662,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3724,(R Z7759 u44 44),(R u79 Z343 79)⟩,⟨(R Z1150 u24 24),Z4802,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2004 104),Z5788,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z6876 u44 44) u54 54) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4000,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1383,Z5001,Z1383,Z1383⟩,⟨Z2237,Z6086,Z2237,Z2237⟩,⟨Z3123,(R Z7049 u82 82),Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R (R (R Z7292 u54 54) u82 82) u118 118),(R u65 Z29 65)⟩,⟨Z706,Z4360,Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6442 u54 54) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3572,Z7646,(R u84 Z186 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4610 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,(R Z5665 u106 106),Z1846,Z1846⟩,⟨Z2694,(R (R Z6702 u54 54) u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3771,(R (R Z7792 u54 54) u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1218 88),Z4853,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2083,(R Z5846 u106 106),Z2083,Z2083⟩,⟨Z2992,(R Z6914 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,⟨(R u90 Z1421 90),(R (R Z5022 u102 102) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2302,Z6134,Z2302,Z2302⟩,⟨(R u127 Z3165 127),Z7128,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,Z7366,(R u65 Z62 65)⟩,⟨Z722,Z4466,Z722,Z722⟩,⟨(R u88 Z1647 88),Z5470,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2545 49),(R (R Z6526 u54 54) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R (R Z7683 u54 54) u118 118),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4668 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1864,(R (R Z5718 u102 102) u106 106),Z1864,Z1864⟩,⟨(R u63 Z2820 63),(R (R Z6746 u54 54) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R (R Z7838 u54 54) u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),Z4903,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2135,Z5978,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6960,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z604,(R Z4096 u106 106),Z604,Z604⟩,⟨(R u84 Z1438 84),Z5054,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2342,(R Z6182 u82 82),Z2342,Z2342⟩,⟨Z3216,Z7159,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,Z7423,(R u65 Z116 65)⟩,⟨(R u79 Z747 79),Z4506,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1734,Z5508,Z1734,Z1734⟩,⟨(R u113 Z2621 113),(R Z6584 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3680,(R (R Z7728 u54 54) u118 118),(R (R Z298 u86 86) u102 102)⟩,⟨Z1064,Z4738,Z1064,Z1064⟩,⟨(R Z1919 u102 102),Z5746,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6835,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4958,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2204,Z6028,Z2204,Z2204⟩,⟨Z3100,(R (R Z7007 u54 54) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),Z4148,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z5129 u102 102),Z1490,Z1490⟩,⟨(R u48 Z2359 48),(R Z6230 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3250 127),(R (R (R Z7200 u54 54) u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 (R u48 Z3272 48) 63),(R Z7271 u82 82),(R u1 Z15 1)⟩,⟨Z689,Z4328,Z689,Z689⟩,⟨(R u90 Z1527 90),(R Z5162 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R Z6342 u54 54) u118 118),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩⟩,⟨⟨Z172,Z3505,(R Z7600 u44 44),Z172⟩,⟨(R u79 Z785 79),(R Z4556 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,(R Z5635 u106 106),Z1809,Z1809⟩,⟨Z2678,Z6672,Z2678,Z2678⟩⟩,⟨⟨Z353,Z3739,Z7763,Z353⟩,⟨(R u88 Z1156 88),Z4827,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2010 104),(R (R Z5799 u102 102) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R (R Z6881 u54 54) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4008,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1390,(R Z5005 u106 106),Z1390,Z1390⟩,⟨Z2276,(R (R Z6096 u54 54) u118 118),Z2276,Z2276⟩,⟨(R u63 Z3128 63),(R Z7063 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z7297,(R u65 Z34 65)⟩,⟨Z710,Z4368,Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5443,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6458,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3585,Z7651,(R u1 Z201 1)⟩,⟨Z917,(R Z4620 u102 102),Z917,Z917⟩,⟨(R u104 Z1851 104),(R (R Z5673 u102 102) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2719 49),Z6713,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3794,Z7804,(R u88 Z393 88)⟩,⟨(R u88 Z1228 88),(R Z4859 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2089,Z5866,Z2089,Z2089⟩,⟨(R u90 Z3004 90),Z6921,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z582,Z4061,Z582,Z582⟩,⟨(R u84 Z1425 84),(R Z5028 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2313,Z6146,Z2313,Z2313⟩,⟨Z3183,Z7134,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,Z7387,(R u65 Z68 65)⟩,⟨(R u15 Z728 15),Z4474,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5474 u102 102) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6546,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z256,Z3639,(R (R Z7687 u54 54) u118 118),Z256⟩,⟨(R u84 Z1006 84),Z4684,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1874,(R Z5723 u102 102),Z1874,Z1874⟩,⟨(R u127 Z2837 127),(R (R (R Z6762 u54 54) u82 82) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R (R Z7842 u54 54) u118 118),(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),Z4911,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2144,Z5992,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z6966 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z609,Z4111,Z609,Z609⟩,⟨Z1452,Z5092,Z1452,Z1452⟩,⟨Z2347,(R Z6196 u82 82),Z2347,Z2347⟩,⟨(R Z3225 u118 118),(R Z7163 u44 44),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,Z7441,(R u65 Z127 65)⟩,⟨(R u79 Z751 79),Z4516,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1754,(R Z5599 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2632 113),(R (R Z6596 u54 54) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3686,(R Z7736 u44 44),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R Z4744 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,(R (R Z5754 u102 102) u106 106),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6843 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z483 u26 26),Z3881,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1343,Z4965,Z1343,Z1343⟩,⟨(R Z2215 u47 47),Z6042,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3109,(R (R Z7025 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z643,Z4160,Z643,Z643⟩,⟨Z1494,Z5138,Z1494,Z1494⟩,⟨(R u48 Z2363 48),Z6256,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3254 127),(R Z7235 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3292 127),(R Z7282 u82 82),(R u65 Z21 65)⟩,⟨Z694,Z4340,Z694,Z694⟩,⟨(R u90 Z1533 90),(R Z5173 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6412,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩⟩,⟨⟨(R u84 Z177 84),Z3536,Z7629,(R u84 Z177 84)⟩,⟨(R u79 Z790 79),Z4578,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1815,Z5652,Z1815,Z1815⟩,⟨Z2684,(R (R (R Z6682 u44 44) u54 54) u118 118),Z2684,Z2684⟩⟩,⟨⟨(R Z375 u40 40),Z3759,Z7767,(R Z375 u40 40)⟩,⟨(R u88 Z1162 88),Z4837,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2063 104),(R Z5809 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2966,Z6891,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z544 79),Z4020,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1400,Z5011,Z1400,Z1400⟩,⟨(R (R Z2289 u106 106) u112 112),Z6108,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3140 63),Z7097,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z7333,(R u1 Z38 1)⟩,⟨Z714,Z4428,Z714,Z714⟩,⟨Z1606,(R Z5455 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6474 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7659,(R u65 Z221 65)⟩,⟨(R Z940 u20 20),Z4640,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1856 104),(R Z5708 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),Z6721,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3823,(R (R Z7813 u54 54) u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1254,(R (R Z4869 u102 102) u106 106),Z1254,Z1254⟩,⟨Z2104,Z5922,Z2104,Z2104⟩,⟨Z3018,(R Z6927 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z593,Z4074,Z593,Z593⟩,⟨Z1430,(R Z5040 u106 106),Z1430,Z1430⟩,⟨Z2327,Z6154,Z2327,Z2327⟩,⟨Z3200,(R Z7140 u44 44),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R Z7391 u44 44),(R u1 Z89 1)⟩,⟨(R u15 Z736 15),Z4484,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5486,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6562 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u22 Z267 22),Z3647,(R (R Z7695 u54 54) u118 118),(R u22 Z267 22)⟩,⟨(R u84 Z1016 84),Z4706,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨(R u127 Z2847 127),Z6780,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R (R (R Z7846 u44 44) u54 54) u118 118),(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),Z4918,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2154,Z6008,Z2154,Z2154⟩,⟨Z3073,Z6978,Z3073,Z3073⟩⟩,⟨⟨Z613,Z4120,Z613,Z613⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨(R u48 Z2351 48),(R Z6210 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3229 u118 118),Z7167,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨Z139,Z3462,(R (R Z7459 u54 54) u118 118),Z139⟩,⟨(R u79 Z757 79),(R Z4520 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),Z5605,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6612 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3703,(R Z7743 u44 44),(R u15 Z317 15)⟩,⟨(R u22 Z1082 22),Z4753,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z5760 u102 102),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨Z2912,(R Z6851 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u90 Z488 90),Z3903,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1356,(R Z4984 u106 106),Z1356,Z1356⟩,⟨Z2223,Z6062,Z2223,Z2223⟩,⟨Z3114,(R Z7030 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z648 79),Z4172,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z5143,Z1499,Z1499⟩,⟨Z2367,(R Z6276 u44 44),Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R (R (R Z7246 u54 54) u82 82) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3299 127),(R (R Z7286 u44 44) u82 82),(R u65 Z25 65)⟩,⟨Z702,(R Z4344 u106 106),Z702,Z702⟩,⟨Z1542,Z5185,Z1542,Z1542⟩,⟨(R u49 Z2515 49),(R Z6430 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z182,Z3555,(R (R Z7641 u54 54) u118 118),Z182⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4592 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,Z5660,Z1822,Z1822⟩,⟨Z2690,(R (R Z6694 u54 54) u118 118),Z2690,Z2690⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3763,(R (R Z7785 u54 54) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1181,Z4849,Z1181,Z1181⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5821 u106 106),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R Z2988 u26 26),(R Z6901 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4032,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5018,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2293 u112 112),Z6122,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,(R Z7357 u44 44),(R u1 Z42 1)⟩,⟨Z718,(R Z4444 u106 106),Z718,Z718⟩,⟨(R Z1631 u24 24),Z5462,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z6486 u54 54) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R (R Z7676 u54 54) u118 118),(R u65 Z232 65)⟩,⟨(R u84 Z951 84),(R Z4654 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1860,Z5714,Z1860,Z1860⟩,⟨(R u63 Z2808 63),(R Z6731 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R Z7833 u44 44),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),Z4882,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2130 u106 106),Z5960,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),Z6933,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z600,Z4084,Z600,Z600⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5045,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2338,(R (R Z6164 u54 54) u118 118),Z2338,Z2338⟩,⟨Z3209,Z7148,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,Z7411,(R u1 Z101 1)⟩,⟨(R u79 Z743 79),Z4492,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5491 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3666,(R (R Z7710 u54 54) u118 118),(R Z294 u86 86)⟩,⟨Z1037,Z4730,Z1037,Z1037⟩,⟨Z1911,(R Z5736 u106 106),Z1911,Z1911⟩,⟨Z2855,Z6823,Z2855,Z2855⟩⟩,⟨⟨Z459,Z3868,Z7850,Z459⟩,⟨(R u90 Z1333 90),Z4954,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2158 u44 44),Z6018,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z6990 u54 54) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z617,Z4140,Z617,Z617⟩,⟨Z1480,(R Z5120 u106 106),Z1480,Z1480⟩,⟨Z2355,(R Z6222 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z7171,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z156,Z3488,(R Z7479 u44 44),Z156⟩,⟨(R u15 Z761 15),Z4532,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1774,Z5614,Z1774,Z1774⟩,⟨Z2655,Z6628,Z2655,Z2655⟩⟩,⟨⟨(R u79 Z334 79),Z3716,Z7755,(R u79 Z334 79)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z4760,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z1977,(R Z5773 u106 106),Z1977,Z1977⟩,⟨Z2935,Z6870,Z2935,Z2935⟩⟩,⟨⟨(R u90 Z499 90),Z3980,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1369,Z4992,Z1369,Z1369⟩,⟨Z2230,Z6070,Z2230,Z2230⟩,⟨Z3119,(R (R Z7036 u54 54) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4184,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R Z5148 u102 102),Z1504,Z1504⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6292,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7253 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3269 63),(R (R (R Z7263 u54 54) u82 82) u118 118),(R u1 Z5 1)⟩,⟨Z682,Z4322,Z682,Z682⟩,⟨(R u22 Z1515 22),Z5156,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6330 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z165 u20 20),Z3498,(R (R Z7488 u54 54) u118 118),(R Z165 u20 20)⟩,⟨(R u15 Z766 15),Z4548,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1797,(R Z5623 u102 102),Z1797,Z1797⟩,⟨(R Z2671 u20 20),(R (R Z6666 u54 54) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3733,(R Z7760 u44 44),(R u79 Z344 79)⟩,⟨(R Z1151 u24 24),Z4803,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2006 104),(R Z5791 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6877 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4002,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1387,Z5002,Z1387,Z1387⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨Z3124,(R (R (R Z7051 u54 54) u82 82) u118 118),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,Z7294,(R u65 Z30 65)⟩,⟨Z707,Z4362,Z707,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5436 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6446,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3575,(R Z7647 u44 44),(R u84 Z187 84)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4612 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,Z5669,Z1848,Z1848⟩,⟨Z2700,(R (R Z6704 u54 54) u118 118),Z2700,Z2700⟩⟩,⟨⟨Z390,Z3773,Z7793,Z390⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4854,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2084,(R Z5850 u106 106),Z2084,Z2084⟩,⟨(R u90 Z2995 90),(R (R (R Z6915 u54 54) u82 82) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z567,Z4048,Z567,Z567⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5024 u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2303,Z6136,Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z7131,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R (R Z7368 u54 54) u118 118),(R u65 Z63 65)⟩,⟨Z723,Z4468,Z723,Z723⟩,⟨(R u88 Z1649 88),Z5471,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2549 49),(R (R Z6528 u54 54) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3632,Z7684,Z244⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4670 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1868,(R Z5719 u102 102),Z1868,Z1868⟩,⟨(R u63 Z2824 63),Z6747,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z429,Z3843,Z7839,Z429⟩,⟨(R u90 Z1268 90),Z4906,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2141,Z5982,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z6961,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z605,Z4097,Z605,Z605⟩,⟨Z1439,Z5055,Z1439,Z1439⟩,⟨Z2343,(R Z6184 u82 82),Z2343,Z2343⟩,⟨Z3219,Z7160,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,Z7424,(R u65 Z117 65)⟩,⟨(R u79 Z748 79),Z4508,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,Z5588,Z1735,Z1735⟩,⟨(R u113 Z2622 113),Z6586,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3682,(R (R Z7730 u54 54) u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨Z1065,Z4740,Z1065,Z1065⟩,⟨(R Z1920 u102 102),Z5750,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6837 u54 54) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z477,Z3878,Z477,Z477⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4959 u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6030,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3105,Z7012,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z630 15),Z4152,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z5135,Z1491,Z1491⟩,⟨(R u48 Z2360 48),(R Z6232 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3251 127),(R (R (R Z7225 u54 54) u82 82) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3273 63),(R (R Z7278 u44 44) u82 82),(R u1 Z18 1)⟩,⟨Z690,Z4332,Z690,Z690⟩,⟨Z1529,(R Z5163 u102 102),Z1529,Z1529⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z6344 u54 54) u118 118),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩⟩,⟨⟨(R u84 Z173 84),Z3506,(R (R Z7603 u54 54) u118 118),(R u84 Z173 84)⟩,⟨(R u79 Z786 79),(R Z4564 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,(R Z5636 u106 106),Z1812,Z1812⟩,⟨Z2681,(R Z6674 u44 44),Z2681,Z2681⟩⟩,⟨⟨Z354,Z3741,(R (R Z7764 u54 54) u118 118),Z354⟩,⟨(R u88 Z1158 88),Z4828,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,(R (R Z5800 u102 102) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R (R Z6883 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4012,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,Z5006,Z1392,Z1392⟩,⟨Z2277,Z6098,Z2277,Z2277⟩,⟨(R u63 Z3137 63),(R (R Z7066 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z7298,Z35⟩,⟨Z711,Z4422,Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6460,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3586,Z7654,(R u1 Z206 1)⟩,⟨Z934,(R Z4624 u106 106),Z934,Z934⟩,⟨Z1852,(R Z5679 u102 102),Z1852,Z1852⟩,⟨(R u113 Z2738 113),(R Z6714 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3797,(R (R Z7806 u54 54) u118 118),(R u104 Z394 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4865,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2090,Z5882,Z2090,Z2090⟩,⟨(R u90 Z3006 90),Z6922,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z587 u44 44),Z4062,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1426,(R Z5029 u106 106),Z1426,Z1426⟩,⟨(R Z2318 u47 47),Z6148,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3189,(R (R Z7135 u54 54) u118 118),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,(R Z7388 u44 44),(R u65 Z70 65)⟩,⟨(R u15 Z731 15),Z4476,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6548,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3641,Z7691,(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4692,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1879,(R Z5724 u102 102),Z1879,Z1879⟩,⟨(R u127 Z2840 127),Z6764,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R Z7843 u44 44),(R u65 Z441 65)⟩,⟨(R u90 Z1318 90),(R Z4912 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R Z6969 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z610,Z4112,Z610,Z610⟩,⟨Z1464,(R Z5093 u102 102),Z1464,Z1464⟩,⟨Z2348,(R Z6198 u82 82),Z2348,Z2348⟩,⟨Z3226,(R Z7164 u44 44),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R (R Z7442 u54 54) u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z752 79),(R Z4517 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5600,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2633 113),Z6598,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7737,(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),Z4748,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,(R Z5756 u102 102),Z1931,Z1931⟩,⟨(R u88 Z2903 88),Z6844,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z484 u26 26),Z3883,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1344,Z4981,Z1344,Z1344⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨Z3111,(R Z7027 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z645 79),(R Z4162 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z5139 u102 102),Z1495,Z1495⟩,⟨(R u48 Z2364 48),Z6260,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3255 127),(R (R (R Z7236 u54 54) u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3294 127),(R (R Z7283 u44 44) u82 82),(R u65 Z22 65)⟩,⟨Z695,(R Z4341 u106 106),Z695,Z695⟩,⟨Z1536,(R Z5175 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6414,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z178,Z3538,(R (R Z7630 u54 54) u118 118),Z178⟩,⟨(R u79 Z792 79),Z4580,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5653,Z1817,Z1817⟩,⟨Z2687,(R (R (R Z6684 u44 44) u54 54) u118 118),Z2687,Z2687⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3760,(R (R Z7768 u54 54) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1167,Z4838,Z1167,Z1167⟩,⟨(R u104 Z2066 104),(R Z5810 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2977,(R Z6896 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z545 79),(R Z4024 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1401,(R Z5012 u102 102),Z1401,Z1401⟩,⟨(R (R Z2290 u106 106) u112 112),Z6110,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z7105 u54 54) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R (R Z7351 u54 54) u118 118),(R u1 Z39 1)⟩,⟨Z715,Z4432,Z715,Z715⟩,⟨(R Z1627 u24 24),Z5456,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6476 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,(R (R Z7665 u54 54) u118 118),(R u65 Z225 65)⟩,⟨(R Z941 u20 20),Z4644,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1857 104),Z5709,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),(R Z6726 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3826,Z7814,Z406⟩,⟨(R Z1256 u26 26),(R Z4871 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2107,Z5930,Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z6929,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z594,Z4076,Z594,Z594⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5041 u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨(R Z3201 u54 54),Z7141,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z7394,(R u1 Z91 1)⟩,⟨(R u15 Z738 15),(R Z4486 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5487,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6564 u54 54) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z269,Z3649,(R Z7700 u44 44),Z269⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4708,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z6782,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R Z7847 u44 44),(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),Z4919,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2155,(R Z6010 u44 44),Z2155,Z2155⟩,⟨Z3082,Z6979,Z3082,Z3082⟩⟩,⟨⟨Z614,Z4130,Z614,Z614⟩,⟨Z1471,Z5116,Z1471,Z1471⟩,⟨(R u48 Z2352 48),(R Z6212 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3232 63),(R (R Z7168 u54 54) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R (R Z7466 u54 54) u118 118),Z141⟩,⟨Z758,Z4524,Z758,Z758⟩,⟨(R (R Z1763 u102 102) u106 106),Z5607,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2645,(R (R Z6622 u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z320 15),Z3704,Z7744,(R u15 Z320 15)⟩,⟨(R u22 Z1084 22),Z4757,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1946 u40 40),Z5763,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6854 u54 54) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3971,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1364,Z4988,Z1364,Z1364⟩,⟨Z2224,Z6064,Z2224,Z2224⟩,⟨Z3116,(R (R Z7032 u54 54) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z656 79),Z4178,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z5145,Z1500,Z1500⟩,⟨Z2368,Z6280,Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R Z7248 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3316 u112 112),(R (R (R Z7288 u54 54) u82 82) u118 118),(R u65 Z26 65)⟩,⟨Z703,Z4348,Z703,Z703⟩,⟨(R u90 Z1545 90),Z5186,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2518 49),(R Z6432 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3559,Z7642,(R u84 Z183 84)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4596 u102 102) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R u84 Z2691 84),(R (R Z6696 u54 54) u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z380,Z3764,(R Z7787 u44 44),Z380⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4850 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5840 u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z2989 u26 26),(R Z6907 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4038,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5019,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6124,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3162 127),(R (R Z7116 u54 54) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R (R Z7360 u54 54) u118 118),(R u1 Z43 1)⟩,⟨Z719,Z4448,Z719,Z719⟩,⟨(R u88 Z1643 88),Z5463,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2541,Z6490,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z233 65),Z3617,Z7677,(R u65 Z233 65)⟩,⟨(R u84 Z952 84),(R Z4656 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1861 104),Z5715,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2811 63),Z6738,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3831,(R (R (R Z7835 u44 44) u54 54) u118 118),(R u1 Z421 1)⟩,⟨(R u90 Z1262 90),(R Z4886 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2131 u106 106),(R Z5964 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),Z6935,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z601,(R Z4086 u102 102),Z601,Z601⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5046,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨Z3210,(R (R Z7150 u54 54) u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,Z7412,(R u1 Z103 1)⟩,⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1723,(R Z5492 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2606 49),Z6578,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3668,(R Z7724 u44 44),(R Z295 u102 102)⟩,⟨Z1038,Z4732,Z1038,Z1038⟩,⟨Z1912,(R Z5737 u106 106),Z1912,Z1912⟩,⟨Z2859,(R (R Z6827 u54 54) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z460,Z3873,(R (R Z7851 u54 54) u118 118),Z460⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4955,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2159 u44 44),(R (R Z6022 u54 54) u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6996 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,⟨Z1481,Z5125,Z1481,Z1481⟩,⟨Z2356,(R (R (R Z6225 u54 54) u82 82) u118 118),Z2356,Z2356⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7172 u54 54) u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨Z159,Z3489,(R (R (R Z7481 u44 44) u54 54) u118 118),Z159⟩,⟨(R u48 (R u15 Z762 15) 48),Z4534,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨Z2658,(R Z6654 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z335 79),Z3718,Z7756,(R u79 Z335 79)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z4761 u106 106),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z1989,Z5776,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z6872 u54 54) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3990,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1370,(R Z4993 u102 102),Z1370,Z1370⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨Z3120,(R Z7043 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z660 79),Z4186,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1508 22),(R Z5150 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6298,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7254 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u48 Z3270 48) 63),(R Z7268 u82 82),(R u1 Z9 1)⟩,⟨Z686,Z4324,Z686,Z686⟩,⟨Z1516,(R (R Z5158 u102 102) u106 106),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6334,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z166 u20 20),Z3500,Z7591,(R Z166 u20 20)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4550,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1799,(R Z5624 u102 102),Z1799,Z1799⟩,⟨(R Z2672 u20 20),(R (R Z6668 u54 54) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3735,(R (R (R Z7761 u44 44) u54 54) u118 118),(R u79 Z346 79)⟩,⟨(R Z1153 u24 24),(R Z4806 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2007 104),(R (R Z5796 u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R (R Z6879 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4004,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1388,(R Z5003 u102 102),Z1388,Z1388⟩,⟨Z2240,(R (R Z6093 u54 54) u118 118),Z2240,Z2240⟩,⟨(R u63 Z3126 63),Z7058,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,Z7295,(R u65 Z31 65)⟩,⟨Z708,Z4364,Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5441,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6454,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z189,Z3578,Z7648,Z189⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4616 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1849 104),Z5670,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2712 49),Z6706,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3774,(R (R Z7794 u54 54) u118 118),(R u88 Z391 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4857,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2086,(R Z5851 u106 106),Z2086,Z2086⟩,⟨(R u90 Z2998 90),(R Z6916 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z573,Z4049,Z573,Z573⟩,⟨(R u90 Z1423 90),(R Z5026 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2304,Z6138,Z2304,Z2304⟩,⟨Z3175,(R Z7132 u44 44),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R Z7383 u44 44),(R u65 Z65 65)⟩,⟨(R u15 Z726 15),Z4470,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1655,Z5472,Z1655,Z1655⟩,⟨(R u49 Z2550 49),Z6536,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3633,(R (R Z7685 u54 54) u118 118),Z247⟩,⟨(R u84 Z1004 84),(R Z4672 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z5720 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6754 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R (R Z7840 u54 54) u118 118),(R u65 Z434 65)⟩,⟨Z1287,Z4908,Z1287,Z1287⟩,⟨Z2142,Z5984,Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z6962,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z606,Z4104,Z606,Z606⟩,⟨(R u84 Z1440 84),Z5056,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2344,(R Z6188 u82 82),Z2344,Z2344⟩,⟨Z3222,(R (R Z7161 u54 54) u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R (R Z7432 u54 54) u118 118),(R u65 Z118 65)⟩,⟨(R u79 Z749 79),Z4510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1736,(R Z5591 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2623 113),Z6588,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z300,Z3683,(R (R Z7732 u54 54) u118 118),Z300⟩,⟨(R Z1070 u86 86),Z4741,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1922 u102 102),Z5751,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6839,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R Z480 u26 26),Z3879,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4963,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6036 u82 82),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3107,(R (R Z7014 u54 54) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z632 15),(R Z4154 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1492,Z5136,Z1492,Z1492⟩,⟨(R u48 Z2361 48),Z6244,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3252 127),(R Z7229 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u48 Z3274 48) 63),(R Z7279 u82 82),(R u65 Z19 65)⟩,⟨Z692,(R Z4334 u102 102),Z692,Z692⟩,⟨Z1530,(R Z5164 u102 102),Z1530,Z1530⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6346,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩⟩,⟨⟨(R u84 Z175 84),Z3525,(R (R Z7621 u54 54) u118 118),(R u84 Z175 84)⟩,⟨(R u79 Z787 79),Z4568,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1813,(R Z5637 u106 106),Z1813,Z1813⟩,⟨(R u84 Z2682 84),(R Z6678 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z364,Z3756,Z7765,Z364⟩,⟨(R u88 Z1159 88),(R Z4831 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R (R Z5801 u102 102) u106 106),Z2029,Z2029⟩,⟨Z2961,(R Z6884 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z539 79),(R Z4014 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1393,Z5009,Z1393,Z1393⟩,⟨Z2278,(R Z6102 u82 82),Z2278,Z2278⟩,⟨(R u63 Z3138 63),Z7067,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,(R (R Z7305 u54 54) u118 118),(R u1 Z36 1)⟩,⟨Z712,Z4424,Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5452,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6470,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R Z7655 u44 44),(R u1 Z207 1)⟩,⟨(R Z938 u20 20),Z4628,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1853,(R Z5690 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2739 113),Z6715,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3799,(R (R (R Z7810 u44 44) u54 54) u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1235,Z4866,Z1235,Z1235⟩,⟨Z2093,(R Z5886 u82 82),Z2093,Z2093⟩,⟨(R u90 Z3009 90),Z6923,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z588 u44 44),Z4063,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1428 84),Z5034,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2319 u47 47),(R Z6150 u44 44),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3198 u54 54),Z7136,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3399,(R Z7389 u44 44),(R Z87 u82 82)⟩,⟨(R u15 Z732 15),(R Z4478 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6552 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z262,Z3642,(R Z7692 u44 44),Z262⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4700,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1885,(R Z5725 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2841 127),Z6769,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R (R (R Z7844 u44 44) u54 54) u118 118),(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R Z4914 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2146,Z6000,Z2146,Z2146⟩,⟨Z3068,Z6972,Z3068,Z3068⟩⟩,⟨⟨Z611,Z4116,Z611,Z611⟩,⟨Z1468,Z5094,Z1468,Z1468⟩,⟨(R u48 Z2349 48),(R Z6200 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3227 u118 118),(R (R (R Z7165 u44 44) u54 54) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z7449,(R u65 Z129 65)⟩,⟨(R u79 Z753 79),(R Z4518 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5601 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6600,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3697,(R (R Z7739 u54 54) u118 118),(R u15 Z309 15)⟩,⟨Z1075,Z4749,Z1075,Z1075⟩,⟨Z1933,(R Z5758 u102 102),Z1933,Z1933⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6846 u54 54) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z485 u26 26),Z3884,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1349,(R Z4982 u102 102),Z1349,Z1349⟩,⟨Z2218,Z6054,Z2218,Z2218⟩,⟨Z3112,(R Z7028 u44 44),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),(R Z4164 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z5140,Z1496,Z1496⟩,⟨Z2365,Z6264,Z2365,Z2365⟩,⟨(R u127 Z3256 127),(R Z7239 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3295 127),(R (R Z7284 u44 44) u82 82),(R u65 Z23 65)⟩,⟨Z696,(R Z4342 u106 106),Z696,Z696⟩,⟨(R u90 Z1538 90),(R Z5176 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2511 49),Z6416,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3542,(R (R Z7632 u54 54) u118 118),(R u84 Z179 84)⟩,⟨(R Z810 u112 112),Z4584,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1818,(R Z5654 u102 102),Z1818,Z1818⟩,⟨(R u84 Z2688 84),(R Z6686 u44 44),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3761,(R Z7782 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨Z1168,Z4839,Z1168,Z1168⟩,⟨(R u104 Z2075 104),(R Z5815 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2986,Z6897,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),Z4028,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5014 u106 106),Z1404,Z1404⟩,⟨(R (R Z2291 u106 106) u112 112),Z6118,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3152 127),Z7108,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7353,(R u1 Z40 1)⟩,⟨Z716,(R Z4436 u102 102),Z716,Z716⟩,⟨Z1629,(R Z5457 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6478,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,Z7674,(R u65 Z226 65)⟩,⟨(R u84 Z948 84),Z4648,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1858,(R Z5710 u106 106),Z1858,Z1858⟩,⟨(R Z2750 u118 118),(R (R Z6729 u54 54) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3827,(R (R Z7815 u54 54) u118 118),(R u1 Z411 1)⟩,⟨(R Z1257 u26 26),(R Z4874 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2108,Z5954,Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R (R Z6930 u54 54) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z595,Z4078,Z595,Z595⟩,⟨(R u90 Z1432 90),Z5042,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2329,Z6158,Z2329,Z2329⟩,⟨(R Z3202 u54 54),(R (R Z7143 u54 54) u118 118),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R (R Z7395 u54 54) u118 118),(R u1 Z92 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4488 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6566,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z275,Z3651,(R (R Z7703 u54 54) u118 118),Z275⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z1896,(R Z5733 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R (R Z6791 u54 54) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R (R (R Z7848 u44 44) u54 54) u118 118),(R u65 Z452 65)⟩,⟨(R u90 Z1327 90),Z4920,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2156,(R Z6012 u44 44),Z2156,Z2156⟩,⟨Z3086,(R (R Z6980 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z615,Z4132,Z615,Z615⟩,⟨Z1478,Z5117,Z1478,Z1478⟩,⟨Z2353,(R (R Z6214 u44 44) u82 82),Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z7169,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z146,Z3465,Z7475,Z146⟩,⟨(R u15 Z759 15),(R Z4526 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z5608 u102 102),Z1765,Z1765⟩,⟨Z2647,(R (R Z6624 u54 54) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z328 79),Z3706,(R (R Z7746 u54 54) u118 118),(R u79 Z328 79)⟩,⟨(R u22 Z1093 22),Z4758,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5769 u106 106),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u49 Z2921 49),(R (R Z6861 u54 54) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,⟨Z1366,Z4990,Z1366,Z1366⟩,⟨Z2225,Z6066,Z2225,Z2225⟩,⟨Z3117,Z7033,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z657 79),Z4180,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1502 22),Z5146,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2384,(R (R Z6286 u54 54) u118 118),Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z7251 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R Z7289 u82 82),(R u65 Z27 65)⟩,⟨Z704,Z4352,Z704,Z704⟩,⟨(R Z1550 u86 86),Z5190,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3560,Z7643,(R u84 Z184 84)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4600 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1834,Z5662,Z1834,Z1834⟩,⟨(R u84 Z2692 84),Z6698,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3765,(R Z7788 u44 44),(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4851,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5844 u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z2990 u26 26),(R Z6908 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4040,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5020,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7117,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,Z7361,(R u1 Z44 1)⟩,⟨Z720,Z4452,Z720,Z720⟩,⟨Z1645,(R Z5464 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2543 49),Z6492,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R Z7679 u44 44),(R u65 Z237 65)⟩,⟨Z969,(R Z4662 u106 106),Z969,Z969⟩,⟨(R u104 Z1862 104),Z5716,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2814 63),Z6742,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3832,(R Z7836 u44 44),(R u1 Z423 1)⟩,⟨(R u90 Z1264 90),(R Z4887 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2133 u106 106),Z5968,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z6936,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z602,(R Z4088 u102 102),Z602,Z602⟩,⟨(R u90 Z1436 90),Z5048,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2340,Z6168,Z2340,Z2340⟩,⟨Z3213,Z7151,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z7413,(R u1 Z104 1)⟩,⟨(R u79 Z745 79),Z4502,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1729,(R Z5493 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2607 49),Z6580,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3670,(R (R (R Z7725 u44 44) u54 54) u118 118),(R (R Z296 u86 86) u102 102)⟩,⟨Z1049,Z4733,Z1049,Z1049⟩,⟨Z1913,Z5742,Z1913,Z1913⟩,⟨(R (R Z2880 u40 40) u54 54),Z6828,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z463,Z3874,(R (R Z7852 u54 54) u118 118),Z463⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4956,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2162 u44 44),(R (R Z6024 u54 54) u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3096 u44 44),Z6997,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4144,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1482,Z5127,Z1482,Z1482⟩,⟨Z2357,(R (R (R Z6226 u54 54) u82 82) u118 118),Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R (R (R Z7186 u54 54) u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3493,(R (R Z7484 u54 54) u118 118),(R Z162 u20 20)⟩,⟨(R u15 Z763 15),Z4536,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨Z2664,(R Z6656 u44 44),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3719,(R (R Z7757 u54 54) u118 118),(R u79 Z340 79)⟩,⟨Z1129,Z4766,Z1129,Z1129⟩,⟨(R (R Z2001 u40 40) u47 47),Z5786,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2943 113),Z6873,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3992,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1381,(R Z4995 u106 106),Z1381,Z1381⟩,⟨Z2235,(R Z6082 u44 44),Z2235,Z2235⟩,⟨Z3121,(R Z7047 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z669,Z4188,Z669,Z669⟩,⟨(R u22 Z1509 22),Z5152,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6302,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R (R (R Z7255 u54 54) u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3271 63),(R (R (R Z7270 u54 54) u82 82) u118 118),(R u1 Z12 1)⟩,⟨Z688,Z4326,Z688,Z688⟩,⟨(R u22 Z1520 22),(R Z5160 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6338,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z167 u20 20),Z3503,(R (R Z7595 u54 54) u118 118),(R Z167 u20 20)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4552,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨(R Z2673 u20 20),Z6670,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z349,Z3738,(R Z7762 u44 44),Z349⟩,⟨(R Z1154 u24 24),Z4812,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2009 104),(R (R Z5797 u102 102) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4006,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1389,Z5004,Z1389,Z1389⟩,⟨Z2241,(R (R Z6094 u54 54) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z7062,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,Z7296,(R u65 Z32 65)⟩,⟨Z709,Z4366,Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5442,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6456,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3579,(R (R Z7650 u54 54) u118 118),(R u1 Z200 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4618 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z1850 104),Z5671,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2717 49),(R (R Z6710 u54 54) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3793,(R (R Z7796 u54 54) u118 118),(R u104 Z392 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4858,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2087,(R Z5852 u106 106),Z2087,Z2087⟩,⟨Z3002,Z6917,Z3002,Z3002⟩⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,⟨(R u90 Z1424 90),(R Z5027 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2312,Z6140,Z2312,Z2312⟩,⟨Z3177,Z7133,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,(R (R Z7386 u54 54) u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z727 15),Z4472,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z5473 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3637,Z7686,(R u22 Z250 22)⟩,⟨(R u84 Z1005 84),Z4676,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1873,(R Z5722 u102 102),Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R (R Z6759 u44 44) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,Z7841,(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),Z4910,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2143,Z5990,Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z6965,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z607,Z4109,Z607,Z607⟩,⟨Z1447,Z5091,Z1447,Z1447⟩,⟨Z2345,(R Z6194 u82 82),Z2345,Z2345⟩,⟨(R Z3224 u118 118),Z7162,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,Z7438,(R u65 Z126 65)⟩,⟨(R u79 Z750 79),Z4512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1737,Z5598,Z1737,Z1737⟩,⟨(R u113 Z2624 113),(R (R Z6594 u54 54) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3684,Z7735,(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R Z4742 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1923,Z5752,Z1923,Z1923⟩,⟨(R u88 Z2892 88),Z6842,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z482 u26 26),Z3880,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1341,Z4964,Z1341,Z1341⟩,⟨(R (R Z2214 u44 44) u47 47),Z6040,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3108,Z7023,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R Z4156 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,Z5137,Z1493,Z1493⟩,⟨(R u48 Z2362 48),Z6248,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3253 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3291 127),(R (R (R Z7281 u54 54) u82 82) u118 118),(R u65 Z20 65)⟩,⟨Z693,(R Z4336 u102 102),Z693,Z693⟩,⟨(R u90 Z1532 90),Z5166,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6402,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩⟩,⟨⟨Z176,Z3528,(R (R (R Z7625 u44 44) u54 54) u118 118),Z176⟩,⟨(R u79 Z789 79),Z4572,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1814,Z5650,Z1814,Z1814⟩,⟨(R u84 Z2683 84),(R (R (R Z6681 u44 44) u54 54) u118 118),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R Z374 u24 24),Z3758,(R (R Z7766 u54 54) u118 118),(R Z374 u24 24)⟩,⟨(R u88 Z1161 88),Z4836,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2062 104),(R Z5802 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2965,Z6889,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z543 79),(R Z4016 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,Z5010,Z1394,Z1394⟩,⟨Z2288,(R Z6104 u82 82),Z2288,Z2288⟩,⟨(R u63 Z3139 63),(R (R Z7080 u54 54) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,(R (R Z7330 u54 54) u118 118),(R u1 Z37 1)⟩,⟨Z713,Z4426,Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5454,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6472,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3591,Z7657,(R u1 Z213 1)⟩,⟨(R Z939 u20 20),Z4632,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1855 104),Z5705,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2743 113),Z6718,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3800,(R Z7811 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1247,Z4867,Z1247,Z1247⟩,⟨Z2102,Z5914,Z2102,Z2102⟩,⟨(R Z3012 u106 106),Z6926,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4064,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u84 Z1429 84),(R Z5039 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2326,(R Z6152 u44 44),Z2326,Z2326⟩,⟨(R Z3199 u54 54),Z7139,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨Z88,Z3410,(R (R (R Z7390 u44 44) u54 54) u118 118),Z88⟩,⟨(R u15 Z735 15),(R Z4480 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5481 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6558,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u22 Z263 22),Z3644,Z7693,(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4704,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1887,Z5729,Z1887,Z1887⟩,⟨(R u127 Z2846 127),(R (R Z6777 u54 54) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R Z7845 u44 44),(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),Z4915,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2153,Z6006,Z2153,Z2153⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩,⟨⟨Z612,Z4118,Z612,Z612⟩,⟨Z1469,(R Z5095 u106 106),Z1469,Z1469⟩,⟨(R u48 Z2350 48),(R Z6204 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3228 u118 118),(R Z7166 u44 44),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R (R Z7451 u54 54) u118 118),(R u65 Z130 65)⟩,⟨(R u79 Z755 79),(R Z4519 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),Z5602,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2635 113),Z6608,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3699,Z7742,(R u15 Z314 15)⟩,⟨(R u22 Z1081 22),Z4750,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1942,(R Z5759 u102 102),Z1942,Z1942⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6847,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,⟨Z1355,Z4983,Z1355,Z1355⟩,⟨Z2219,Z6056,Z2219,Z2219⟩,⟨Z3113,(R (R (R Z7029 u44 44) u54 54) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z647 79),Z4168,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5141 u106 106),Z1497,Z1497⟩,⟨Z2366,Z6272,Z2366,Z2366⟩,⟨(R u127 Z3257 127),(R (R Z7243 u44 44) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3297 127),(R (R (R (R Z7285 u44 44) u54 54) u82 82) u118 118),(R u65 Z24 65)⟩,⟨Z697,(R Z4343 u106 106),Z697,Z697⟩,⟨(R u90 Z1539 90),(R Z5177 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2514 49),Z6426,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3553,Z7633,(R u84 Z181 84)⟩,⟨Z811,Z4588,Z811,Z811⟩,⟨Z1821,Z5655,Z1821,Z1821⟩,⟨(R u84 Z2689 84),(R Z6688 u44 44),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3762,Z7783,(R (R Z378 u24 24) u40 40)⟩,⟨Z1171,Z4848,Z1171,Z1171⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5820 u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R Z2987 u26 26),(R (R Z6899 u54 54) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4030,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨(R Z2292 u106 106),Z6120,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3153 127),Z7112,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7356,(R u1 Z41 1)⟩,⟨Z717,Z4440,Z717,Z717⟩,⟨(R Z1630 u24 24),Z5461,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2538 113),Z6482,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,Z7675,(R u65 Z227 65)⟩,⟨(R u84 Z950 84),(R Z4652 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨Z2806,Z6730,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R (R Z7817 u54 54) u118 118),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),(R Z4875 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2122,Z5958,Z2122,Z2122⟩,⟨(R u63 Z3035 63),Z6931,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨(R u90 Z1433 90),Z5044,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2330,(R (R Z6162 u54 54) u118 118),Z2330,Z2330⟩,⟨(R Z3203 u54 54),(R Z7147 u44 44),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R (R Z7397 u54 54) u118 118),(R u1 Z100 1)⟩,⟨(R u79 Z742 79),Z4490,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z284,Z3661,Z7708,Z284⟩,⟨(R u22 Z1025 22),Z4728,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1897,(R Z5735 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6808,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z455,Z3866,(R (R Z7849 u54 54) u118 118),Z455⟩,⟨(R u90 Z1330 90),Z4953,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2157 u44 44),Z6014,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3089,Z6981,Z3089,Z3089⟩⟩,⟨⟨Z616,Z4138,Z616,Z616⟩,⟨Z1479,(R Z5118 u102 102),Z1479,Z1479⟩,⟨Z2354,(R (R Z6216 u44 44) u82 82),Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R (R Z7170 u54 54) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z152,Z3467,(R (R Z7477 u54 54) u118 118),Z152⟩,⟨(R u15 Z760 15),(R Z4528 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R Z5610 u106 106),Z1770,Z1770⟩,⟨Z2652,Z6626,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z331 79),Z3710,(R Z7754 u44 44),(R u79 Z331 79)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R Z4759 u102 102),(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5772 u106 106),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u49 Z2932 49),(R Z6869 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3978,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1367,Z4991,Z1367,Z1367⟩,⟨Z2229,Z6068,Z2229,Z2229⟩,⟨Z3118,(R (R Z7034 u54 54) u118 118),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z658 79),Z4182,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5147,Z1503,Z1503⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6288 u54 54) u118 118),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R (R (R Z7290 u54 54) u82 82) u118 118),(R u65 Z28 65)⟩,⟨Z705,Z4358,Z705,Z705⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6438,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z185,Z3561,Z7644,Z185⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4604 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5663 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2693 84),Z6700,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u104 Z383 104),Z3767,(R (R (R Z7789 u44 44) u54 54) u118 118),(R u104 Z383 104)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4852 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5845 u106 106),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R Z2991 u26 26),(R (R Z6912 u44 44) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z562,Z4044,Z562,Z562⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5021 u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7126 u54 54) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R Z7365 u44 44),(R u1 Z45 1)⟩,⟨Z721,Z4460,Z721,Z721⟩,⟨(R u88 Z1646 88),(R Z5466 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2544 49),Z6494,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3619,(R (R (R Z7680 u44 44) u54 54) u118 118),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4664 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z1863 104),(R Z5717 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),Z6744,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3837,Z7837,(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),Z4897,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2134 u106 106),Z5970,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z6944 u54 54) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z603,Z4092,Z603,Z603⟩,⟨(R u84 Z1437 84),Z5050,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2341,(R Z6172 u82 82),Z2341,Z2341⟩,⟨Z3215,(R Z7158 u44 44),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,Z7414,(R u65 Z115 65)⟩,⟨(R u79 Z746 79),Z4504,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1730,Z5506,Z1730,Z1730⟩,⟨(R u49 Z2610 49),(R Z6582 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3672,Z7727,(R (R Z297 u86 86) u102 102)⟩,⟨Z1063,Z4736,Z1063,Z1063⟩,⟨(R Z1918 u102 102),Z5744,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6834 u44 44),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨(R u90 Z1337 90),(R Z4957 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨Z3099,(R (R Z6999 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4146,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1483,Z5128,Z1483,Z1483⟩,⟨Z2358,(R (R (R Z6228 u54 54) u82 82) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7191 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z163,Z3495,Z7485,Z163⟩,⟨(R u15 Z764 15),Z4544,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1791,(R (R Z5618 u102 102) u106 106),Z1791,Z1791⟩,⟨(R Z2669 u20 20),Z6660,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3722,Z7758,(R u79 Z341 79)⟩,⟨Z1141,Z4767,Z1141,Z1141⟩,⟨(R (R Z2002 u40 40) u47 47),Z5787,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2946 113),(R Z6875 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,⟨Z1382,Z4999,Z1382,Z1382⟩,⟨Z2236,(R Z6084 u44 44),Z2236,Z2236⟩,⟨Z3122,(R (R Z7048 u44 44) u82 82),Z3122,Z3122⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨Z1510,Z5154,Z1510,Z1510⟩,⟨(R (R Z2399 u102 102) u106 106),Z6310,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7256 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35624 ok35624)
