import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s38306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 7674674278363839266836) (lf 57349)) (node (lf 57727112241161) (lf 900819985864507408) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 123156979679278) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 1117002666804346952) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 103366441533496) (lf 9887797112474035109892)) (node (lf 64325255864371) (lf 1135024762163740688) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 8855401021365870575662) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 1080987070099226708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 116561319460916) (lf 13959364688) (lf 1761431)) (node (lf 102816351084699) (lf 9150449837458353291292) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 1117009263874179124) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105000128700) (lf 14966669354) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 778273) (lf 131956429316208) (lf 778273) (lf 778273)) (node (lf 113812943986823) (lf 7379535391378320605224) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 123157785182266) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 101160975794184) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3539285) (lf 97867675353126) (lf 1597587)) (node (lf 12550758539) (lf 123157785034768) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 7379535394676855488558) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194665) (lf 8855419050058031251528) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 3473791) (lf 891813887195267128) (lf 1140973577)) (node (lf 31339772796951) (lf 7379454319987958022172) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269653364884) (lf 963870381587218484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306077753) (lf 105013293342740) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378251) (lf 927848738507571264) (lf 134155183489116) (lf 1946378251)) (node (lf 68723839311901) (lf 8043708243428550230044) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 7379562420672666271798) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 122608163848252) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 123155771523088) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 9298023796645367906344) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 7896107289032050409536) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 108857557303304) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 828755795830571050) (lf 13355901063)) (node (lf 1071961176664260750) (lf 954873077803057168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898670280) (lf 8855301942174068244526) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846332147) (lf 1117009263874179148) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 138551552344080) (lf 12617351228) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008901984511967260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 927847081589604404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905574121656) (lf 1004400582834143244) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 33537050976269) (lf 1117002671837872200) (lf 9003056057440805912656) (lf 33537050976269)) (node (lf 516151) (lf 6862972514117985091624) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 954863182198439990) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 14967079004) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1080956277062172688) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 1116985074618302504) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 8043708263219759530048) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 6789203536828359393292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3178861) (lf 7305757427780161077298) (lf 11476770955)) (node (lf 1466419) (lf 963883575726948368) (lf 1466419) (lf 1466419)) (node (lf 133605092925651) (lf 123156979875886) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 1008922878588649550) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 954870334661230632) (lf 1098981670956924988) (lf 83418980840616371454885892)) (node (lf 136901614297257) (lf 7084387479601361141788) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 116553870311476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 12819005460) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 123159530078243) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 92364077432872) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 864793388137316410) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 134155384815724) (lf 3260685) (lf 3260685))) (node (node (lf 96218610196615) (lf 1135002771930857488) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388921869) (lf 9298140890235679752232) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 1008926176184057920) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 127552744914956) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 111060607123476) (lf 90119)) (node (lf 57728185999369) (lf 963870381587218448) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858267791) (lf 6863008546213539004462) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 8855365006862502707272) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771370446980) (lf 3187075) (lf 846777892263657528) (lf 85771370446980)) (node (lf 33538930286613) (lf 1135026961187029008) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 8855419035764380090414) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 9298239993616737894484) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 131948912074804) (lf 134154378182736) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 7896107269240841109532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 1135024762163740724) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 12819251250) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 1117024662070427760) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 1008908582387138600) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1008919578711539770) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 990895278289027080) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 9002839861568947552294) (lf 1409359877)) (node (lf 1548459) (lf 900825483422728208) (lf 1548459) (lf 1548459)) (node (lf 44535523123217) (lf 7896044228741662457902) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991999184976) (lf 1135030264822464584) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957261) (lf 107213658325008) (lf 936849884811231288) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 1008898685977034780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254355) (lf 1135007169977434164) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 81370235961352) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361555) (lf 123158187737123) (lf 909835983628353606) (lf 10537361555)) (node (lf 12953559227) (lf 7896161312436369653788) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232520916) (lf 7896071254737473241142) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958079) (lf 14966898758) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 783718697226534928) (lf 1826959) (lf 1826959)) (node (lf 57730333745161) (lf 7896107275837910876200) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 9150485886046581620800) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 127550328864776) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 11409227818) (lf 9740061023700435124228)) (node (lf 7583686697) (lf 1080973869248479248) (lf 7583686697) (lf 7583686697)) (node (lf 1080987069898670280) (lf 7600959373956556062766) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880243) (lf 1117010363385823308) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 909830486070214716) (lf 14161207443)) (node (lf 66524279136309) (lf 837755296490618908) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 123158187737140) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 12818939916) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 119859854393420) (lf 134148204101720) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 7600842277067709333544) (lf 1564855) (lf 1564855)) (node (lf 123709958095008) (lf 1116992771199696950) (lf 123709958095008) (lf 123709958095008)) (node (lf 3293443) (lf 15571083368) (lf 3293443) (lf 3293443))) (node (node (lf 1876137) (lf 819750793317302288) (lf 1876137) (lf 1876137)) (node (lf 99740291233316286277107722) (lf 8855364989270316662824) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789159081) (lf 9298086860234290741312) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522875) (lf 7674674273965792755724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476885643) (lf 3285391) (lf 108863597101106) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 1117005965339246608) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 7822347324439237607470) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 1008923978100293710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312389) (lf 900815587817930787) (lf 120959567364166) (lf 10537312389)) (node (lf 16711688377) (lf 1008908581581832220) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 136347495530548) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 1004423673115541524) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 1135023667417153620) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 123156577026088) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 8043645209526441345082) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 76973061799944) (lf 3440913) (lf 3440913))) (node (node (lf 100617059360903) (lf 109955995041808) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625501773) (lf 9150666016837537234984) (lf 59929625501773) (lf 59929625501773)) (node (lf 1126030764498567338) (lf 1080987068757049408) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375433) (lf 909804097791148044) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 120956211920916) (lf 1106053)) (node (lf 15637881001) (lf 1116992771199516688) (lf 15637881001) (lf 15637881001)) (node (lf 131405532717199) (lf 7600878309163263246382) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 8855392028460266979400) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3416479) (lf 114361557975096) (lf 5301985295)) (node (lf 11363464596172608782356) (lf 1117024657037197328) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12544308438262711230484) (lf 1135030263077634094) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16577880247) (lf 1117015867252473942) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165808402580) (lf 878307492667850806) (lf 14093746258) (lf 101165808402580)) (node (lf 35738222026805) (lf 9298059818845317169180) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043788) (lf 131956428636212) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1007727) (lf 1044932977064927282) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 85765396856848) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 7379562412976084877352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1008923976758116410) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 13959299080) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3277145) (lf 114360350015526) (lf 1220741)) (node (lf 12617859212) (lf 963875879145439248) (lf 12617859212) (lf 12617859212)) (node (lf 62127843418129) (lf 9297996778346138517550) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175186128) (lf 954876376337989708) (lf 16175186128) (lf 16175186128))) (node (node (lf 1204243) (lf 107215269134352) (lf 1044936275868319800) (lf 1204243)) (node (lf 101717107859607) (lf 783712100559470620) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 954865381221548084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 1826824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 1135014321366990912) (lf 1098987168514900038) (lf 12550627475)) (node (lf 139100906021021) (lf 1008923974744850460) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 9150449851752004452406) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 13960208464) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 864783491727163408) (lf 4362346525) (lf 4362346525)) (node (lf 128107132035271) (lf 9150485872852442087464) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 963875879145537600) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424565) (lf 1099005860212703240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205152083120300038) (lf 3260771) (lf 8560226092389193351210) (lf 9740205152083120300038)) (node (lf 4362412049) (lf 116553870311440) (lf 4362412049) (lf 4362412049)) (node (lf 63228026200147) (lf 1008916279371300910) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 1117012562409111628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 9002947960054632546364) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 927827290380206108) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549287205854937160) (lf 109956263641140) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16980599027) (lf 122604942458892) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 138551552344140) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 1008901985317273640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 9150539923744552026166) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 16376127604) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 95662612267024) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 8855392010868080934952) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855486620552901755048) (lf 8855392024062220468288) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 8117414146134136815628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3482023) (lf 11946098738) (lf 1155085)) (node (lf 133603213598867) (lf 123159530078224) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 9298086850338686091310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 1080987069696573518) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 954870335063883822) (lf 114362765934666) (lf 1237015)) (node (lf 33539064487979) (lf 7379562406379015110684) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 981897974504865844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 12819152934) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 1117010368419266646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630151028807) (lf 7084369471799921393704) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 9298023806540972556346) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 11140382728) (lf 3293461) (lf 3293461))) (node (node (lf 1035923583082487942) (lf 117653515960336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124504285802504266) (lf 837765192095268910) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930637) (lf 9298239982621621616704) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195211) (lf 1098955282677858316) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 8560226080294565445652) (lf 1138823)) (node (lf 10994736881380117200906) (lf 102259682131984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 8855256906177794457646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 1008923977697640520) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3359103) (lf 127555697705016) (lf 13892706439)) (node (lf 11363716799950764785684) (lf 756690502795198492) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134705007206549) (lf 837769590141796404) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 1135030266030424154) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12349341846) (lf 123158390063162) (lf 884824) (lf 12349341846)) (node (lf 68723570860085) (lf 1080949679992700956) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890977949) (lf 1135039055815114804) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 12348809272) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 900805692213133328) (lf 1269911) (lf 1269911)) (node (lf 57729796874311) (lf 8043645199630836695080) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 9298276008120105762874) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 15570108424) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 11140956198) (lf 4765048839)) (node (lf 131403384971431) (lf 1116998268757737488) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573321) (lf 7822284274044454305838) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679251) (lf 1080977167783411788) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 117660831105040) (lf 115461338054716) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 7379481341585722294300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1116994970222805044) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905708437736) (lf 860268902083624972) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14698373275) (lf 963880284506996808) (lf 114356457766992) (lf 14698373275)) (node (lf 16980091037) (lf 9298239962830412316700) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 7896107283534492270646) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 14966997074) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813469) (lf 954855485616750608) (lf 15100813469) (lf 15100813469)) (node (lf 15570903238) (lf 963862685006004264) (lf 15570903238) (lf 15570903238)) (node (lf 128108608430249) (lf 1116998268757835840) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408183) (lf 6567788564747913576460) (lf 3408183) (lf 3408183)))) (node (node (node (lf 5033271307) (lf 3211625) (lf 7305739413381651562546) (lf 5033271307)) (node (lf 1369129474180055056) (lf 131948912148496) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 102158438002440724053245970) (lf 927837185985052718) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 1117024657037197388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004465157) (lf 1116999920441557020) (lf 990895279363031100) (lf 29139004465157)) (node (lf 106115288719529) (lf 1116978477548339228) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 1080973869248479284) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 860280997248581652) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 1080977173353726030) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118368) (lf 819747494782468136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942115) (lf 1117015865104990262) (lf 942115) (lf 942115)) (node (lf 3326217) (lf 1004418179181199434) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553314) (lf 981880382318559248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053955576127045770) (lf 8855401018067335692328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 1008923977160769600) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 114358605185036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 134152364916786) (lf 42333143965709)) (node (lf 133053390676114) (lf 981902372551442448) (lf 133053390676114) (lf 133053390676114)) (node (lf 1744981) (lf 8855392014166615818286) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 1008923978502946900) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 123158389964846) (lf 127556905664586) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 7896071240443822080028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 1135020364117164084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 122606687453222) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615890572) (lf 1080983764853276739) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 1008906383363850280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 1008916280176607290) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 945853783786012680) (lf 3440925) (lf 3440925))) (node (node (lf 3825541159) (lf 136347495333904) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465414) (lf 927837185984856110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590604) (lf 963880277192048712) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342667) (lf 765693306419363860) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 103364025614356) (lf 90117)) (node (lf 3825541129) (lf 100060658843664) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967755) (lf 1080959575597154350) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 1135017065582264392) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887797112474236461060) (lf 3473785) (lf 7453331383668640809016) (lf 9887797112474236461060)) (node (lf 33538661834773) (lf 123159932780560) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 9150548926545760272430) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1117015867118256212) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 117660831105076) (lf 120960238452816) (lf 12282159251)) (node (lf 138001260109995) (lf 9298023790048298139676) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605901) (lf 1135023662652096564) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054572732) (lf 1004423674591936554) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221207) (lf 136354475827320) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 837761894768394280) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1080966172667117626) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 1044936275599491080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 873778601320824964) (lf 3359063) (lf 801732000385220646) (lf 873778601320824964)) (node (lf 15772115115) (lf 1080966172666970128) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 837765193303277614) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194641) (lf 9150566955237920948296) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140957193) (lf 3506559) (lf 9002902921859335503928) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 756690504405811228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184283796) (lf 123157516566580) (lf 134155184283796) (lf 134155184283796)) (node (lf 66528305946681) (lf 105015306608690) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959660571) (lf 954870336271843392) (lf 15570141288) (lf 3959660571)) (node (lf 68723570810909) (lf 1008919576698273820) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 864791189114060854) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023647) (lf 1099000917242314812) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 1080949679992307728) (lf 1564823) (lf 1564823)) (node (lf 57730333810761) (lf 900812289551695912) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642313) (lf 8043681241621995257920) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326257) (lf 108858899480584) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 9002839863767970807850) (lf 13356032135)) (node (lf 1071961176664227982) (lf 963880277192015888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159329751240) (lf 9150449847353957941294) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443662547) (lf 1135023662652096588) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 107212853116956) (lf 134153036005436) (lf 12013707411)) (node (lf 1515577) (lf 8855220867485170778140) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 954868679756480564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 1004403881369075724) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 1135017070347386952) (lf 115455969394770) (lf 51129237020685)) (node (lf 516143) (lf 7084333443002902364200) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 963870381587398710) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 15570108479) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 1116985074618007568) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 1134999473396219944) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835899561) (lf 1008919579114192960) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 97865930522636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3195245) (lf 7674692309255023198258) (lf 13624254603)) (node (lf 32439284441139) (lf 981897974504865808) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361361107) (lf 1080959575597350958) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 8855392031758801862734) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312403) (lf 123158389915688) (lf 111063962566726) (lf 10537312403)) (node (lf 16711622839) (lf 7379535384781250838556) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 117653516156980) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 9932890132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 123159530987604) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 927833887449972776) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7600923351756606799930) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 828739301008310280) (lf 3293453) (lf 3293453))) (node (node (lf 127005338443943) (lf 100059182432272) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625469003) (lf 1080987067146436648) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 8855419045659984740416) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 9396125708) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 114359142055956) (lf 155655)) (node (lf 12416524455) (lf 981884780365135888) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 7084369475098456277038) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 7896161336625625464904) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3219847) (lf 9002857885863061717048) (lf 1171471)) (node (lf 64325524332597) (lf 131956428636176) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610133) (lf 9298140893534214635566) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 1008926177660452950) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 136347495456820) (lf 14093582418) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 8043681221830785957916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 123159932780596) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 11946156082) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 1135043453861691459) (lf 778263) (lf 778263)) (node (lf 8486466157489772093634) (lf 8855274917277769089064) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 8855392020763685584954) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1098981670956531720) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 103365233573926) (lf 1409392645)) (node (lf 1400973) (lf 105558217064464) (lf 1400973) (lf 1400973)) (node (lf 62127843434513) (lf 1008908582789791790) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 9150666034429723279432) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731785) (lf 107214061027344) (lf 9002947957855609290808) (lf 2214731785)) (node (lf 101717107957927) (lf 8855193845887406506012) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 864793387331960884) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643491687329514818043960) (lf 103360468844552) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361547) (lf 123158187761728) (lf 936857580050448454) (lf 10537361547)) (node (lf 139101174472891) (lf 1008922875233206300) (lf 139101174472891) (lf 139101174472891)) (node (lf 1008927827197329564) (lf 8043645207327418089526) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1827007) (lf 13557555274) (lf 1827007) (lf 1827007))) (node (node (lf 8191210140627507527822) (lf 92362466721808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101532535098593321030) (lf 8043681228427855724584) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 108807751456828358694338600) (lf 9298059838636526469184) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326259) (lf 7248478216) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 127554758180906) (lf 9740205138888510980100)) (node (lf 4362461201) (lf 1117002666804314128) (lf 4362461201) (lf 4362461201)) (node (lf 131956429430984) (lf 7822320302841473335342) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846315731) (lf 1135024762163740748) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 107212853313564) (lf 936852082492309564) (lf 12013756563)) (node (lf 35737953558569) (lf 864776894657495068) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882121) (lf 1080969471201902644) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 9396019212) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 15033983052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 7822203205952626606120) (lf 1564847) (lf 1564847)) (node (lf 1013431976714698912) (lf 1135007169977614390) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 1564780) (lf 3318163) (lf 3318163))) (node (node (lf 1876101) (lf 837765192095219728) (lf 1876101) (lf 1876101)) (node (lf 99740291233317385788735498) (lf 9150512894450206359592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835670185) (lf 7896161332227578953792) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178813) (lf 828739303156154380) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13624369291) (lf 3408241) (lf 111062620389426) (lf 13624369291)) (node (lf 102816619585683) (lf 1135020364117164048) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 7896134300734210031662) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 1008926177123582030) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 900827139535339566) (lf 127556637229126) (lf 14295474325)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 138546787221556) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 1044940126843371540) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 981902379597906006) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 1080956277062271016) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1008911882130030650) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1098955282677071880) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 5100699664) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 9298239969427482083368) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722712141) (lf 1117015865776078912) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424585) (lf 1098955282677694476) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 127553281785876) (lf 1138821)) (node (lf 127555698237606) (lf 1135007169977434128) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532684431) (lf 7822239238048180518958) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 9150539933640156676168) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3441021) (lf 115461069619256) (lf 11745222795)) (node (lf 11363716799950966136882) (lf 1135039055815114768) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206611) (lf 9150666020136072118318) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 1135030265761988694) (lf 16577781975) (lf 16577781975))) (node (node (lf 10738647188) (lf 123158390030390) (lf 134154512400466) (lf 10738647188)) (node (lf 35738222026781) (lf 927827290380402716) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 136354475212852) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007711) (lf 97863783407666) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 819740897712504848) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 864783492532666408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 8855419042361449857082) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 14093533192) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3342681) (lf 115459861659686) (lf 1105927)) (node (lf 1433647) (lf 981890277923356688) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 7379562416274619760686) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124957392) (lf 963883575726948428) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1543675923) (lf 109964249595920) (lf 108864268189756) (lf 1543675923)) (node (lf 135802102669479) (lf 6715398554930970476572) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 963872580610506804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554745) (lf 108858027065352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 109964249628744) (lf 9002947967751213940810) (lf 14698111123)) (node (lf 12953559197) (lf 1008926173768138780) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232471708) (lf 9298023804341949300790) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067521) (lf 13959422032) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 900812289282998288) (lf 4362346513) (lf 4362346513)) (node (lf 127557309112518) (lf 9298059825442386935848) (lf 127557309112518) (lf 127557309112518)) (node (lf 132506789404841) (lf 981890277923455040) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506485) (lf 134148204101640) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205152083120300036) (lf 3309923) (lf 9002947950159027896362) (lf 9740205152083120300036)) (node (lf 7583834153) (lf 117653516156944) (lf 7583834153) (lf 7583834153)) (node (lf 63228026216531) (lf 8855337970971087274030) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 131956428636236) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 981891931620196380) (lf 1044938474623008828) (lf 1220629)) (node (lf 66524816023605) (lf 954848888547082268) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248486510664) (lf 954873077803057204) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599019) (lf 1004423672578670604) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 954876383787122766) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 8855220874082240544808) (lf 106115557171361) (lf 106115557171361)) (node (lf 942183) (lf 1008923976489680950) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 16375513183) (lf 3227913) (lf 3227913))) (node (node (lf 30239724199943) (lf 927837185984806928) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314768011) (lf 9150539916047970631720) (lf 129207314768011) (lf 129207314768011)) (node (lf 9150634525732254580904) (lf 9150539929242110165056) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 9002857861673805905932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 120958225186866) (lf 15944059559947)) (node (lf 102266796662930) (lf 1080980466318344208) (lf 102266796662930) (lf 102266796662930)) (node (lf 8929188018558074372242) (lf 7896161322331974303790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 1117015866715603022) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838659603) (lf 963877534318641198) (lf 115462277578826) (lf 5838659603)) (node (lf 33539064487963) (lf 864776895462899740) (lf 33539064487963) (lf 33539064487963)) (node (lf 8191345281055680184474) (lf 123159127375924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 11140849702) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615939732) (lf 1135024766928781398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768226848834) (lf 7379517376979811090472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 900822185156345914) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 91265370996744) (lf 3326229) (lf 3326229))) (node (node (lf 1035927981128999046) (lf 119852807651344) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249052440094493458444) (lf 864786790262145070) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13429788193594314408036) (lf 9298276011418640646208) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 91269397528596) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 936830093601931284) (lf 1204359)) (node (lf 12550791339) (lf 927843783054671888) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 9150404811357684154414) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 8855401035659521736776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3383707) (lf 12348915768) (lf 13892968591)) (node (lf 11363716799950966136852) (lf 6715371533333206204444) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134155184283858) (lf 864791188308672564) (lf 134155184283858) (lf 134155184283858)) (node (lf 2039929) (lf 1117024664016584816) (lf 2039929) (lf 2039929))) (node (node (lf 12349341844) (lf 1080971125435793466) (lf 16375513176) (lf 12349341844)) (node (lf 68723570860061) (lf 1134992876326453276) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1135043453861691444) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 12819333180) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 85767007469584) (lf 1269903) (lf 1269903)) (node (lf 44535120453641) (lf 1008911880922071080) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 900825483691229248) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 884744) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 134151559610406) (lf 11208351879)) (node (lf 131403384938639) (lf 1135012667535654928) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595529) (lf 7896071250339426730030) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 963886874261880908) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 119859854393360) (lf 12617187388) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 783712102170083356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1135009369000722484) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933496) (lf 1004384090159480844) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 981894683016511560) (lf 1098992666073038928) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 9298275991627431346204) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 1008916279908171830) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 778328) (lf 3162371) (lf 3162371))) (node (node (lf 1581217) (lf 963862685005709328) (lf 1581217) (lf 1581217)) (node (lf 127557309112518) (lf 981877083783921704) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803301) (lf 1135012667535753280) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 91268860657676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3260777) (lf 7674674294856513683506) (lf 5033517067)) (node (lf 1369155863667130408) (lf 136347495530512) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 102158438020455122562727954) (lf 954858784151928878) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 1135039055815114828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 9003002003250161090620) (lf 46732801187861)) (node (lf 12953526455) (lf 1134992876326256668) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961290) (lf 1117002666804314164) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 860288693830090772) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 1135020368882270286) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115624304800) (lf 837761893560385576) (lf 106115624304800) (lf 106115624304800)) (node (lf 106994141370981130044981282) (lf 9150666024534118629430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 111057922768959) (lf 3178765) (lf 3178765))) (node (node (lf 88859811084653856798556166) (lf 123156979630096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 1008926174573445160) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 8855401031261475225664) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 115458116829196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887580933094851559428) (lf 3375481) (lf 936846584934170674) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 123159664312336) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133264076883) (lf 9150539919346505515054) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980628) (lf 8855401042256591503444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237139) (lf 1080971124630487086) (lf 13556875338) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 8043645193033766928412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 981901273039798324) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 1004406082405629994) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 1080983770423492698) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 8855256902879259574312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 8855337977568157040698) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 846777889042399240) (lf 3473693) (lf 3473693))) (node (node (lf 2751782921) (lf 138546787024912) (lf 2751782921) (lf 2751782921)) (node (lf 100948774286038799349235726) (lf 954858784151732270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314358860) (lf 981894675969966152) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375437) (lf 97866467393556) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 7674692292762348781588) (lf 286725)) (node (lf 7046897705) (lf 927841584031383568) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300559) (lf 1116988373152989230) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 7896134315027861192776) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246859) (lf 3506553) (lf 846777890921480248) (lf 10537246859)) (node (lf 64325524299827) (lf 1080983764853276688) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 9298122879135705120814) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1135030265627770964) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 15033983028) (lf 127557308317776) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 900805692481929244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398229021) (lf 123159664312372) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104999932092) (lf 122606955888682) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 221199) (lf 138553499082876) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 7600896320263237877800) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1116994970222952506) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 1098979471933243400) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3408215) (lf 828753596807315494) (lf 1089541)) (node (lf 102816082649227) (lf 1116994970222805008) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 7600896323561772761134) (lf 44535523155985) (lf 44535523155985)) (node (lf 8657969257) (lf 1080987069293920328) (lf 8657969257) (lf 8657969257))) (node (node (lf 44531361882121) (lf 3539327) (lf 7674755362948341383224) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 7822176177757792567324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1080963973643681844) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 1564767) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107144219) (lf 963877535526600768) (lf 134155988795496) (lf 6107144219)) (node (lf 11658900736126696767540) (lf 8855364982673246896156) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103322218653) (lf 7600923349557583544374) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 13289119814) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1116978477548142608) (lf 1826967) (lf 1826967)) (node (lf 48933703852041) (lf 7600959370658021179432) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642281) (lf 1008916280579260480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 114355115524104) (lf 3162419) (lf 3162419)))) (node (node (node (lf 891803995751956615) (lf 3277149) (lf 103365502009386) (lf 891803995751956615)) (node (lf 4362461225) (lf 981894675969933328) (lf 4362461225) (lf 4362461225)) (node (lf 131955422773448) (lf 9298023799943902789678) (lf 131955422773448) (lf 131955422773448)) (node (lf 16443662515) (lf 981902372551442508) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 9002902924058358759484) (lf 14161191059)) (node (lf 35737953558581) (lf 9150368772665060474908) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 963875879145439284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 846753702135431180) (lf 8389615731) (lf 8389615731))) (node (node (lf 85835946946058649289785356) (lf 116561319460940) (lf 1044956066809086040) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 7379481348182792060968) (lf 1581247) (lf 1581247)) (node (lf 123709890896033) (lf 123157516746806) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260675) (lf 15570821224) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 1134999473395925008) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 7822347321140702724136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 8855365002464456196160) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440955) (lf 6936804511016068513804) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11476787339) (lf 3260781) (lf 846774592386596914) (lf 11476787339)) (node (lf 63225610018867) (lf 123159127375888) (lf 63225610018867) (lf 63225610018867)) (node (lf 120410819158163) (lf 1116988373153185838) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 9298113889528636407886) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 1080971124227833896) (lf 114362497499206) (lf 14295408787)) (node (lf 12953526441) (lf 837755297698627612) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 15033008180) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 14966489108) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 1080980471888609364) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 954855485616848936) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7822284280641524072506) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 9395339272) (lf 3326221) (lf 3326221))) (node (node (lf 100616656707719) (lf 102258474123280) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688525) (lf 1117015864165466152) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 9150566950839874437184) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 134149814779916) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 115458653700116) (lf 155659)) (node (lf 15637749927) (lf 123157516566544) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717255) (lf 7379517380278345973806) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 8043735289215570313288) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3375485) (lf 108863999754296) (lf 3154255887)) (node (lf 64325255864341) (lf 136354475212816) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 1080987067549089838) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 9298140915524447191126) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 136352529055796) (lf 120960372670546) (lf 12416376981)) (node (lf 9224227823600260169882) (lf 1008916278163341340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 1080983764853276724) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 14966734898) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 756690501989793808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 9150422822457658785832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 9298113878533520130106) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 13288128520) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 9002857875967457067046) (lf 10000375941)) (node (lf 12684976269) (lf 927847081589604368) (lf 12684976269) (lf 12684976269)) (node (lf 62127843418185) (lf 8855274920576303972398) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124957392) (lf 9298239987019668127816) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5435957257) (lf 3489947664) (lf 101162318233656) (lf 5435957257)) (node (lf 101717107957911) (lf 9150341751067296202780) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 900822184887795764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 1564680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550643867) (lf 123158390112320) (lf 8560226107782356140102) (lf 12550643867)) (node (lf 12685107357) (lf 8855392004271011168284) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 1008911881861595190) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1126035162746568894) (lf 13556768842) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1318945) (lf 819747494782369808) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877768) (lf 1008916278968647720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205353373736) (lf 927847081589702720) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 1044956066809085960) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 11409391658) (lf 79791760605864921497911300)) (node (lf 7583834159) (lf 1135017065582231568) (lf 7583834159) (lf 7583834159)) (node (lf 1728595) (lf 7896107279136445759534) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 123159932780620) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 8560226102284798001212) (lf 14161240211)) (node (lf 66524816023607) (lf 900805692213329948) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 1116998268757737524) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255266875) (lf 14966423564) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663780156267462668) (lf 131954482479180) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 7895990182247599030312) (lf 1581121) (lf 1581121)) (node (lf 123709957996704) (lf 1008919578443104310) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326211) (lf 884831) (lf 3326211) (lf 3326211))) (node (node (lf 15302197380) (lf 864786790262095888) (lf 15302197380) (lf 15302197380)) (node (lf 129207314800843) (lf 9298086847040151207976) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063176) (lf 8043735284817523802176) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624500363) (lf 3441009) (lf 114361155321906) (lf 13624500363)) (node (lf 133603213631667) (lf 963886874261880848) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361344659) (lf 1008919577906233390) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028053) (lf 8855419053356566134862) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 107214061273134) (lf 13288439878) (lf 14295408773)) (node (lf 1116998273120780456) (lf 9150422815860589019164) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003407855819) (lf 954876376337989684) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 122605479493652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 123159665205334) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 1116985074618105896) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 8855301948771138011194) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 9932275720) (lf 3178773) (lf 3178773))) (node (node (lf 819750800968704134) (lf 113254932578320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59928820162573) (lf 9298275998224501112872) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1135030264285593664) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457353) (lf 990868891083964428) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 9932996628) (lf 1204357)) (node (lf 1400875) (lf 864793387331960848) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 7896026214343152943150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 9298113886230101524552) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3506557) (lf 12348751928) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 1135043453861691408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 9298239972726016966702) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 1080987070501879898) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402580) (lf 1080971125167358006) (lf 14764703832) (lf 101165808402580)) (node (lf 68723839311931) (lf 963856087936237596) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890978005) (lf 138553498501172) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 122607492759602) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 837755296490422288) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 7822284270745919422504) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9150566947541339553850) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 720904) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 11140792358) (lf 2617319431)) (node (lf 3154468903) (lf 123158187737104) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540220488) (lf 864786791067549742) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175136976) (lf 981897974504865868) (lf 16175136976) (lf 16175136976))) (node (node (lf 1812111379) (lf 13086851088) (lf 111063291478076) (lf 1812111379)) (node (lf 135801968418983) (lf 6862972507520915324956) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 123157785034804) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 122609103093768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 927851487487967304) (lf 945866979670638666) (lf 12550627467)) (node (lf 16980123837) (lf 1080987066341130268) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 900819986133090358) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 14094426194) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319069) (lf 92364077334544) (lf 1319069) (lf 1319069)) (node (lf 13960290502) (lf 927833887450169384) (lf 13960290502) (lf 13960290502)) (node (lf 136904835915977) (lf 123158187835456) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522869) (lf 81373255860236) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3342691) (lf 6936804531906789441586) (lf 1138699)) (node (lf 7583637521) (lf 119852807847952) (lf 7583637521) (lf 7583637521)) (node (lf 102158438020456222141603906) (lf 9150485876150976970798) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 136354475212876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465171) (lf 123158389817372) (lf 1098981670956761148) (lf 29139004465171)) (node (lf 66524279119913) (lf 123155771719708) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549304248486494280) (lf 963880277192015924) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16980599003) (lf 122604942622732) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 9150368779262130241576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876611) (lf 9150548930943806783542) (lf 876611) (lf 876611)) (node (lf 3260681) (lf 16376389748) (lf 3260681) (lf 3260681))) (node (node (lf 56628540203047) (lf 954858784151683088) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 9298113868637915480104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9150666052579047833768) (lf 9298113881832055013440) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 108861046964236) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42333143932939) (lf 3178869) (lf 127555295051826) (lf 42333143932939)) (node (lf 133053390700723) (lf 1117009263874179088) (lf 133053390700723) (lf 133053390700723)) (node (lf 8929206032956583854226) (lf 8043735274921919152174) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 1135030265225117774) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691175943) (lf 123156979630115) (lf 13556711498) (lf 3691175943)) (node (lf 94902964506261946789871642) (lf 7600923335263932383260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675162) (lf 1080977167783411764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 14966636582) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 123159932780579) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 819747496258879528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 7822320309438543102010) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 990883183660941320) (lf 3375389) (lf 3375389))) (node (node (lf 1035927981531652230) (lf 15032811536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947084) (lf 900815587817979950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 927851479636213832) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260747) (lf 747678907909849108) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 9002947938064399990804) (lf 1204363)) (node (lf 11745452171) (lf 954865381221548048) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 9297978763947629002798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 9298122893429356281928) (lf 1974385) (lf 1974385))) (node (node (lf 927837190347636870) (lf 3408255) (lf 134152767569976) (lf 927837190347636870)) (node (lf 1499191) (lf 6862945485923151052828) (lf 1499191) (lf 1499191)) (node (lf 120960574963860) (lf 900819985864507444) (lf 120960574963860) (lf 120960574963860)) (node (lf 66528440295481) (lf 1135039062526099568) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 900827140743299136) (lf 127558113624156) (lf 1269787)) (node (lf 35738221977629) (lf 7822347314543632957468) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 7084387493895012302902) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 12617244732) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 927827290380009488) (lf 1564827) (lf 1564827)) (node (lf 57730333745223) (lf 8855301938875533361192) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 7600959383852160712768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 16375513096) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8560280133385698639910) (lf 13355835527)) (node (lf 855780147877691534) (lf 109956263641104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353743) (lf 8043645202929371578414) (lf 132506252353743) (lf 132506252353743)) (node (lf 7718199347) (lf 981901273039798348) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 15033982992) (lf 120958896275516) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 7822203199355556839452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 900825483422728244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708437688) (lf 1004393985764278284) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 123158725681224) (lf 9003002014245277368400) (lf 1286173)) (node (lf 532543) (lf 783718697629237288) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 8855337975369133785142) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1826904) (lf 3187075) (lf 3187075))) (node (node (lf 1843361) (lf 981877083783626768) (lf 1843361) (lf 1843361)) (node (lf 15570960585) (lf 123156577222696) (lf 15570960585) (lf 15570960585)) (node (lf 132506789388489) (lf 7822347334334842257472) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506487) (lf 747674511205515276) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 828760193877082162) (lf 9597722763)) (node (lf 1369155862459121680) (lf 138546787221520) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 102158438020456222074355730) (lf 963865983540887598) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 1135043453861691468) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 878297596123529256) (lf 1044938474891575356) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 7084369465202851627036) (lf 136902151184567) (lf 136902151184567)) (node (lf 104575551798932480008470554) (lf 1135017065582231604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 860290892853379092) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 963886881576763476) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272032) (lf 864783491727261736) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892581) (lf 9298276005921082507318) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 122610311331932) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120682653817520134) (lf 1080959575597105168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 8855419032465845207080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 9150548936441364922432) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 9395961868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9887797105876965343236) (lf 3408249) (lf 8560226096787239862322) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 1080981565829988368) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610195) (lf 9298113871936450363438) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982748884) (lf 1008926177526235220) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237127) (lf 1116999921649516590) (lf 134153975529546) (lf 1237127)) (node (lf 103916399648923) (lf 1008911880116764700) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 123159530078260) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664395965) (lf 12819185706) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 9150404808059149271080) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 9298059835337991585850) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 12348489736) (lf 3490077) (lf 3490077))) (node (node (lf 7046766631) (lf 837769590141796368) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 963865983540690990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 123158724706376) (lf 1957999) (lf 1957999)) (node (lf 3391821) (lf 7674647256766074994708) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3440975) (lf 108861583835156) (lf 548869)) (node (lf 7046766601) (lf 954863182198259728) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967751) (lf 1135002771930906670) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 1008919579651063880) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3539321) (lf 8560136028093227171896) (lf 10537246853)) (node (lf 64324987412501) (lf 1117012562409111568) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 1008926174976098350) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130803) (lf 9150666041026793046100) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 131948911951907) (lf 13959528528) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 7822320292945868685340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 1080981565829988404) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104597278908) (lf 846774592856358962) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 778267) (lf 1117024657037197347) (lf 778267) (lf 778267)) (node (lf 127007083520135) (lf 7822257249148155150376) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 1135009369000869946) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 12616957960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3424599) (lf 8560118003799113007142) (lf 872488965)) (node (lf 1053944579064422538) (lf 1135009369000722448) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62127843434569) (lf 7822257252446690033710) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 1117015866312949832) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214731789) (lf 107212852920336) (lf 8560226100085774745656) (lf 2214731789)) (node (lf 93696104730989123407757334) (lf 8043537106642709839900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1116992771199516724) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 122604941836296) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 981891934036115520) (lf 16375513196) (lf 6107389979)) (node (lf 11658900734477227950108) (lf 9298086840443081441308) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103053717661) (lf 7822284278442500816950) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 13288333382) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1134992876326060048) (lf 1564815) (lf 1564815)) (node (lf 57729796874249) (lf 7822320299542938452008) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8855337980866691924032) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 1044949469739221000) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926016521) (lf 3293533) (lf 114360618450986) (lf 40134926016521)) (node (lf 3154452497) (lf 123158724673552) (lf 3154452497) (lf 3154452497)) (node (lf 131956429430990) (lf 900815588086579246) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880275) (lf 123159664312396) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 7674755365147364638780) (lf 12013723795)) (node (lf 31339772813353) (lf 9297942725255005323292) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 981890277923356724) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615723) (lf 1004406080392364044) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127537679366701088780) (lf 117660831105100) (lf 120953527566424) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 783718699239850024) (lf 1564859) (lf 1564859)) (node (lf 123709958095056) (lf 1080963973643862070) (lf 123709958095056) (lf 123709958095056)) (node (lf 3285391) (lf 15570108511) (lf 3285391) (lf 3285391))) (node (node (lf 1384581) (lf 95661001654288) (lf 1384581) (lf 1384581)) (node (lf 99740291179273090748661770) (lf 8043708250025619996712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 9150512907644345892928) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 101164465455116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624270987) (lf 3342701) (lf 8560136024794692288562) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1080977167783411728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 1135002771931103278) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 8043744299713359953998) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670547) (lf 878307492130979886) (lf 13288276038) (lf 117108525670547)) (node (lf 136902151184553) (lf 7896044218846057807900) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439131) (lf 131948912148532) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 1004413777510744084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 1117009268907638868) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 963862685005807656) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 7896071256936496496698) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1044912086343319560) (lf 3375377) (lf 3375377))) (node (node (lf 127005875314855) (lf 105557411659792) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 1135030262674980904) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 9298140903429819285568) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 909804096448970764) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 9932832788) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 1080963973643681808) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 819750794793762862) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 1008922878185996360) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3391869) (lf 111063023042616) (lf 5301739535)) (node (lf 64325524299797) (lf 138553498501136) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308438262711230546) (lf 1117015864568119342) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880279) (lf 1080987070233444438) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416458901) (lf 138546787147828) (lf 127557442535506) (lf 12416458901)) (node (lf 1548349) (lf 8855337961075482624028) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 1117012562409111604) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 1004423675128807474) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 783712100156669968) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 9297996775047603634216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8043744288718243676218) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 13556596744) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3211609) (lf 111061815083046) (lf 1155205)) (node (lf 1548429) (lf 954868679756480528) (lf 1548429) (lf 1548429)) (node (lf 44535388905489) (lf 9150422825756193669166) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175186152) (lf 9298276015816687157320) (lf 16175186152) (lf 16175186152))) (node (node (lf 82209907356971112272592904) (lf 13086654480) (lf 1098979471933505592) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 9297915703657241051164) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 102259682132020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 778248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 1044943972181147718) (lf 14698127515)) (node (lf 16980091067) (lf 8043744272225569259548) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 8855301946572114755638) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 14966931530) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 837761893560287248) (lf 2214830097) (lf 2214830097)) (node (lf 12101532535098593320968) (lf 8855337967672552390696) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136905372803303) (lf 954868679756578880) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391797) (lf 127550597431304) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152082650513412) (lf 3195235) (lf 936842186887659562) (lf 9740205152082650513412)) (node (lf 7583686673) (lf 113254932774928) (lf 7583686673) (lf 7583686673)) (node (lf 50033618231379) (lf 8043681231726390607918) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1080983764853276748) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 954870333855924252) (lf 936852083834486844) (lf 14161436819)) (node (lf 66524279136297) (lf 85767007666204) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495457864) (lf 1135012667535654964) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8255135803) (lf 1004411577950584844) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736230924) (lf 136352529055820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575929) (lf 8043564134837543878696) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 8855392018564662329398) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 1826924) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 900815587817930768) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 1008922876038512680) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579048063144) (lf 1008922877649125440) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 103363488743436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7453250302387237781643) (lf 3457393) (lf 115460666966066) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 981901273039798288) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 9150512897748741242926) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 9298140911126400680014) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 954858784151855150) (lf 134153707094086) (lf 954848892909928580)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 963883575726948404) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 1004406082137194534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 1080981571400237142) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 1134999473396023336) (lf 47834058006599) (lf 47834058006599)) (node (lf 1089999768121016514) (lf 9150449853951027707962) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 828753594659684360) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981531660455) (lf 116553870114832) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59929625468941) (lf 819750793317351470) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662989) (lf 9150666030031676768320) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162443) (lf 9003056020057410568204) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 134150351650836) (lf 1597573)) (node (lf 10994736874783047434250) (lf 900822184887795728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8191291231262545068174) (lf 1008906383766503470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 8043744296414825070664) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3539325) (lf 120958627840056) (lf 11745222791)) (node (lf 11363716797751741530132) (lf 6420223628153316507676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470319253) (lf 9298276001523035996206) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 1117015867520909402) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349259924) (lf 878307492936286266) (lf 15570108504) (lf 12349259924)) (node (lf 33539064504349) (lf 123155771916316) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218715) (lf 1117024657037197364) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 12819300408) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 864776894657298448) (lf 1826977) (lf 1826977)) (node (lf 48933703852103) (lf 7896071247040891846696) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 1135030263882940474) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 14764703752) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 127554489745446) (lf 4764803079)) (node (lf 96218744414351) (lf 1080969471201902608) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 7600923345159537033262) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1990771) (lf 123159127375948) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 116561319460880) (lf 114361826410556) (lf 3422724115)) (node (lf 135801968320663) (lf 7084333436405832597532) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1080966172666970164) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 6376062984) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 954873085252239432) (lf 1044949469739286608) (lf 14698111115)) (node (lf 139101174472861) (lf 1135030261869674524) (lf 139101174472861) (lf 139101174472861)) (node (lf 778331) (lf 7822320307239519846454) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 14093639762) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 927833887449874448) (lf 12953329821) (lf 12953329821)) (node (lf 127557309112518) (lf 954855485617045544) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835915945) (lf 1080969471202000960) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 666609716570521612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885787659) (lf 3178857) (lf 101167015591986) (lf 2885787659)) (node (lf 7583834129) (lf 15033008144) (lf 7583834129) (lf 7583834129)) (node (lf 102157552558725185994768402) (lf 9298059828740921819182) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 138553498501196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190509587) (lf 1080971123422527516) (lf 8560280145480326545468) (lf 46731190509587)) (node (lf 66524816023593) (lf 1080949679992504348) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 123158724673588) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1099000914021089292) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 123159128334414) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304824) (lf 9297942731852075089960) (lf 106115624304824) (lf 106115624304824)) (node (lf 942147) (lf 1008926175512969270) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 108858027212870) (lf 3293449) (lf 3293449))) (node (node (lf 88858040197222780681601030) (lf 963865983540641808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 1008923975550156840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150666052578913616040) (lf 8043744292016778559552) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 111060070252556) (lf 3506497) (lf 3506497)))) (node (node (node (lf 15944059559941) (lf 3309941) (lf 11946262578) (lf 15944059559941)) (node (lf 133053122240658) (lf 1135023662652096528) (lf 133053122240658) (lf 133053122240658)) (node (lf 8929206034056095482002) (lf 1008922876441165870) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 8043744303011894837332) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5838659591) (lf 123156979802158) (lf 120959835799626) (lf 5838659591)) (node (lf 94905178124558541550665770) (lf 7822284264148849655836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1117005965339246644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 1004423674323501094) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414155484147122316) (lf 123159933640794) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 7822239234749645635624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 7896107285733515526202) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 11945787400) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 131948911951888) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 95662612316206) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 954873077803089992) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293515) (lf 747678909252026388) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 1044916484659019796) (lf 1597579)) (node (lf 15772016811) (lf 963872580610506768) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 7084387489496965791790) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1008926176720928840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 3441023) (lf 7674737348549831868472) (lf 1140973581)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154714497172) (lf 954863182198259764) (lf 134154714497172) (lf 134154714497172)) (node (lf 66528306077785) (lf 9298276037806919712880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1946378259) (lf 107215269232704) (lf 14764834908) (lf 1946378259)) (node (lf 68723839311925) (lf 7896134290838605381660) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766813) (lf 9150422830154240180278) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 1004423675799896124) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 963856087935844368) (lf 1826971) (lf 1826971)) (node (lf 48933166964745) (lf 9150449844055423057960) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 7822320312737077985344) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 936857579513495560) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 97867943788586) (lf 11208417415)) (node (lf 1071961176664260774) (lf 927851479636181008) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353737) (lf 1008911881324724270) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 123159530078284) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 131954482479120) (lf 127555966140476) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7895990175650529263644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 105558217064500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708339384) (lf 1004396184787566604) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18143888187405) (lf 1080973874818842696) (lf 1044949470007853136) (lf 18143888187405)) (node (lf 516155) (lf 6715398561528040243240) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 9150485880549023481910) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 14764728412) (lf 3195139) (lf 3195139))) (node (node (lf 15101075617) (lf 123156576927760) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 1080956277062467624) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 7896134310629814681664) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 9002758782482003574796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10403029131) (lf 3342697) (lf 103366038880306) (lf 10403029131)) (node (lf 1369155863667081232) (lf 954876376337989648) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 120410953392339) (lf 981880382318805038) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389300) (lf 8043735292514105196622) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981059645083369476) (lf 878307491728326696) (lf 9003056046445689634876) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 7896026204447548293148) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 113254932774964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 846758100181942292) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 981901280086278228) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 900812289283096616) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 7379562422871689527354) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1099000919389798492) (lf 3244301) (lf 3244301))) (node (node (lf 100617059377319) (lf 1116988373152940048) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 9150566937645734903848) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 9298122889031309770816) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 120955675049996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9887797112474236461066) (lf 3424633) (lf 9002947954557074407474) (lf 9887797112474236461066)) (node (lf 31339638579221) (lf 1117010363385823248) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 1008923975952810030) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 8855419056655101018196) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 13086851124) (lf 115462680232016) (lf 1499287)) (node (lf 138001394393267) (lf 8855301932278463594524) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 1080980466318344244) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105000128732) (lf 11409285162) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 127007486189767) (lf 7084387486198430908456) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 954865381221695546) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 936849882931986440) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174537) (lf 864791188308672528) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 981880382318608430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 1080973869248512072) (lf 7584211023) (lf 7584211023)) (node (lf 3457357) (lf 101165002326036) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d629f84f489e714fc27944f78a7e13da8b3c36922cd151e29e85468a9714f42a5528f86ce4a3a945c2e32515495e1b59256a56f15f48f95207836e481a8cec5412339469e1a491a6a56714f495989f88edb15e433a40e1816e099c3b680e0a56b00ec0f852b38a9a095468b52b1a2e607cc2c883b88f071e0c0c652af818a02fc90f91eaa55b15e42e792ab8ace19d2954c10102254a9e3de8829909620a23ddc8810f754a96307862ea547086c18252a181fe0bb408b529f836a044a94ec12d02dd40ee0f681ef002215740e64ff39fe640ea94dc1bb06b54a663b88876a52f00ec94681f0a52b16642c886baa52706f408c529180860ee211dc72d047606aa947c0430b360e4a946c0970126008a945c3490d1a03fc15e52898a421522819d03308fa122c8065033a2161214807447386d611ca7f9d033090a3fca943c1b106264a160918148a50712148865281824614e493f844f106a20dc44d88910eea20940a4817d095d1dfe3ed877ea4ff049c367844f09bd49f636b8306a4f713246ec527989922f5a93bc5910ba549d630586090add0ae61a480ff057121fe440887ea4e716442e75271a02e446c23f911288e7193c239526f86d6127a936c12b010a05ba935c1bd022911ce0678472a4d3471492a856ea4cf0ee41de8401072549961b485e70add497e29e925e86130d1c1845263831e49860cc8110a4bf06f42a4525d8bb6015c2ad821710aa1e6e3e6879aa4b706d40cc8172a4b3031423a52578a7e150423752558b321654396525384360c1a133c1c504cd49461278c42a49f0dac0628472a49b1b5c184524b86d611ca924c5ab009e491e42e875790921d5a922c0ff057d490e2c881ee86170d1c1855241868e1b5c185523f825a05d291ec525089548ee39786570ddd090e1a58242a4730d140db8354a44b489491852378bb6177487d5235847e48ce30b86130add48c60e180570431153621f854ca45f0ef41dc8407072548b688b83a121cd48a67ef92291fc548ae10582bd03e948a61f18fd6a44f31546d4824b149548963c9875a9ec702a40568f62a4471c6435f52218e621bba90fc101098148761a386410c8a0c3290dc3e5223d48660c781990225485e1a386410c8a0c1a90ac1c300b60862909c6770c861272908c18f03320462907c57d0ce91dc642487708ee71f343b9520d8aca159c37151738b3645ca905c0db02910d661a281bf06b148260df835aa40f0cdc1ad52058e660d428a9c08522a600ec01152038aee1ba42fc52018c76122c05b80df04ce1db63d2876ca3ff478439651fd86ce150c2a08392a3f71ad439651f98916037a8fbc05b042d47d610e821f07b51e9644487a4a3e700c40e651f18492094c4e6411b8a7a06fc2a64117822e064408d51ef819e11da152c341054947b60138fd8a3d70d9c01e809b072547a6155917284df008c081826f0579479e03183d6a3cb04bc09583d68eef22443bb51e3820204628f0c6d30da215ba8efc06307b10d761a282dd06b9474e88391d321e147762f183d50db215ba8edc34506b947662bc86b70b9d475e36a851f0e09475609284e0a3a70f9c7ec44198a86026c20c51d180c60f6a8e7d10707de3f628e6c3350e01472e07f81bb05b604628e4c6cf024e0be28e3c3470dbe4716304872ca38714f42918548a38314fc1a386e10e5946fe0df835ca37b193c067827682f318fc2b786890cf105de0bb818f02f146be2ad91af0bf146ee2c4803906f11d464458750a373183c31851b7805a02228dac019011146ce0168169011146c637383ef0bf146be4308889109946b6373848d0cc546ae0da8114a3531ba433151a78d2e042c15e51a5814601f28d1c61d0889468632686e104f1467e24280b901c1467634b810b09811dbe434876e8fdf1fbc444875aa3371ac439651998c1a18c28cbc60f0485465635691938f6e226c43d51918daa13d28c7c53d0a9946061b491808bf7164410782b1856217de01f81f28a9f17ec2a785f6a31b043c8c5c10d035546062f3806d07b102fe06080bf03551e2e8c0878a8833186420c5189869618641214241869609028c3c5430c3210728a9c15102ba02140d580bf0112008c0a8815d22a5461642b85aaa307150c20c47e590921f923eec8890fdd1cf639e87dca303222442b47ff90e21ffa3c9c8890f25206e08081aa8e8f1d1c40d48598b561d063a088588fbf1d043ef47f78fe621e440c474b8e961e623c6c88b0f1908f61a5823c8e971d2c3fb517f8f1a222c3ca517d91121e2a3d3c7a70f2f21e43cb517b8b0616aa3b5c8710ed545e608281090045040e0838103004545de07e80fb00450d6e1a2835aa2eb1b5409784f4a2e7010c0f951718f82226c446467d818609da33bc67d0ac219da5bed17105a60b141688b7ca2e345c469882c7173d45c616482d516e142c63138623216145be061916d8c8a09da8b5c1b522d303fc08c5167825604bc1ed5165a11e0f9c84d51638326066c0ba5157a2ae24bc8b0c8b1049e239a8abd15711f6092c45f494d929a247a8afc0c3004615b413c515d849a095c4e550dd8c46189c86e5159a2ba45646fe84271c6d45767298e2522b710bc2108a64a2b310b42118e06a2af093412b88aa929b23b4126894ca2ab00ec8a9c03f03554546126914f84ae277a8a6c2df01fe045a8a5c02d01dd) (ReplayFast.packedGroup 6 0x4be643487d08b0b4bec0dc8549263a10f467b808f19d24be466692fb061e242c27d85250a32346c68787330d920f04125832d1972049c989883b107e20d43ff88090f9222341f883f307fa0fec17d82f90dde47dc2c2932b8c764752994c0e901c6008a993d26302e14c960ef82bf0342465a991c1c722ed4c860b58116a63b4c744fc48559016215298fc82709614c7668b92fb04ae0ccc666531b81d6045a98cc3bf07f94c5e1618116a5db4bb467452fd886233a297dc9f91a2614f497e92fb15b20cd466681b1065e32e4944830f121a092c602834b0c1e46e495285bf0b6633a48f0872d262e13ec28585050dfe3404687863f0ade087c120823f0336077c8c8845f0d314c5e6748079087a33dc091814b0eea20d40de93131a1e4c5628b8548a6271b3c1e084e0a623087c2f4530f82060afa088c2c302214c3604883fea5f7345c97e833525f54c2e37084f8a5ef06ec97b411f823e0522984c4f909ee117c299530783260684088530586de1a1407c84b0a5fb4bf4689530381fe0af2963c5ff258d4bf697e928925f2333419d89f904963014980c21b0c1e08fc10692a484e31b6c098827106194bfe10d8240a5fb345c97c92fb999a095c4fc52d98be21cc428781250d920f0437892d909c14be694481bf25ef0b948ed52f5906a1dd2979c13909ed4bc637892ef8efe225a976c42f084a336c67b85c924b94bae09386cf05f54ba609384e0a5cf064c0d08112a5cb16440f852e38372463a970c12f09ed4b7e2ff83fca5bb166c1c852db8d92138296cc7cd11294b5e0da80eb02e14b5609c86e109ed4b4e39084c2a5a30bec10a8240a59f149496152cd81a6044a965c0ff05d94b2607f8114a58f023c1fe52c58daa13da961c1b90a914b0609286c9089e137a95fc60f04814aee30c8240a5134a241ca92bb13f14af63b5877aa5772db41238255180a345c30782290c5e08fc95cc57b24ed4ace36484dea55f03ac08952a390d22262944cd1319b64a245b651bf868a46fa944c1bd25654a06018927f8af607323c3c7490f0d49c61be84c2a4cf1b2441e525d8c1a18ca929c243232e185c2e75245812608f291ac60f047d48ae3e082f8a437033c3278278a40b004400d80eea403183c116823ea3f321a437a51f78dde15dc37851f586964aba8a9c02d22a508ee1a5823aa3e3140494051dd86d2499a8eac1c324b9473e91581f084df0d2413751c5869249128d8c34b246946b60e29200a06740cc93848a5805247e2451c577235922862bb91b0913f473c881489b868e4a8a448c53d2511223e29b927e91170f9c90d48898da64712440c34b24a521e612a91f090e30cf4902484b8bba47da424c36923e920f629b91d48fb70da48ee42198386086210bc1c3042d0f2e1b183ca86e70d841b9437986c20de2153c341054d07760e081dc83b307040ec41db8382076a0ebc1c103ad0f1e1b183c685530d0415442a386820a8a17bc33f05ed09a60e2826886a30cf41a8445986ca11621bac36106e90dde1b0837686f70d841bd445586ca115222ec36508b9115e1b2845689bb14dc26e44e18a6e13821fec53b07f9136e29b84da8f0b1f6c3c247d98fb61f623e4c7db0f911efe3ed87be8f6b1f6c3da418d9096063240fc84b103d1df6425877c9003212c400480b9096202a3e6c84b1079003e3e6800e8f471f343d147658f9a1d923acc7cd0eb11eae3e687aa8e9321243a448479092211a3b1c8490ec521be438886e901321c440447ed90e21fb23d8c8810f61209e44088268fd722043f548699122223a41bc891106d1ff644887fc8f8722443e147af91221eba428c89b10a11d3644d874c906b226c41a48239136208a401c89b10051f0644d87c08f6f226c3db484590d22112418c8691061210e43c88428fe721e43f947a190f21e823afc8790ebd20be445882e9023222c408479f91161e7a426c88910991cee444873a902b222440a471791421c5a44ec8a50e2d226644e871690ab228c38b4853913e1c5a428c8990e2d156e428855a909f213c2ad484d909a156a3c4c8550ab51e1e429855a831b1e1c0c647858f1206323c0c78503191d363c0818c801f1d3400747498e92003a3a2c745001d1d0e3a1800e8e7f1cfc007473b8e76003a17ac33f05e90be619f82f885f70cfc17d44df8a6e137a256c539095912be29c84ae896714e425944b18a7212c21fdc53b07f50fe629d83f887ff14ec1ff43c586c60f121e4c36307910f0e1b183c288b70d9422d527d868e49f28c8c53f2321153629e854ca43f150490f524d868e493292cc36b24b147a62cd91e8a42b177490a51e586d247928f3c36923cd47be32791eea3a30da48e851c38372470a8e4c33f2391477e1b491dea3770d848dd51978696465a8bac51f22e908fe1a5823e883b150c20e44f18a7e13c21eec36907b90f5e1b483d687ab0da41ea44178a86105a20ac5430829106e2a1841a85770d2415d42bf86920afa160c349058111be1b5846e861b0d1c1864307868e0c1a182c347060911de1b5847688e30dac238439186ce0e42262c5410989130e2a084c28983150426042bd86920af21c9c36707250e3e1b3838e87170d9c1c5438d86ce0e321ecc36907b10f6e1b483da88eb0dac23a44bd8a8212f225fc541097d0d5e1a2835686ab0d141aa45498a7a152227cc53f09f1)) (q (ReplayFast.packedGroup 6 0x8d414786e9180d514ea1885771e95514600a801d011146a62428639235150c61309430a89f0d1c1a4937aa89b08d412d48a18bb62282a25c04d248e16a2a24cead004e3b22a23c5810b515116321924aa887190c2b753ef86920d2c921820f27dd50fe0518048a85b015c02c8efd285a3caa778cef1287e082c9f95441a3e6044aa1fc349069640eaa1ec03101dd50ee05e873aa873095c1278c38a86f15ac33a54358c86031424b924aa86700dc0275431868e0d247a894051e1150be02b807ca85b0d1c1a5942b8bce01b411354298c4216a2a13c5db1099509612b824f1869508e10591f2a843316c1258daea53328ac4e8824d14b1229694c88a4a83f0d1c1a494048cc315d41438660a83b1d1c3f1541b8a7602440c646618c761982a0cc74f009d505e8ad8e07084a291aa0ac59b008607d2a09c5c50d715046200918086e716041b9540f89c64742a06c05b0bba0f22a05c0590101198634f848b0cc109ee067864f04f5502606f92990cc117d631085f4a80f332c1258c02a80b191413a4cbb862632eaa01c2eb0d7d50060b493ff80c60222918c5db24614ff62bc8678a7f705a48a54ac995962b2418a8adaa7f30e842c0803706f14fde2c78390a7eb1a8c15053f38346065408c53f18c8649629f7c1a3032a04529f6c1a3032a044a9f5c57d03994fa61a3834904ea09cc2b0801503994f9e21e918ea7cb0c7c43853e3867e1b2c42853e1a7c232f418a8caca7c30c6418f8d5ea7bf0c5407c868504c60b14152887127bb1edc3e753db8ace0e3c9ecc46b09894f5e2e3862ea67f193499f53d58d06098c16482a2a6bf008c946935ea7a701e40d7814aa7a319a43389232a79f0904121821f03c615ba9e6c19909f14d0e0489342a797111c1de53c98e4218ba9e3c1390dc213d2090c66d0d7901d603a812102954f1609186cb05f14f0e1979240a78311148c753bf86660d6a9dec68501f20a9a9ddc2e723b54ee63dd87c4a76f143c97853b58f862262978c31b25e14ece24984f8a763042c26253af8d021aa29d6c12902dd43de914888b21ed032606680c903554eae232852ea5f72e2c5f592fb1555364e36586c91b254ea61a3812d03554e9e096830a9d373a6c546842b1ce54e9630c809b08354dae07c936aa7471f0c3e853a18d9e4ba29cfc12d24994e761628a10a737191433c45d7824a140490545d58baa15742eb4d0f825a343a9ccc21b0615212630c89f90136090c42481e103c60e4420e539781f21a140c693958f7a0a929c9c09703d2090a9c8c0e501da008a9c7c45f09814dfe9bf813304e5077601a81dca71b18649b6538b83420b029bfd1bd26fe09d29c4c0eb02e54e1e1999208a70b1b243785383a6c205229c0c32924114dfe32684f4a6fb098c8e44fd39fa6028c7c5537781f24dda9bdc0c304e54de608584c2a6ef14e419f868504c60a949bac7bf11394dce047808d18dd4dc69468242a6df0dac1b484f2a6db026c121536b8d0a0a929b4c119022e03b48bb531fa63e201a9b3c78510194d960cd9182a6c74bbc0a553618efa1f1a978c1230d964bc40a553198bfe4c629afc21d04814d7619f87c10e9a0be4078826105794cae0cd84f6a5fb1d0442752bb83be08fc11e872103420afa68bc45f233933de194932a99d3086c4fcc09b2575047e3a4879881ab035408f474387921fcc3a142a193f24bf468b82a1083e33a48cc8cf699d30a842128ce8a6b704a40718172a6b31c7c38253578dbe088c1855341868e4d029aac59707214d4e3e681250d92063425584dea5fb4bf41505351825e14640ba534fa2ee04629a6c55f0ad619e2135c22104d54d2e1be83b2a673052c666c77d0fad30162be86788b0b06d40b742a18b0a33344fc82a104ae092c68b91b918094cae10d835b031e064c98e53018e364bfa2c2c58526714bb60c9835a9a3707a4135c26b0045344e2bd85d29a1f086c9204cb9824632e2680c1290256008a66dc101098532e618d92ec96db20dc402490d8252039c0b9490b86da0ffa1b8c7190e090a8615089f90b0a243468981b924123334128825704962db468b8c05260210fc21e860f19ee023c2a48cdb19d2346c6028585241233340dc890d121613ec28c85231a1e340433b8371197204b444d821b269608fc0b481df23ef46f4819437187821b243998315024e4c4c41d883f106a1ffc40487c9111a0fcc1f883fb23920bec8fb86ef06e24caa9a5c12d11364cbc0b780c300624a329a4c20d256d4d1e347872ca68b0f049a1c60707f94d0636d8309267f1924396533d836e0d6a99dd16708394cbe096932ea673482468953378bca089a999c6df06154cc60da811895b31b5428b87048543344c6748ad913f216144869209199a4cc468b825104962db460293011a36143c15053018c1e0d2c29e92a50b7e16cc8f087050e021cb42908ca78c7e19e2150c9f915b233a468993311a2e16149048ccd087a33dc1258c050c1e09445b6808f0a7601e40d782a1260232e2150c321067a048c36593330eea1ddc3e0874d0fa20be417d88710542085465381df047d4cd610d92ff03364902999c1230626052a998c5852412095c666532f84364c7697f871b06154bee09192ed8d960bea944c4f9237a0c2240dc5411035161698e928913f2161420f92ec8b0b27e497d8d13037216148c7532d8de2) (q (ReplayFast.packedGroup 6 0x1c6c8c14eb5811e10ac2ff83fe9d6306fc2a44ea780d613ac1ed498b8e361bfa4c3c11d03364b42133c63b04cd2166321847690af191433a484d84520902395c82310f51c8e2be820b03991c7610d93c2832f030c0774005834a065c96680048ddb034c002465da2fa1d3a2fcc1c3046a212a2fac167229507663ac87e6833f0aac13a40059dca067c00281690a7a14fc295819f03b20012296c22f0e01076624c81690e3a14f429f822f0e0214ba002c0051d9906a60e18573284d067e0028f490e3a15040cf85430a5a06a437286ff0e0a15f495b8229045e07dc9e18ebf1daa529c2ed85730c423b042f9886110c645f43a085f51d86076475e928f1d9e3a9c2c083a1285107662c18235053e07622fac573045e508c75e8ea71da2160c1d49428835314b40028f490e4e1c740d4853d033e17d4a48872b045e08ac3178241061617e432e857d294e508c3768ef91e423c1478a823505e230aa376c19f0e3a0c2c0d4872704821bb47878f1f1e063bdc31082f1046a30b2376c1a90e4e090429e86ed1dde1c8c77d472b9e921c9c0d4853d1da63b5437386ed1dae3b1c2be82292846090475f862f1d7a1c8e11a8621191919767b08f5f0dda3c8a2fcc5f90dce1bac76a822f1e4117e67698f5d0dd208bc78f45f59e921c9c31785f50c423d3a2fac53d1d3914b67748eed000a3aec7a487270a7a14fc2a191e71dce0f8c31786211ca5001e1258c2c800b3b947a48f4f0ae60014a4d853f0a86001ca428f3d0a5a3c049248f390386176c1b2884f0fbe0f5c1ea80190aca47f4794839d094e0de401b8eb08aaf1dfc44e452da936521438e819f1e7218e431e8f551e1a14b418594a6800f526c0038f0088a71b9c32e400788a63d242b981c30bf2155c2a9863724ae17d47aa92b703ee3cf479c800710ae16ac1ca839d292a3ca22fcc4531e921c7439185f90dfe1ae42ed81c30ae649247a08f5507de1b9c4c591ae8bf3176c0e18573256e07dc39592571e7249242fc8365000e525442b83950b551cae0fb85db038615cc29f85430ace15ac32183dd003247f42fccf3924923cf47948365109e0e7442c45f58bb6070c2b98f3924923d041b283ef0dce18e48d744539e92114c34f8f3c88a73d04a4d8f551e0215f41f78f490d3615cc0e185db08a6495c33a86e50bf2218479c924906ca001a229c1a929361c9c120872b034a1c8c29f85430ace18dc2b5864507ba00648e791fd0ae63ca49248ef506c208d48ea44518cb23a221f2c23528a9020600e80ee800f176c3c9884d246218f431c82ef1e1a529c7aa400587ca523c0408f490e4e18bca428f4f1e7215cc0038003000a150479792490bb20f9c31085f510c21f7442683c90c72114c2288f55093239ea040cf4f291e0f947a487270c5e261c04084991ea9020604094850a8214fc7ac86211d6a028ca5040818ae617641f380810eca219c2fa408187ce016429e853f010204f42954987930e176479749879e5e1c8c32983e5291e1ae4393862f1e9252141b183e70ae63ce49248f3d0c721a7c2fa862110c2261c42654a38b0600d410081daa94329cc542844f14f914b60b5853d0a7e12642965485892a5212a43c6fd0cf54d9e9b383fca49315042a185830b023bd49478f2887cb0f947a48f551e7a1a7c39186b90a7a15042a18eb1004e0ea49248ef5251e0ee471352499e7a0ea47aa869f0aea160c92452578a8214fca435249806a080492443e5a9463d0479783e524ae14f429f94a11e71528ea518ee4a94f1914a52c0c304f1528e24b853d0a7e3ce47978f4109b2222c72654a189b239321bbc0390b120dda3a2c7470e89527e4138780a93b15ac23b549b8a7e150ca4cc06d0bce0f72296c6fd0a59525e3228278a92b150429f854307160e342b2801907b9524e15f8274a92306940cb8118a91f06940cb8112a91b1d7c3a9548b86721c129dac6cf276a4df2a44c23503b5521e0628476a90b150429f9482a4af190c92b5483818a11c28f7c36b23dd52063708139061551fe0dd82e923b54b7602192dca8fb0b7c15f5429840e50a2a3dc03903b551e62e885d30c1a47eaa3bc59128c551d63e182f8a8e7163c1c754718ede1d82a37c6b90e4218b2a0ed41d08a951b636a84f0a8d7179c1ed5469814601f602c83e700f9519e294812f0a65519609784f8878f01642ec83c6a33f16041d0803706ed1dc614791a9028221dc3b8919ea8c70aac0f954618b020e842d543c787ce0f1aa2fc2ab04ed517608084bea8b701ac036830aa7631a5c9d8545980320f62a2bc221026a0c12a2ac1db04ba514e3d0878ea863138c92c4eeb8e6e0d4476ec7ab0d513b6e05e863d08b53b6600682688f571f64443478984d21eac3c44eb98f4a1f2a487c4e307ad197e022802283ab50c40ea822f1d910756a27941f1e960d241a382750ad60d2c139801d044e3b6c75c863728a61c7c3808efd051a176c0ea86e91e35075677881c106920d2c1a28c07199e32a448781d5059a213443a865e9d733bc438f834b1d723b6411787011dba0a2ca2b4edb868e0d2413982750ad60d2c00e822727d23d2ca0f944f1de21c7c39494551d723b6c76c822f04221c0476e8eeb0c5e1ba411a8621192951561a3834904e609d42b5834b003a089c7a5941f1de21c7c7648efd045e1c04a2a8f1aa8af1ba411a8c06a8ab) (ReplayFast.packedGroup 6 0x196406d8ec129760512acec6772291566e0e893bcab3318ac8c755978e42504aacac7210d5e555493a55938d06557aa7ec1bd0a9a182c306872119b61524776d4fd1dd956460d8831d06a1563e233921eab1b06c419088710f56558aac5c421258156262e49587887e18d2951d2a30ddd56162b3856b0c3555ae29d92570d9e55aaac1c4f923020c32ab6c14925df4bbc91d4eb98d964f8cab643279d720c9aac0c4670a7d55fe9f187ce820f0af415d810703e155f62e48634aaf711842605579831e0d6aa8ec50d2a3955de0fa8212a7b71cd432b85f127b61a9aabac123062e482aab9c6690dfd55c690d919caadf4f8c365831b2adb223437752498a724924364956b906e2262ab4c58b0b9d4e0e8e7831b02464e0aab3c58b0b9955061be95409d7b185475e5565883e0ffaaadc7212ab5538ea7187d6aac71cbc32a86a8aac310a498f53bb837e4eeaaafc0f928a9551e43f95470ca64ebaaaec1e1008955362d1954caab70bac33386bcaaa30bacaa85559aaaa15baaabc4c1097a04241c7555586d60d9c25e555386d6193c2b755518e42553e2e586beaa9b0b3403f55478d0a03e438d8721104e1eecaa3554b8d9e049c26f55498852023c98f5547895e4dac226954584c21942357c461243d1aae357870b0d55550e37e8676aa83118425e553f837a1532776c72107160e3c90f92a900363bb424a815501dd54f603c8fdcaa77132c98f55398caa1bbaa9bc09d035554d60808f04aa67224c44a887f10161aa4353839d261954c632c865717a954be387923aaa5b366c6ce92c11b4554ae1f78fdcaa5338bc70a865919b9549e72e865919d5549692b8b6d2581548e27c819909895486210951f81224c7e07c931eaa3b1bbca8dd2ef0291431e1e090c6aa2f545c63d95198cb60a825b2c6570caa2d92a8bc6570caa2feaa8ac86910094c7e1b78685263d53be43494eeaa2715f489354ef8e5e1954a77551185861afaa87c51f25c153e6a7c86a885f71c2417d550d8a6e4ed262ccc5918ce308c6078c5f0a761cbc34193b4aa1731842128c6caa13305c1318c2aaa0f007400d809caa0b042c160550381f212ba9dac34127695406092878490db18a443686aea95352a4a3d537586821a149ba93bca9ff063c27a531fa63e0ffa39fc04d0ea21cfaa7ec011071d53ee27b84f10266492aa7cc86910f953de3679376a9eb145c27b54f383120ffa916d22d1f2953c62208ed0a9df142437a54ed86fa186aa75c0cb035547e68fc87d0a2cb45947e354e98b120deaa73c10b057d1fa61ff88030fd1539626686550d5d51ee2c4947aa32b46549de54e390160ffa896c39f2259538606594bca9bf06c41908870a9bb20dc3e854db819211d2a6cc12526c64e12a6bcf9b02f743b41cf9118829b05340bd814ea9ab195c39887790efa21fc44a923b0dea1c3ca6754d3883e463aa68c36d0985533e31086a6a99b12549fd50b1a51e47ac11e50a9871e025c11e50a7a986010c30c8eeea04f27fc16489e69f0742c48548621214d3dbe8138f8303fa3dba813c20703f6409aa65cb7b058a2daaa64c5151d61531e90d82c0a98b04e418654c3808607c2a60c7af0f7151f6049947c8f17081c2c194a30f1616a2a5fc3510f561ab2228c65708a11ed63da889ca97b0bf413c54bb8f621de280fc6cb26ed406e3109106a03340643138623203d406680d8621203152e639086bea96f1cbc32b86a8a96b17ec0d554b3a52207caa58c80b110952be3ab8798a95b0b9417485d4a95745fc0ed54a98f221f948dd54a1888a526e0de918e9fdf3c1433b488390f6221c3db87d9054e05f41a847ed8fda220a7d8cfef01463ec2a4ac7d906a15216394872704ee09d417e80c7035551f6030823ca8ab0dbc25853dba7b6220aa14c619088d509e0648476a8371c8435c53f183be47f2041c75f0f1d01fe34186ac8007020c001807e90db21fc43653db90de18a29ecc6571cb14f3e32b82d321154f160638276a77f100c8ef53978c7602dc1344267816e099a9bcc12901a14d4691993cea68b14e49cb532f8e3618c2989c5df07b509be2b6826e9eab1a3c7aa44538aee114a8d4c28f23511dc62bb8770a5a315cca1451ad850e46b2966c34328354b060489344a55f0cb49975257824e4c4a924c50125813b5e0838ed6a3fb03fca3e51d58d1e4f628e7c31b2789343e1978d0ea35f06e49a85175837a478a425c1c31095456e24b93f08a7f14fc8ba4f6180ae176c10b4f5f89c60f6a7aec0311eb305ac0774f558ada45e4011838509853d3e05f80ee9e931a5c9bc4f418b1616343964f3d836e4efa78fc51d1e3d3ce634182a49e5f15ec1094f29865a3c8e10d94809e43018402e82409e3f117c7874f15803a00540b180889e1f04bc27a4f05836a4aba781c7210e36194493a4f0180820e3277dcf950736439a77cc199032205c277bc01b020a4f6a77ac5df07b93bbe2c9838e9ddb1ca439085410212130c774c03d03553b9e8ad8a57085238da772cee5151610b452b4ee5886610bc7294ed783ca0afa76acdc308523692768ced51dae0e847684ed79daa3e441cc8f989dab3e3476883a721c93b4676891049da7160c0ed4ed1874e0e6c8754ecfa67e09e2766d0bd07c642d2763c5391d213b0e188831315a93b0613182949d7f179c036851f07b53af6308856e9d77)))) (q (q (ReplayFast.packedGroup 6 0x30ccb2e8c0aac5b596464d554997ea2fe45fe954917dd5656b3e821122a2501cb3f90948d5759f4108859f2c5616fc31586ab2c5a564e8558cc92a170b2469650ab8496416e16982cd17dd4006125890b858a306a355c60d2c5a400476a860d199217f439095d52b2a04046e1892d1b9e49d404786592156242c35550018e3606cc1258c012d02564c187831d0e021c1456081692c2e542c32290010506416ab40c1b304963004648831f2cd6305ab3fc2d30592599eb338d2eacfb409c9cec2112129409e9ce902714714e769ce82d3059a278a9ced39d054159ee4f5842113d959e6a0b8ee7147959de57a931f15f159d6214842f1b59597661b9549187537266998c451b9259746ef4c1d983a31c462b9549190959ce57f9671849e2adab37c24f2cd230d49db8c1eacdb37c41278c44acd71a0c1669136acd3093cb2154e9807253a2563c9ff158e283ab33c24f1815599629d956eacc7195c32c8a76ab17290c4eb8a6114a6562c53c51938d0636fc6e4936b232652dab2ccbf3197a3304b2e8cc492172214321880b12161312ac9d1370d06305a03fc7372cb201fc0d888851332267c4ce89931052564aa90ca4b13be28445348a7f2a42296ab30d661063e0c844c85661934e0c744fd565f803e0222b2ec0912ac1596e3418c14abbf4dccb2d824b2bbe371c2148da8acb74dcc60d8c5518de558464156598e6e58343d5807eacaf063c2a55655a36a0e3ab29c8bd24e923ae475824b1239594639b8735146d593e1258c18958f09344e44ab5ac9e271a559cab3156a2b1c80f8abea80f501c12b824f17e5593e4fb824d13cd473638d91cc9a3f347cb15564d98c6092c6db564b93c20934549563d82d2044ab14c4392935347e8a88d1f2c7a587eb14961eac7b1c84265963d037a592666d8407231d591e126915d1392271c4eb94f713b159168a887211a3e494426581bd231e58ee2038cdb2c75590e61a85f1188958be0d8962ea4a328a49288a48ac8358f4b1dd63b13ad58fe1268a2aac7b58f4127824b1bb558f661d8257190158ee518824d14f93146b1585bf2c6e58ecb1e8da504963142b1ec4cd099658f41258dcf2b2a3762b1ecc7f2b2a31dab1dca47099a132c538959514f558de546962d991e092c6f5562bac5658b46f4824b191958b612b9636ac5758b45455251849a273a8a8d62b22a237bc1258c92a2a34544928562bac562a42b1cca3713ee56444d15637849e30fa03fc6ad00fe1a04504563588ee127ab19ca65148e0dbc53d55ddac62092caee8c00ac6327d418e89a0ac5f0c7489b562d93b6093451a562ba2a228e2aa0c7212a823af2897d1bd225d58a612b824f1865589e062849aac4b0e04022560b8e4209bc15e960b24e9588e628824b148d46d600891b4ac43514413c561f98a6092c6d355738e3655caa91c71b0e42548ab0ec2632705586e3978deca97b1ca43938721058206aca7594bcac330c5c6af54eb8e521c9c06394eaac2f1c6c19c87050e02149c33c548b8e361494a455615844201bab09c71b0e021c142908678ac231ce41a8560f80d25802b06c73706a121b62d1873510d9582e0108278ac0b164c1c95603a19e188486655f58e361c04afa8678abfb581459c9602a97f2bac6658d6d062e2bfa89bc737297d44be38d822d06125802895c58125a13e9601f95c09f432bacafe43999f4a44ac1d383991f4144ae7d4839b225d3e967d2912b074244dab04c5f11b713eae0bd8faaac0f42fc1d48f86ac0b2b5c66583211a31580e6f8832315fd58062f082269df73bec88055ff8b260e2a081c019002207940818044abfb37c457f831b1ad957ee38d86690e0105fe341817e84df3b5c13755f98d0255aa577c311063a0c7c57755f7a722044aafac71b0a361c12af9d22b130534fe1698d3eab8b1cdc39c8e2aab87570cae284cb0992367a917d22f0b260ee2af8c1b129755746666814ea45725b4265893c9b2b08c418482269b1f37a46e184231b69347e394871b0e4e3d04ab3855f0c35197e098865e962b37649de8d2c95cf0cf40d88ae70296579c9a287750e1248ac68f4ae7824a048c6ca4adf8e6e0cf46c78adf15ce2c7c59795d11629363eaf381250246363aaf7cd9f1b96349c98f8dbcabdb1f9c3ac8050abd7143c2838e4c931719c44c555e98d0232829e7c31f279d579e0d8831d26725642af2c1b127bd578e18e831115d9575661f8dd91b860244aea55e1863a0c4455a4aeb95d62b5c1898cb695d70c741888aea96732ce412695dcabbf36a46ee8dc7263e34c2aeec31d063e2b1a59cc31d063e2ce2ae0c7290e361c9cae055db861a0ceaaecc5df07b1575e0919344abab36946e1931f1a59574e322920eaba31a0cab555cf8e521c9cae6c05f00ba06aaae5c01100260272ae4c0cb05fa09caa79c03d071d12c6340836f29e612c2ae3c26326d55256265817fa63e557c0bf949510553bb63908cdb1dda1522ae2cda9098e374aae1cddd1b4213346e54eed8b263bb2ae0d25503e956fe214808f2a7556f629d86812add56ee3068442ab731b2c9bb8dd8ab6f1a0cab755b584f20b02ad9d54710a556c60d880db2ad956be2ef91deab5b0dac24d55aba43a19d2ad4d3b905e955b63648507024a55b2ad3c26327c656963d68292ab4755544b755a18a0e36caacfc51514664b6451554bb8246) (q (ReplayFast.packedGroup 6 0x419618b8319160541866af953b1ac53ae665e962d0996331256fc2a1257a34c46ee8da91b8e35bcb56836f04c64182559c71b0bfa06cc1258ab311221c04a7a865318361cdc8558ae72bc22b7cb0687d310fe4ebc617c4cb0992312a60dd5df18aa320c2638c7a9567092c2fe8a6f0e6e42ac5738ab32bce564409187d31812308461484cb2a8d2b9e5fe8bf509965522537c24b03660a8495e8c1b185e4f7c64149938a9213ec38d85fd204e3ae444894f5132628a44e68a2d13fe28c4ae1951e93272b9c39b912f2cb62b7c3408995132614ec39b949504c64ed48328a45099a29ba4cac31d06222652897c99113ca0c4c9704ae78542269453489df1422578c5128a7f0122098c5734eb9a04e3ae451c8a3b145a279c4ff8a152b6e265a75cd661225e1cdcaf292e10cae596c75c89939326591c4fe4eb98a761cdc3418eb9292b1a0c39b8a1f292a285ab2dc99d1436591e09195e6a5c31cdc4f489e313da4b844f855e58e6e284c5358a81149a4b863419494a25f0a844d28a9514222894af28a7ea19308bc40086ab0c6a597c97b880121925a94b1b96a105921a0c30685fd2c3608ac8978afd1b8637b429d83230cae4b84ad3d5a71ad54b86115871b0616017cafe512f8e3617f40d9824b2bba58346368c910fa61f3c29d865727c61ec41498c2b04c20c1a864c6ab10024bdcb1b8a351342283481389f50e6e1a0cac887cf045e42262fe92f7146a0cf43068a650a7621443048635277e4224b2f8a8ea1131c6c2fe93e30d9228845419481027213e4030912ea107140ca924c8b8d060c64397950c98e314649704c5984961cdc9d7965b0d5130c61258c31063e42247668c58986331c46458c3118ce0f041888ecd21912ffe5ff8cbf199e33045f98cab1936591c6634bff84962fdc5fc8bff2d220f0484156ad863e0c646b756ab8e6e284c5358a2715121a0c29d8311276955ae39b833d13f6278c4f589ed13ca55ac4f955f98a0657e2b54c2631b215a9e45e88f9049624b2b52ccc904963002b0dc7372c355a8e047808d18d95a86696824b182d5a66191956cacdf581c85d56699b6a143c6f6564786861cbcab5c6830a0655aaad0d5a11b7558fe18a832113292006400841f25ee526cb15563bab9e57f2436c4251ce1200697b962b10024b3c97b962b0d5606f4400889122a21ca438d85fd236a57f4031806100be0174ae793c329ea206c07f964110da501cb2794f72be21324b4c55f1837a4bdc8ab918f245e587c2228407245953de16482570e6a093c61e94f7183d21b60de95cf01fe017c03093c3112245440388ab510da409c56389a3146e52fc53995f1144557f6017808890db2ad48a89651037a1ca438d85fd00c6018402f805d2b9e53d49e1881b01fe59048138ac72c8e28cca7b8a1490034bdc8ab962b10020214043917710d950e632b872f03660b4c9f287ab275d21b60de963d24bd200697b86ab22ae58ac0de886d280e454403887290e3646d4400802f0112017c02e95cf103603fcb20964f059250e4265922f2c3d50e697b91510d56455cb1581bd280e5a6c32b95fd236a58fca1c85492c761264954922eac7f4bdc8a894072d36195cafe86772c7708bc86a54398cae1cbc0de87210a92463c27d8515088a101c66d9641275e21f4434923b0d92378c1258c889003095c39a824f2cd259b4b398c350cae06bc191850f2cde536437a8c3d112a1df4400814f07ea036c1df94390a2a4bcaae8cab52ca2592c4d195fd146e29cc16981b12b22036c28695d090db4bdc8a886ab22ae58ac0de8729236a21b4a9781c70112017c02e881b245d54be0de918f0e42494422284cb2c7521b697b8ab522a25944b25886d134657f451b8a590a1e0b4cb1c87d30fa221fc434952f296d21b697b91512c5606f455a964b0cae59442fe963f0be221b4928918f08724524ac2920e90db17c432b85a310da18a4169886b132e21a4191850f0de958feb1f89d0ad3f10e4928569da8725a66b4c8dd0ab6f14ec39795b6ad3759b41258c94ad33092c63c55b78cae56dab4bca2f14e609344ea5695999e0b246994d698d9235a2b49cc4517e60c6460f569197e20c54603568f9a46302c69292c11a555a3620f8634ad1718d4b2fc1c72cbe5a12b44c72126061c6c117822b0a5a1914b44567f810e02148bb87290e4e59fab44d14d24220c2ca525687865a0c22b25d64b147514b638d852caccf0c646b6564facce095cb27567facfe46ac109801b22a553ae3908ed726060274a758022ad0b18249df871b045e071c0e487010e0a022493a805f2bf6190c27c852aad0736e41258c64958b2c041258ac4a57b325c1258df28d574bdc3554d1fa57a02ba355c2110d5617248a88d1f280e5a0c16482d32cce5664b1556838d56172468f940722a20844b15929324be045c07d816927f6148424c822f2d0659ccb3686570646422ab41c25704964f3c64a5681813a53aa68fc7212d02347c81356818d56172455a91510422167c2fe962b2526497c0de9175022e03ec9fd8521231e590424c841f0d0208bcb408a3714564f6c51d5681a79e592ab3fc085265246aab3ec24d131d59765158a29084228b2b22ca4b14d2108452d559981fe4a4aacac5170dfd1aae39086ab1a3f08348fe46ab8d5631440de918f0c56347cb2246ab8d5606f4acc9594acb3) (ReplayFast.packedGroup 6 0x7dc390918f0a9213ec28a8ab3038e2ce484481190422044c0698499092a0a6c7d884c10f5a1ec43d796410f6e224c43e80f926d60a9c37786f52962071413285830d921b1c3108573099616a44bc92fca11306640d0806f22ed2ce62ef840307a92aceac181bd0a9227f497b91570d5608840e3822922ee044c24c8fd2950f552459c83232ce527f6ac181bd25ee1aac39487270bfa1c8455a9089150e2acca45964b06321b2c4fe82df01fe4c0c76b957f0462071c8d58153294a457c0d580952b0927f68a89651156a409c40082632ade062c0c389fd1e712ace97b9089150e560c0de86ab15664ddc44892992d2e142c8b48ab501b6454432c83170246409c40086831d82098c3d987ad0efa1edc905817d05494dde54391512ca22ad42fe964b06761b2c118957f020203fcb20902726ee2002844d2f72b0606f48ab86ab0e521c6c39393a9245242241978891299f1c0411881c703920884b0991770c8a0c249edc19b1e9e044a914c1bd22d30b7c8b45089a5ee454455a964b0cae1aac8ab93a915664224b289583204e200434192292c7256449ed969701b6143414d87b10f5e224c43e94cf0de94f6e0de85fd231e152494c841f2b3e4f6c51685a32d3d48a68a888010d06409c55a964b0cae2acc8449651037a1f4c3eb87d110fe202c43492290d4e463c2a4841f09f61bbc37a86c90c422a144ee85152ba24a64a9783e708724d0c5335583a5ee58aaabfc7290e4e1784113960f00ca06aaab7c33f0d060b24131889d0f7e1f24ab5cf3929d7060c17c52638e361c0439487272bf61914184818f03363d3c93153a98e361c9c39081b5025a0cb49d3816f0612088407480e3265245dca7593a8aa935a6c12b966caa8f146c37f54eb807602648fe958504ed48a68a89027245152c616182df24531aa43418800a1ef1c6c1978701273e1914b0b4ab39566268a543ca871445222e91490f711160fbc87d54958a324b0aa3ac3191ac14af620f957d2cf14a2628d9572a3f31aac38d81c90e0208c4afa960f0c8613e2897c50f23f1372629d8dc8990b0dbc2658c85275d43263d594b6941709cc00e8a0a9ec73d8c7e480a31efd4226b30906194760c8c4f34c6f884a5a0a534ca6918de092c6e34ff5a57a2a526e4c6cb0e5e1a0c44cc26311321f0c8e74c8b8e421302642d4b1261931c62fe83ff07fa0db41df9522986304e4ac14c1da7a636d2606cded0496324256fc31f2ccd2b1e12689d8956759f44cb4a87a2ba2852512d63f132e0c6c50a49fda8ea1ee24c9c261023a0c22400d64f158d1aae3938721100218344c98087010a06d435582df01fe3b5ca75809d0ac64ea4b0546ab845e20043558635083e18344c981b515661534a7e95ff0e3618248ef8c712916021497b85fd04564e9c50589fd144a2b7c75c8bff181a0b245434c0d8e5e5a3c68e8d2b1a52202419f86cb0a6e1a0438b4a878cae1cbc1a08683181a098c3658319150d30368308d6697ff36ac6ef84cb1b912b7e4ff8a3b1466279c6458a14944b2b7c51c49fd944a30344fe90ab17fe092c6188a6f0a4619dc9e749fda04e27f2606c737058627f412581b315ce29bc18f865727ca1f4c3d8887f0526307462c96071819307634186a904c6581c6104a6f98ae30742658c8493fb1cdc19e956b2d5629bc4fe4a0b84e6006cb4049fd93fa28145018a0b2bf22822537c657063e1cdc19e868314de098c3658a879e0e1ed63da829294df525450d4a25854229bc543902714222a545128a7f0d921ccc9bb4ab39002183497b96a7132606d40438ab3010a45dc35596370c12477c38d85fd0c6a107c782967f058608bc7fa822b1b8630fc6648d2d1b9e36d49d3853b0d0619646b582632112543c3828de109f65492844d61b1bda4f8c18c95a49feb4bdc35589932d4e2004306967f0586021404391771e0a06d4559871b0bfa08ac9d38ff52c7a1c127fad6370e6e19dc7fa96a12d4a092c0d9868318da30ac64893e50a7655fa7fac9f51442598c18890c29327264c07f8ff5037a58ea7fac22f10024bdcb5389930e420b7c981871b1ff219143808ff49ff3072493a4ff5a5ee58dc35588012d4e3fd46648ded0cae2bf4191961b0c1a370c29d899305be1c840178ab3031e4c0c38d85fd2bfa59a4030830b2ba635ac84590df0d3a55ba7fac99305be1c8497b963726063fd4b52824b2d12574c9e78c909feb4bdcb1b88010d5618d4b53872113260b7c98189f52d0a574c9e78a8e956703fc16f95cf29d5264e11786ab132606f440092f72c6e063c0d686090c6a4efc30685fd15665a84b5283410d060b24b45961b1fea2bf46e18ded0a760c8c32b95a71326063c38d830b00c257f27fac71b0bfa092caee835118da32443e7853b10a234ce36586c918564a246434ab38d56264c0de880125ee58dc0d68a352c622834813960d0e6e1a0c84487ce932708bc86486ab100218d4afe854909f6007c02f8061236a5704a28860d2b1253f4aff8609277e107c97b80710e3617f418581c904e649d44c98ab31a6622448a595c32c5a596404695ef1fea036c8978adc9feb3fd411a8ff8a25f59dc5784d3395be3ae48978add1a66349468e8d290e5e195cade512f8d0644bcaa38af91bbe359c6df872f0cae5992aa3d06125c3098c82f5061983e0234830512fad26023483290611acd))) (q (ReplayFast.packedGroup 6 0xd449da87d3190e1eec9b5958f18fd1a76abf823089670ce48eb4265835a01d4003860d25ee17f4813887d2d4e299451a89db141a27d4510853b0e6e1a0c1318311276a2a0c13281c924ea4a24538865905321aa42648a7b08ce322a14cc6830e6e21ec44187b70f8208d479c818305e9099634192f7146a1cdc078810103923ce453d92750f6e4a2443d8a710cb2132435441ad80ea001c35592f70e521c6c393832f03921c043d790f7038e5a9c93a95fb0c8a49340c793da81ab1f64ac840758d564bdc2fe872104ca06b403a80d505be47f4981820d04c2486cae9919d2c6e586c60696a50cae3ec44bc82d30d3a35ac6ec833f06321b2c29c8851113a1eb43e48299239e034c8d58afc83a70efc09b84f881ab4bdc1328075035a001c30685fd2c6e586c60696a52d421a0c16481d301aa35ac6e183191565074eb5082c9181a586c2fe8d932b7235aa0a7c6af2ab103666b389fd1a5101d600392f70e4201d416f93032d4e16a203ac1ad04ca001c30692f710fa586c60696a52d420d0434182c900ea035461f80a70c1a4bdc6e1853b2c361c6c2fe8721191646f4261836d261a202438b86c91bc204e43da40d58cae1834b5185fd0e42092c0d993e518da1f4c3eb887f10161a9c2cf84c30c6a0db4ab24075835a001c30692f7112601d4053c41f2afa3b5203ad2f7112630fc003860d1b8637640d696a510fa5a841648c0d0cae5a8cb0d82650d5617f46428da50b9201d40d780a701562bf47f78f6a80eb36d42fe961b0592376432b8c8501f214e449589290d060d0438d8c5124f6373c7828afd064659a403c8d33261a201c402880d104e1eec3bb878509662c549b580d500ea053c0928edb03a603643a24d339b4a0db41dc4c518a7252dc44288291016063425793432582047422683bf09f23782449d2f7035a5a9443e96a105921a0c1a080070c1a5a8c606961b0e3617f412581b3063e4f9463f8c6d18a21f4c3eb87cf0a7203e431a87bb101621443a68f39083e0ff408e8261077e224c69947b591260c220d6c0070c1a4bdc2fe8721035a372416f930304c2486c8ce887d14ca586c5478a3513ea288453d853b067a0b4c18f86570d961a043da4dc9a5ee372451a49fd863227f26e4d2f7035a58dc003860d0bfa1cdc5328a8f141a27d4510853b13270c7c4fe41ad800e1c840d682df260609b40e49652835b4bdc51a81ad25ee409c43e8265000e183454789db257a27d43068a650e6e17f43908c8b237a264c19689a12b221f5c40594d12619264e18f871b0e4207241849653025a04e435789a1150656c453841ada5ee28d497b902710fa001c306871b0e6e27d453289db14f6283407c81ad065a2684ac881b10fa61f5c3dd92cd26d60474130889384520c320d6ca7b141a03e497b80070c1a099443e89f5151e195c4ed8a65204e1aac38d8231112606b40d889a1247e04b418491bd23023c14a32852891270c7c9f287d30fae1ec49668993052516a61368ff884cb4bdc07f85a92c6e5a9444992f704ca16a46e4963698a3183497b85fd0b3e17246288f631daa57527b1c24b03663244a1c966b1829372607f810125ee17f4b528d932c3635ac60695b92d41364e12581b3181a5a8463f93df185516a613280ff000e183497b85fd2c6e27d42d4830f146a1cdc5328a8f141a2884559c53b13fb1b2cab745a9a5ee040407f90272c6e27d4003860b0c1a03f41c98fa50322066435585a902de03ac08686772cc6084c85185c92c6516a697b80ff04ca58dc0038a350bfa27d4306833d14ca26845478a0d1b922882132c0ff25ee0994b1b95930b51224e16496a08b53001c355826501fe3e942d482130c563d8a132c71b0d561ebc18780ff034206440cc80070c1a4bdc81381c704520c34a42856d21120efc43e89f5257a183438d826490fb4bdcb1b47af838e1eba2d4c0ff0d564bdc38d81c70f5e0c3c11485a9112658dcb50887d0cae3032449d2f72d4916a6355871b038e1ebc11480ff032206840cc830d290a15b484483bf061e001c1088635083e0b0c30692f70b511ebe07f80fb033208c4184822104ee15b48bb45a9ac6e27d4132ca0d03320c3413080f11e7221f43de8657101627849a18a6a800f560c00381bd11221aac13285a92afe071c118948b112516a6ac18007037a4bdc8ab86ab0b52004c3d79089231e152428b8b388f5f560c00392f713fa501c8a880ff10020b24080964103320994a45871b0bfa50aca7a94f7297e08a4840810101fa4bdc8ab82112be248bcb03961e84cb560c0de80071122522c97b91570d561ca438d8727065e533a003d2f713fa501cac181bd22ae1aacaa482652752001cabf8231037a4b0c0b58112800f4bdc8a885fd020203fcb208801292a14e439794f715be364cab780071ad9099697b915113fa501caa486572b0606f43558a8704ca0cec118957f020203fcb2088010f5e19dc7e947af86821a0429c86570e5e06f42fe854909f61454a7b8d932545099697b89fd280e2a1c8a895490cae560c355871b2452200413286770f5e08c40e3887d112525e67e680a31f09224e0de87290e4e463c2a481131eba3d3c00e801b0816027243ec2c901e2066418682611e72530414947af93fa1aac1148fd28b534bdc8ab932284cb4bdc4fe940722a20b2434186570e5e560c0de91570d56) (q (ReplayFast.packedGroup 6 0x3ce0d78079062e52ea06cc72f0cae03cc29d80d902fe132c6af901f1a4105fe340853b0e5e4ebc442887b10524f8c6af955f1a3903ce6b18d25203e36fa06ac1bd0c1a18742fe824b036642ac14b8ae729162244af0960d0fa6209c3dd887f01aa03cc60a8c29157e31cc3da8c5c81e7092c61786810496316432c8c4b2abe304a06acc6b1822571c612407f8c1a409c03f8a1513ce28b44ff8a311452098c34180f909964dac953945480ff06f430685fd035a522c44880f3132a074c03f8a4314da294c32c84cd0842035203fc5a900fe05fc2cf968c82ff03540bf86590122290498f8a0683a71cdc50d89d314c2281451f8a5f04c61a04265865905321aa2079c9e92cf603ca0d6c7370c1a17f40d6853b04ca074c5408a1f132628220e9c1bd29a617f43068737035a06f40e991c32cc6123c2d4c4cb09922902247c6810a761cdc19e86a9110a21ec414880b10a212c452686cb142d09962fe860d0e6e06b429d833d13f6278c4f288af13e227a4365868324ea132cad941ad93da29ac50d8a61203e281207bc075037a001c30686ab0e521c9c39080f705be03fc9818ed70b52007c04e81ab06020bf411840f784ca001c03a958929fa06f4306861d25ee07dc2fe80a7035a0a5c5ff8eb90cbe03dc21284291b3503de0d692f7000e183403a94fd2b12099405381f70c3a06f414b85fd17fe3ae432f808f0a76195c397860b071603dc1648d21181634a41b783430d02132c1ff88071012209c38b84ad0d92113469593c70a2a19dc89840f7835a4bdc003860d00ea53f4ac48265014e07dc30e81bd052e17f45ff8eb90cbe023c29d86570e5e123cae18549238613ec28a80f71a5230ec6d08af91bae1a0ca9983230d921bba07bc4cb186634845788da32a5a0d0c07c80f6891f4bdc003860d00ea53f4ac48265014e07dc30e81bd035a0a5c2fe8bff1d72197c32b9659091e470c33b911a891f0d0c047853b0cae1cbc38d85fd0d3a34a434186a9110a21ec405881f10a24d0c36483bf1bae04e497984f909f61454226848f2bdd1a761a1808f0a761cbc38d85fd0d0232149d78d2115e2221443d80f9035e20a440588510e9a12bc9a186c9023a11341df84f91b45197e32b872f0e3617f461b8d251b7e36741a18683059203e429c84cb23261aa4130888510f620a442884af0d9211346188dc0852f17f412581b321561cdc5738a6f27ca195c18f87d30fae1f4443f880b10d231648c78549083e13ec37786f50e1e1b1436386a70ae60a5c04783fd07fe0d8c2c0839d288e23a497e429798d6132c62441ad814e099403a800725ee1aac81381ac84cb001c03a94fd0c161834ac4838b0d561c6ca45832f03921c0411896130f5e071c110856d0c8a498c926820b0336197a0d6d58929fa183497b81ad1476279c51689ff146228a434180f90996515439594b6835b06f4a69958929fa06f430687290e361c9c2fe80f3035a074c8e1832d247e04b428c96630f5e05bc18481ab01a6098404582970f661eb440587b707fe562c1b7936b1401074e2fe860d01e61cdcb3095e50cae03542a481d3133e290cac884cd0fae29b440585152b15074e27d853b0e6e0cf426484cb148226644e78515036256440488a4526a61f5a06ac73702fe0354504899f0d063b74ac840d58e6e32149d7899901aa221a0bfc7371392275c0bf89ce835b1cdc19e8a6b14c2281451f86570a721a0407c84cb275e221443d8887105221443ec84af0d9256442268a63133a14649e340f393da278c4e389f113d20244a9d40a7800e01d4ac494fd037a183497b85fd14d20a8405395df26e631bc2a481ad049603cc64b8891183506b629d85fd188634c46ee8da92b860d0c07c836f238614541ff8ac51bca03de40681af2a0103ce12581b32002320c62a93e506de538a053c00700ea5624a7e81bd0c1a17f45258a7f014e224453a84c72a41029e003860d25ee29a44ef809100ea53f453f8a392b12292c508902705423fd4399964506de17f41ff931f101a131c3ec8a752b22470c4d24075800e183435592f70e361c8403a826505be03fc9818261035a071c34e921b233a1d1443e81c92c16015400e94970e021bfc18784fb2d4a5a8c0798d6b1b862bf40e98775014e03da0e9c12309f6307207bc71b0bfa1f0440191c907fa074c6f040f3ad4617f4390833d049606cc39b82d3185623d447b8c6d158231fcac8853b02461f5c3e7935d0e9a579c40586cd0d9e03cc07b80a900f201dc3a183fc8e8b1aac03a826501fe06b434e800705be1c84981826123fa4bdc394871b0e4e21f4b538a3513ea28844d09631039249a439b82d3036219141a886ff0fae1f3c27d877d0f8255d48e48a7125122a0a132c0070c1a4bdc0d6826510fa0724b5396a52d4249d43a280a725ee0994b5096a5035a001c306807510fa1aac0e496a724ea1d146b582631b860b24b51860b0c121c844418dd90202053c6e786591252378434e8afd035e24aa34ec1b506721a72495c31723924d842eb4929ab02119c57e8c71062e036c40388938f623b02441d2f704ca5a84b5281ad000e183403a887d03925a9c93a87451ad6098c61f8dc305921c6c9b587bd10164d0c1df8db525823784944950f23f2373c57e830f035e1ed603c94ba8e8b0b2434185fd0e42092c0d98737185631b4a8483110a76) (ReplayFast.packedGroup 6 0x3aa699193768bbb3adc2458ea8879714ec29b805b0bba0f2a408c53b0a6e14e4745837d1cd50036006807a87870f0c9798510901f14ec1ef83c3086a20443f8454f8a7614e492e8e68886f1a7c29c84d281533d4c2a780a91e9a0fb4765855f07be3cb4a078f3700c64d8440a887526ce57f2054c54f1ea64d4c29d8f4d015210dc4078623086910de2af87dd102a0f0c796940f26c23cda054cecb0af63d347a993530a7602a421b880f0fba0f0c79688131062153c2b08f471e764efe29c869f099e11e4245847d1dc650c479b454f9ea64d4c7a68f3f07d21b9c29d86230a9e10d29d4c3e91e990f1629d853707894e8e24a9258a73f1254a1845118a6e14429bbc5370a7218e422a53739e8e0e8c79d536782d205b47718abf1e394d8631c85370a7211549aec47d1e754d4e79d83a51d5d14463738510905b134401b882d0e7a0dd29a1c53908fe134497e9323902a20b2986c8310fc50f0e29d85370bb20f0a1b9c53b0a720dca1e2c05907894bf629b85390172115a979c7dd10814b360c884bea57b1a2c90f52a7806e0dd2951c02d28014a2635283a90b5949ee273847508e21a3c66d43c98bb20f22934c0270099498e2158cf2a4a3505c6fe522f8cca19ac75e520b86921a3439651f98cfe1c8415381cf04854756036946aa353010c8d451d38b7616bc2b75155a2aa07d27f7cfef254946a62cd838ea3270ba48df51718d26130a8b4c5650abe174a8afd33f04e93fbe30781bf241246fc2a68feea26327bcb318a749973048c65c936127a544bea9490ab19a6195c70950f7a96a465a855c6552a31429e8c0908f07b1428e32586470e59424e347872d0c961312720ce4319c2195c720508f8126090280fc75700913fbe114857b1fdd3fe6a39858f29e6010c8cb4ff58b2207ca7f7c23f048200ec10785911f620b740f94fd38e5e1b2c65c91710ddd3f36320863f0e593ec610792769f4b1adcaa14f858afa19ea7b5c96d2bed0bde9d182f69ec71a24343856e9def183c9eb4edd861e482276dcd8304aa286276ac2bf05721a44a524eb981fe06f4346928b05c60454a5386bc82171a5c0854dc985c647126e0c68b06fa49c40d0841a9b7f171435f4d9980fa1fbc1e34d938d1a4fc26bec43d24b9358e38f93ed02d2059c3824d338cca1ae2641c4b700820e42029c68b0985014623684f88003014c000805096a7320c5a989c104962e72698d69d2d2d34ae1c595ff1a4b165c3964d1d9e821732637d53118dd325e164880098934f846244c8ba43205c2642d61f24a12ad6a038ab49907320c12b824d1351320e5a1824f136131c696e82430c3257fa637c2a117a6196c5f64c6d973e270c12b8be898d7168c5b548598946216424e4c5d85be45aa62cc319063e3592628c67f23f931266d583111af930c62b385cc985f168c3564c29898e259a612c6810996515260ec56729e5306e2f183d4982b1f4c3e787bb0f8253ac1524c118a4e1c1a45dc6d5117628cc606c33525352ffe38d862e96771c6c576862e962b16c42de91e0958f55c48d3410b82163d248ce8a11298d22ee36a88bb158e2a124ecc7190d7122ee36a89d90daa22ec38d82450c5e2bb44de4af98b7616bc8f04af581fe0b02576c5b30b7e4782573c2e90cf12b7601b86210ae6081c2c083a1289521ce1e085ff0e6217c428186c90c5221cc3e6880b09c206141fe4ac5817202dc837499386ce264a560ca9f17420c6c5bf4abf8aee46a23b8c02b0ee12ace347957a94ff1b54a7a4a6f837a2242534c6072619298e3478ef6943f1b54a8746af8d1e1aba50dc69729cd28462cd94c29417177c9df4a09820a4752198c331273d281629d93668f1307143c449fd8a8651e24d2c48f245d1cae3958e2690fb21f44fe89a51b7127f616582d71a9126961678d228b2b1654853499f8d9a2eb24cec4071ddd264e2c9856e92f3474c1f0c3e107da0f7c7eb492ba13642441f68fc692530f7c84748f7896e11da395c72b1c1d23d64b7897b089e2592474c5df07a90f867f183e121f522be2828e7c90c701ac277813a8a9f2044431854e910716540f7458b8b1615ec2e8487d97822e4c1668b74903f15ecab4478780721e1a403d4af00991ed684e848521251ebe7b68f9d090a3e4a3d6c75900951d1628d96348e8718e4331472b89923862366cbe509962f5a363cf87217e0e9c85b46c5a232449c23e91108d5738ac1668d3c8d53108c960469d819211c232fc681226d16a639085932aae57fa256c683054505163be8144891f0d9c1dc429986ce0ed214bc0cf093d099610d812d065a0c2a0e9d51b0de106b6062865082ff4e3c29740f781ee0c541908aec81ef2cec1898d9881e732f41258bf481b306f4390964881ab118c29940a7863e44bcac840758b2653b2003c075037a45a4003407fad06296a003c0070d5603dc03a958929fa06f430692f703ee17f450581c9014e01fc06a8eb901b20b246908d1d1222302c6928d2908520dbc265808d0d020ffc4038805104e1ddca2a84ad01e205f4226957f1e0608c4079948b11222b7469395750a16348a079c67723860cea06cc60b0c1a0e2c0de85fd01b22ffca4588912b8659641a1808d02fe06b46948d6715f2372c0798db0835b06b46908d2315ba0dbc03c8fd4835b55846af8af104c606bcaeb417f9ac6349457a8dbd1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec3208539288e0ecc76380a908f214d429b8e8b12da06d430f84190bba19ec322928b1aa63414a328e47079a05e42a78e8f0c1a3f348e096a91d45153e29c843114f5106629b85391d1604bc76380a9083e190c239867b251615e42a78e8f08321b84b43461f825e1b54917866b143e14fc28f83cd286a05e40b88d630e5917760548539083e15e42a78e8f0c463d3220cc5391b2234146a9827504c63c4430f8f128767107c20c8193034217741d9918f0a6e2a0c74b88112802387a408c68b24e10ece2ee8419034211e40548537083e1a6c4088d0b1c3e0df41d98ca724e1342e2ee8d0b1023501c20c45dd8832064c20f918f0832069c29a80a91d4a3f3420f840f0c5a10541b488110bba5212408c4191d4a103c78f841f0c5a10541e68693015220441d9c57907651eae3d586a69e3f3a9420f8419081e18b4a354c879bfa291c2188e248c5b1c6425a8c86881f069c0d08535083e1cb478f83670712103c1be80a9083e3aa42bc84170c5a3b946fe4f1f898a13b420a4ea5883206843908413098537069d48f3e9a9b14d49d48ea50e5a13a479f47f78af219ca30ac6150712106a22ec5370a723cb479b8ecb017a11743fb83c4883302a420c87211a9a3626321921e9a9b1c84aaa80a90afa3af220cc419083e106c1be8537083e46646e044359f9a190c6a64419886a107c20d837d0bba107c20d838923060f341b480a90a6a20442b784191a9b18fc0d184c0902706f49f3481186d2510a2eec0a9083e15e43168f4d1e763d1c1d1861f2936389221ac4670152107c21a86430e42555475e44678afa02a220bc4171e9910d6390946b0982103475d44199d521cb48c1868f28f102a6a2380a8882f0f7c79641958ace0e24a4240a9902210d47a98539083e204c0ca8d4d1e8e11a46c4837d0152460c20b8e910cb2341220bc37d08d2106430685cb0a723a3c63f824917ad02a629c8195102636241be837f082e0dac6a6847901523d4c29a81a70826119c92786471a0a196c8ff8e9288cf107c05488111026065420b836b08ce35347a980ad0bb9105e7a988111a9a11a40ca841f082e107c7a988111a9a11a40ca8813015214e41b3837d06fe3aa464391830c1a3ace9df8e8e9a9b06544098811015214e420f8d4d1b120d9c1be838106fe39e4754849b093e321c27d851b0a3a034c7498b311d660f3c9c84eb38a72060498591831b221c8475e95452705362620f83b510253536409841f076a0dac0ca8813102202a429c841f06fa0e041bf8e7908c63af42b783cd2306064c0d080951ed5119e29c8a7b06fa119ca4244b78266008a0cac53b102620440548f53083e0ef41da858f1a9a39840ca84699e76121c23e8f3f09c63cda0cac53b1ea602a44088813083e0ef41da858f1a9a39847ab84690a7602a44088813083e0ef41da858f0a7239a44ab8d8908ce15bc25a84b70a6a38dc089819526a511a629d8813083e0ed41de858f015214e473488111b1211a47a98d4d1d66004c78f8e75143e03ba9a9ca65111210c47384f1f8a763c7c7304f579cea3c7e32d8cf29d6714e429d8e691022362423489571026107c1da8385004600b44bc8e369b1314ec7a980a91022204c20f83bd076a163c29c8e691a9a39844ab8ea909f20664260868b1d65353629d89571d5214e473481811a2e117c24d849f1e3e353427d851b01a62c8c73a8f57261636249c1826319e53d5e29d851b1cea255c75485391cd23c7c59180d309f6345c6a6845f030246042758f5707b215ac9a9801519e609dc186961d1b114d4e29d89570a7239a48bc84c10d1633cc32b8e729eaf14ec4ab85391cd20f4c75bc6af0add3ace739865919e50e6e1cd8397074a3aca1cdcf5707363ada409c53b10264d4c7034813902202a429a841f279a0dac40984671d7a521425a83891d5215bc1e69183034e1cb2a42cebd082a106c1e681a122e215ba979d2f31e754f369e688129d7706640d08ebb09f14f36408841f28d65214390871b081a4f3426054858202107ca35838906ce204405484c10e321a3c643918328f30f342b74c878336103c27c48118a7614dc29c841f190e511c7458e6b28d620446ab546b897e12f40d087210835515629b85391d161c8490f532da65a0d42a23c41f293533366668350990f107ca4d8c86a82f2be43964dc1a82e37047105417a82e2a142168a54a82f10bc2198e4ea80f107c0c9918e9b8337ec2188a449aaf501c70f4c878a6e321c70f8d0b8a6e501a643c5370a7639ac29c8e8b06d602a420f88111e924e946ab8c871a1639f4aa0841b034202648b88a8303ea39342188e950c5a17245ed81d11de5342e29b841f1ea639346858e9508622a0a685c53b0a6e39ac29c8e8b0c1a370474b86591a15501e5419401885e393220bc415082e1c6c9edc19b09f14efe53d84311c8d4cae20a84170e364caa9b2c4f109e61c6c9b2530b82724c2a9b3c5172cae29fa9b0d52308293aa636c86dd0add386653d84311d1d204e29c8e471c3210bc53d480f8e42103426245ad8be23d3221bc58d0d1e15ba21acf53086a14e479d8f3707461a7c23e8ea9099d10d67a98f4d0c3e3cec1d1853b0b5a10d44098831086d16b67a6861f1e760e8c4078f530d3e15d405483e907da3cb479f8ecb281e15ac9df883110b616b40fb9323805e0732979c4871e7d) (ReplayFast.packedGroup 6 0xde43f387730eb2003c06e80730095116605c802b006e129c22c8f2b10393cc61b28037094e003c40e84589e571dcc3ac80dd00f2012a792c64309c611d278fc1a1032603b40894dc98d1a3722617c681099630ba78dc2e506ad3c5e19186570de93c4e091831b02953c4628394d89e1318aca0b45358abe14d2783d60724593b8677089c504ae2e8277ed1450c42451a770c25304aa28ea76fc3e322312b86909867495932b24577906515c13b2618d8caa9d8f08d4a514ec58eb61e4c75dc2351ec13ace37e8f849d5b15ac23a4eab8ace15842e94ea584c64152751c541268d3a8619a835a9d2f048c17a4e7389463d7c24f4e718c7202e4a044e4189760e4a70cc70f05f1381e19a83569b8315742b3867a8c5b0c643164d918136428ca6d47278e361c9c7a091d89ac71a3435f4d5789ca11ba3dac7b51ffd2d965b28b6e9aa7354c7f243eb9c8242aca9343e987d60fa47f14d53a24e0fb48844d4d8b6e170c2b74d0ba2020fb47ee4c098aca157c2e745698ad2158c2e74867a33a45ca3b8cf491422286a3b2c34b0c1e1cb21e4c68d057909ee93a862e83ab3bc41a38349069609ec77e8d0b07923b240ea8f090eca3ab40fd822f1e360bc46048b41053e084478b476587920754784827b1a163d2c1a3872906920d2c7a2862f0c4230b460c826318050f26778876504f63bf47a58d0b1ec21e543cf878d0f321d5c0388ef128f63c941e48f2b0ee20fb479884011d5a512401a80a3009a09741ca91a28ee309ec77e8f4b1a163d843cc8763285a01c4756944923490f2613d8efd1e96342c7b087990ec601c4756944928d109ee1158ec9079209ea3b2c1fb1d590f260518eac84f70d2c1a3942b1e563d2c1158ec907ce17641148f1b04f63c24a2483c900fa3d443b28867240509ee1a3834904f6507ca278f351ea21dc477043c986960d1ca158f2b1e9608ac76483e7285a0d8c77881c11d5a512401a807d0eb61f7439d83c9017a02dc26b8f3522b63b82685cef1046a3bf2643d11915cf405423f91109507181ca8f48938386015c39d40dfa8e2037a3c3c1c10f0d20960518adc88b702e4242863908b520462218fef0889203ea5582168c5b0b2413186cb0cae18b4ad24713866605ca386c1bd022518b63db87c12ad5185613191cf01b6153e44987c4895f04bc0dc851902e5119e27f888e883714042eb92f5111d103634584bc87371c2c384844f095e137c0cec8371049060633786670add04de1a586170e5902a62c7838a814b107ca4d80a5015214ec29c8e6908ce1034591839b08360e141c1854f026e04040c084c10c7e1a2c9fe41818a7214ec0528e690152119c206841b07360e0c2a78b23070a04dc32193fd0a76029420d854f0b8a39c453284311c6d04de29d85371cd6255c75485391cd21c4c0c0870d08be255c3298101243e1a2c739813709ea13ec24c851b0226045c73a81bb058606746e14137826e4e4490c454f8836107c1de44b7826e12da20dc0a50a763b9c703439b8a76029420d839b1c0d106e20f83b4881b10342b3841a881b103429d80a508ce255c29c8e69015215bc321863f243d1036052853b0a6e39ac206851f0a3a119c05485358ad619ea20dc53b014a02a429b8e6b081a147c233851d0cf5105e03383d88823040494f440f825e06d40b8440d8a7602946e08e3687674d8c37741a79dca321a0cec321032b1bbc97c960c814b02a420f944707660294321863f032a067475d84c0833b02a4321853528aa10d20cac0a9014a190c1d98535083e10d4206946a814b0ecca2380a9083e06542bc8411014a105c9a58dfc814b107c05481950af2497420880a5033a0ecca2384e328d60df46434195883e0ecc05281a70a6a06520d3c36b06d20d9c9b041959d7a0654a428ea90ade0f348c181a70c5a1cb2052c19d0766511c05280a90a6e107c73e8493081e51aa208c4110151067629b9447033a3704726440f86fa355a0cec3b3288e0294054841f033a4d94995864308be12d41be8e0f0836103c8c1441b815218444c984118af24dca0cec3b3288e02940ce819b0822103c38c84f508be153a0cec3cd0766511c054841f0c2a067438c871b0c82106c1be8369015215bc2bc8d4d10210676a2380a5033a153e6e08e3e833b0ecca2380a90a6a107c22f84f5033206744078fcd08360df42a785791b8220469b98dfc8a9f0ecc20f8615079a0da42b743b3a88e14e4759841f2331029620f949b0149061e166958c814b061c052869b08f219dc05441878766061c29c84171c8d061e29c83b3083e02a472381870af2497470c41878a6e14e41d98e8b0152029434d8479030e153c275851f16621b549cd83091b22341418b8f1c8a9f14dc29c8e8b08331b5438241878a7202a437e8dc11c8d02961d984790152194c38985370a6a061c0c0870d0a72511c745896d1d8e10645988d0501b60294187951d1d261b5491786650cd61bf440894fb286a0f34750854e90231b5491786650cd61bf48c894fb033a0f342a7c1790e590296a238539076610645988d0501b63b1c23c80a90a9e3b7c408928b0186452c53d8eab014a3b12408c5370a723a2c6a9916f1e0e098c6c8861f82721b8418445dd85d20d5a2a7c323063a3a4c6ec86650cd62b9c1ab441988f20ecca2385390a6a02a429b8e8b12da3b1c0da861f0bba)) (q (ReplayFast.packedGroup 6 0x1b48c091d51ebe0fdc26b906f094e0dd43f187470ee60fb483680731eee41c41d8906907ce41ac1f790730212179c0368f5f20de003c7fd92b720f1003e23f800e8213042481f47738c7211f422a410980e60fb483683b120d23ddc01b8027072a028c0258073072a0fb48368f77076241a401b877320421644051805703860d84013874503aa3c341f7907307ce41ac3a787530f261cec3af81091ec248c4058807b04660bbc09e81f1007e00ec0d584eb02751dce0518027100d1d16039839507da41b41f7907307ce41ac48783b11eee41a401380a3006e27f43b9903f0e8a4084403c1fb100e3aea3a2c90f13fa1d14009927e8e8b243c4fe928107ce41ac1f7907307da41b4039890f1eee028c4fe8773207e015c0e183b120d20d8401b80270a8a0e547fd804b0e9e1d4c3c9873b0ebe3d840588ac500f608cc27188251ebe04f4921852f0a5615ac7a487448ee70ec483490711eee06442f3806d23021dcc7af843b20de12fc2538a7d137617c412981fb04062a04518902120ae0d4c2c891d90e0127f603983ed20da243c1d890691eee00dc051802720e20e541f7907307ce41ac0fb804d0e9e1e4c39e820d06ef408475d837700da40fa487c3ed20da064c03983e720d641d41bc9021121e10ec8c092bf14da0ee4947941513fa469a536ca11077127f695f82df2829243e1f7907307da41b42a2807307ce41ac1dc8401088d0dde8dd8377094e0fdc487906e904b124c79247e588023c023d6c7950f3e097215bc1ff20d101ce15b902100e60de61f6906d07ce41ac7bb803503fe0de48349411207d0de60fe8ebb046a1e543c68ed2856f01cc1f3906b07da41b41e490691eee07fe013882482130f9c835801900da07c481f82331ec101ce1f3906b07da41b4084902107de41cc83a807303fe164410682b7003201b40f882410c56162a15bc379056d1dce2f184e907b50ade83a810920420f9c835820d0b2207c415b8440879310048d443798212408483a820d07920424810804320d20f9c83583ef20e641d403985911ff607bc22084e306f241ba22cc5bb1ec511068ea89f907ad0f260849021008600fc1f3906b07de41cc1f6906d20ea01cc0ff859106d2075408182b707ae0f6c2af85e322d227f41e442b787ce41ac1f7907307da41b483a8073021240840ff8ffb03aa3c34271906f056e10048348379a0e211fc0078f76856f13ac27485912302576422182410a8a455439682b7035507fe7fd81a1007610140ec947309c641a483784430a2a146483884bf094e11fc594807914d904260398ffb00560fb483683ef20e60f9c83581c103fe019c20281d907b246042718565207e2b1483794f300ae0d948348039021107fe0e7837903fe40fc1f3906b07de41cc2f391d509d23a9c8c4942b04520c220ffc05707da41b41f3906b06f2100c1fb81ff20d200e42c48361038201cc7fd802b03aa3c341f790731d761e643f2874906f602c456284a509c6428c23b437987da41b40ff9069088a0f9c8359181207e015c01c8361038201cc7fd802b20ea0fb483681d51e1a0fbc839862b1d7608d43cc87950e921e34562947b09c607dc0fc83d51836415c8fd916883ff07040398ffb005641d41f6906d07de41cc1f3906b28221004a39903f0066006402b83d709c62b14837836502131d243cc8eba80e741d41f6906d07ce41ac22c9021088204240399069080251cc00c83d683b3019c20283d680e7110481083ef20e60fb483681d51e1a41c41f3906b00e6042459c8f3520de129c8ea903f1eee0e7c8dd83790fcd04261f6906d07de41cc838854503aa3c341f3906b09c613a4275851920de0424200840503b1042678681d520de41c408490690072129c0ff81a1097e3ddc013839f23762c243f380790f5907fe838906f1e1a075408481d9a0d2129c0d5810d1eee415c013839f03fe46ec0ec943282133d04695947329e604240d54441a0420fb483681d51e1a0fbc83983e720d6329c26b84e309d241bc2208773233641e431c907108fa110c1fb840120d2162401c84a7283a0dea3b9c3ef20e60f9c8359021194e138c83784e900e61dcc1f6906d03aa3c347a283f708021014834858900723cac1bd87e70f363d2c2bd8d1c9e9740841f7907307ce41ac8cb8ebb207e50ac184832d065e14ca7a2c3ed088641b2220c62b08061102784c5670ac21732653cf0907ce41ac8ea903f0bb60fbc83980730a5605ac29483ed20da2ce40e081d51e1a3cd48378365194e1cb437b8c1b20f20fdc20085770c7241a42c4803920e2213c25387df06f5329e03987190e0215e46534f0987de41cc039852b02d614a478487190d621c02784c3e720d60fbc8398f0d03aa01cc1f6906d0a520da4784844a9e6b428ca184459a0ea01cc22c4f2b894e41c23edc4e918351dce27581550a551166106859107da41b40ea8f0d07de41cc1f3906b0af649dc2e8862b08b2178c2f3920b0ab307cc921803b04811166315859106d23d8c2b78f090e5a1b643ed843d0a5101ce7bb83ef20e61254837849920f218e423c83ed20da0f9c835807320d25044200858f207e51cc8d4838b0032408425283d709ae115440e83798f363aea039c3ef20e612542bd906f20e2129c01b839f23e607dc1069021014657b48dd400f81720d940158037073e129c22c85590aa6) (q (ReplayFast.packedGroup 6 0x127a3bdc77b125912a625484de8ef71dec463936f124e06e448f88b1082a24841e0854d0f0922c63bd88c71162148c48f892f0be2248c372856d0ac60dac33d86c491631dec96188c68ef724b448f813d003e005c1b49161125e4bc41fd88e7082a2484048891f0a1e04f400f801706ce0da41b5841f087e22c4044891d035e01e448883c1124e4c2c48b8f130ef63f547ee876b073e02ba20ac36706d2183421e8414a2c30fec8b04987930e26123c2c92106ce0da41b58785123950d60fb8fe8a8670acc0f9542d866a4822992c9830e6a260219bc1b7066e0d521fdd32507f5507e1b4836b28d94c9697b8fe98ac63f5e00b81cc96db0cacabc924c930f23542838976924b2354286896287f70fec3078fe891bf4b7c5b6883c87f7237449088b10ada00842b1801706d20dac7f4891f125a0fec48b930b124e0f0446f891100f2231c0dc8265065a04b410d929d0e320c1411f9423039a4c9413b48df91ba248449683fb122e237c48f836b06d24c2c49383c1003e005c1b3808925fe148c13281a112461c642628925089e43ca488c3691fad237e48f942d003e005c961808887f724b492f892d11622374490891f1fd20d9c1b4836b0a4a24c41fd81af118e4dbca9f8927123a0f043c2d0e306de517449245259162247c00f801706d2149428b88c70112507c49343fb89f60cfc46e8921084a023c29d836706d20dac36583fb118e01e4091831b19723c4c10a87750ef61f0441a874d0ed6495c07880af124e261c11f84f90e32131449280f91222077ca9f88df008e24721fdc4fb067e23744908425011e14ec1b3836b26de249c1e09257024e20ec41f8785101203c41fd91b9087e247425f836f12493c4e03c8f12a85b0da4445541981b6196ca8e4fe991ba3fa449652f1811225e27f4c91f11622484497836906d65284a198fe9285a249c36a851709e13fa648f8921125e0da449887310be23fa49b78927078243ea7f4c91f1162007c00b836906d6231c044850f00f24bc47f4891707825062a19c367035e231c1dc92cf0b3e24c4433892726df14649b754318b96123aa16c8b1003e005c1b4925f0a4a247c04488c7283f0f0403c8fd6a83b19b4ad648dd8c322372a0cd30b124d23761b3836901361072455c8dd04a2091445548dd9152092c46e541786ce0daca2e540986d613342638983257a25b29b7c12f26dd43a688e8f97074243a2478c8f1049e2592a03c25712c9461e04d9186a80306d42a48962a79b525c90d80cb23210d7616e868d057a06441ae53bf8aba159c2d7827aa773192c23753ab85c64b229d4d17327190446080811099770c845644aef95922bbc65d538394ae09446da53738a1a2c5a17bc6cb05ed48c69188bbe8fdb1cb4276936082ff05fc29943ad8fda0eb29b2c249139d4d8e904844a9db33b6461a824714554d868518474a6a72e441258b44a5134a244da534b96a2092c5cd529d865a4a7297ad2f517c54d1e09a961495372a74557862d15354cae5c0862d1765128627684a0a5eb26fc1278b5090e70d9c1c1944310e54a265c9824b168d49c6ae69536a4bb2d744d5824b1679329e653835aa46318747868257136941ae9188ccb20d627da918d2312473279c12a8b5ca463094c12b89aaa4272a4c1288df0945f094c5174de984a237a28d1c4e307b943769c695d921b94626129825114b13c365158f0d172546162af9436a28b268c1258ac2a1bb460411f50738c8611d24fec09513f941be332866b0add406e19992388c47188c313901a8c4744143119122a0d709445b54c6d98da41ac12a8253147141ae54882511bdd40fe539903f17a1415e85d90030916430a81fc2511ba1408612a825717293ffe1a5809300d606aa6b8c3231ae13dae86e96029ebf2d5412789c29eaf0cec1184f518e3608fa7a5d017090e40427a2d64d14b13cd62cb868b07253b4e11a85db1da6002410b4f2b8bf2411a792cf25048e09145174f25987209444ea4c1b8a6614bc271849e96134eac29941098ad6042243cc87918362c2275bc36707063ada786c2551b6d3b66128824513a1329e0c982429837091c1228a36961327741288c4088d7409411a9040820b0d9c1c18105098211ac2b74ac58c1e001a536c2f11db208624fec3d12305243e508917313f2469c94748f78c1a5812439c68b0981219e2118872900f0b3c64d47738be232fa3a2c0ff0bed0de634b950486ef06ec9644109843e46c2039c31904c64df49dc936a801f0de4838800f00e6415c108820b021241d2039c073072a003c7bb87450e9e1e4c42f87e703ee0ddc83a85730c424a221bbc00f00e60e541f6906d07de41cc1f3906b076208341bb90688e8b07dc0d44379801e07dc3ac8f7700e60ade1ca81a981460002007c00f1eed04261bc9020801f003c3a2807307da41b40ea8f0d07de41cc1f3906b021241bc27181d901920ee420083d707aa01ac2b588f7035504260079075056e042483c8365089a009c007907500e60e541f6906d07ce41aca088401207e179c0e180572042080401a94190e762b1495b8ffa82130d94226800f20ea15cc039839507da41b41f3906b0c7204248349411080241c481f869f0bce40842c18201035246122f3c867251d042600781ff20e9003e039839507da41b41f7907307ce41ac1d88f7720e241a401b81090bce) (ReplayFast.packedGroup 6 0x23c64708941099224da470c4cb18512326078801f002e232446dc52301112326078801f002e0224a0b856911b6235c09e936f11a6238426388d91191238634d896511fa22da46dc8d7282e15a4078801f002e02240b6816926de4b3c971843911b625942ee94310a4a094c47048db86d6321c47a88d912fe17c44bd48d9878223ca46bc0f10ada158c1b585ef02d2148c96788f1128917be2f780f08ad315a44b648d18ada158c0b48527125918f60b48163275515a6078836b0c7a17bc0b485230ad240cc4ae463d81e2007c00b92cf011102f631e80bc919706d4930816e918b158c00b81cd05d64202460c95d281224e245cc563002e0f86a1881cc81e3231448e85230a420f84078941711b223444b989470a4a0c8449388b881e30f842908563002e505c46081cd12e2235ca4d82eb1246045c22280f10b8e1b021f0c5150a42148c27d8563002e0f8418781cd04524bdc46d852512a2252446588ff03621b24490811701a603c4ab6894f0d821af42e3820d0e4208fc4a643e18a420f8447d49218e660b0c175894f0cae065246cc1bd0ac6005c1aa82e503990f8625283e111b6254419188fe918b247446c88c511b6251246cc8c5094a23641f088c50992248446d894e924304f40108563002e0734077891a91b315b4010836b1eba3acc81948c5a82e25744908939099a25c446c88c511a1236649c836706d24dbc46c896b128e10544aa83c121c60e7c7c74921a82e235a48ec91d282e25b248fc2530a49247646d894a92370bac08b4911867a0d0c1fd88f892030dbc53448dd8bfe18044ab88dd11f123f612b824f07f61494a3f88fc91b70d9c1b588db11e60f9c4808fda9207131c4a24901894e3f5247ac95b0be22562479c36706d20dac48848db86ce0dac88884a721d923364a985231199232646d88c9126a4b3c20a893f128523c633d903291a7234c291893a91b724dc29188c891b34b3c4b9894706d624c44b748c5918a22e44a3807906d6246c7e78fdb01e211fc7da48d7aa7e25bc47988b8919f0f0496f48c5861e2482460c9730e5e0c3c27d85230a2a23444a3896b0d92049445c81af00f20ecc32b8902916b4c2c29748a793062614482831f116917ae2e283b887c30f842f592cf119e131c26481bd119223642a685dd114e230446b45eb87c20da41b585eb11b625a49b784c712fe25444a1844f2c52256c1e090f28bd70f841b485eb0992132c467893726de06e42a6895f128a25e447a8439125d17ae1f085eb129e232c2ee8525128a23142b488ff063e430a462c65b11fd17ae1f0856d0ac617ac4b38673123a42ac48f45eb91f60f841b4836b0bd614c42ee930b0a4a0c5446245eb91f60da41b5936f25c6262449d88f1082a2404263844f0bd643ca480c5dd0a4a0c7c48048f1a6de262449d88f5125e237449f88f1116d24fe1b584c7126224fa49dc95f098e24ea4c4d2e303724dbc1b5854d087223d4497895f12f624c62f885690d8924be1b583c112a6256422785f1222123d61b4836b118617c447a90f291870d9c1b4836b11850f8629185210a2a0f8446948c3a26a129c89443e191b61b2446588fb0a720da446188d909961a0439788c92a7e235c2f8897907c210e445388cd011e17fc1e092df1eb62152461c5dd0a4a0c7c461492d8cea49ba479c24f04ae0fec479492780f23f3a491c8dd082a23cc45c824f12dd248645a831d1205247e1b59112923b0d9c23e84a721dd246e1b589179fb611f47f2491588fe42e2488d0f3094e438a47dc36706d623b685c84a721650fe625383f889570f041a192c10c0e02444028a05106e12ac26e48eb8782499a473c1b1024a0522472c6c90e661bba078c49901e11e9e34682ba817b02f4134c2f104d21e9c90a48c7825a0c12460c2570a4922fe075849c916b177429248b399762bba427d11921ea0f9c7ee474da8fe14922b4c56d0ac6470c33d40f18042005c7ac40ad815a03c41b38569245a24ca2f7c01f002e02222b4cfe91f2a0da487a8211041a425481a8569217608bc1148fdd2232412401380a31d8a01f2056c5631fae0da487a8367015a3eac1f38fdd003e005c3a685ef267a02223a6c36921ea0d9c0568fab07ce08bc7ee45ef8a4a0d9c056922d06d243d47d583e71fba3b7c88a801f002e02240b690bb069e4e72056c0f111663e541b490f501e2007c00b80ad014644047ee80890bd6237479e88ea8bd724d422183c126de24ea2b4c30f069e0d5c292435f841a07ca14cc49f0dfa1272078d4350ad203c497b852481e303c414c825706be44642f888c086bf03c41b383b90ad20a64126835f06d20dac88c85eb0bde439c87a910b07c644541068211206a42540e0858928f60d3c3c690bb109e1bf431c911a853322d412b83fb049e23b208ed01b011103c61b383b90ad217242e5859f053222fc4c0843912b2023c4c488c711f60fec0d980f1059a48a448a40f187f61cdc19e843912b214ec47286ad226e21ec18787b701e225bc914891501f24dac3a6826105e6047444d891a81e30d9c1b593b12aaa12fc48a80f1034247e2472c67f0d02568a463c23325ee455a454c7190d7915a614c8367077215a421f88e28ad315a4472947f0a4a095c45448b181fe0b8c949477b8e321c02292c3fb22ae24b4458877b1262105429289209163497c496478582d6)))) (q (q (ReplayFast.packedGroup 6 0x25c609292b329ba537a4b7c21123e525b62bc84970c861adc33c47ad8f5a3d82022c5910b1e0114011496b8e6217c49c249698e421aea4b3c5150a9206449c74965867205da4b1c5910af2466c7e6895f8bca15ba4aec6450afa525c13a801503be07324adc029009d164e2c98d24833b06740a4495985a643249f24017802e41ba4abc017277d255600b937088b3005c22c4109802e04224a9c0171a99060600b818092a3005c7544437802e10da13dc01704f512de00b84b6929f005c59d494d802e34024a5c01715d9252600b8af8928f005c7b14945802e4c3a4a1c017245d250600b8b14927f005c8e9493d802e4d3a49dc017211109ae00b826a8207005c0814939802e3af249bc0171e0524d600b93d09267005c9af4931802e4d42497c017265124b600b9390924f005c9194925802e346a491c01726d1248600b9296923f005c93a491d802e46c248cc01722a5244e00b91fe82f3005c0bc4911802e4782482c01722ed240e00b91788047005c011456f802e15ba3c3c7d30f9e1eec3e087868883460422088e9211d23fe32584e508ed23f600b919b0bca060247dc3e7205d1eae19087aa8957121c25548eb8a0623aa459c34d116523e619793348e4f1ca439345418e6a30ba21ac541086923d636a954691e73b9c92848f1812e557246dc1bd11b5238e2cb8e408ecb192c6ab437785b60dda29ec53d0ec90146099805091c31a1c69948df8c2227f2052c0a51e65237600b928c814f1ccc05344b1899612c246dc0d91dd92366169962e84df1a4413748d78e6e553246ac53926e9234e39794e491a30d049a248af8a1622ba466c31120c9232604c9624918b171ca0148c393f242c2460d077001e3f0a45fc51724bd22f618882c51d491e9e17087a6917304bc28e92d6916f04bc0da938891570b9c1ab48a78246506244cc10100a521e6365850307824ba20cec19d111d0cae342832a8f8b0f0446f47ab8a0e23923c3ce1905491d36abc83048deb0ba433b46f38dea1c2437947438c325762381c063236d19be93c8bce8ccf38346ba8e151c1601cc69b45ef997a36846908da31b5601cc6af456d872e3bea2b4d1b72551158e18f8b1a8a4b005c36d86df23a513ce2c48786872f13cc7c683971f2113ce1cf83a521c913c60d08193288112ae23e910c8953121c23d9112891f0c6c667446790f22d4a20ac4f909e61b5429943fba07e408451789b887c33c348c4923086d7005c333866f26a10526342814886d31c6c38143678dae0cbc3804355a24e43f41f38fe4865705240ce8466834b3b348604149889e540a078c60d0c5d02b6562862e8043205443a8742803f0c6c9424017815a505c00f836b034a0cac92f88d5002e126c24e85ef0ca6034c4828985064600844c3897701e21df444a88e50e9903c60928149035e22f2010c01f0656497c0788981002e17bc4c281a511aa2414191836b093a034c24d86530ada00841b4930b09e2246413c928b1226098c8e787c50f623b0416182c72446171c47140f1803e0cac92f80170bde26144828911034a235407885390ada00841b4836b11ba1cc41aa930b09e2246413c86c32516244c342889886ab007c195925f002e17bc4c2873111ba069446a890506460dac24d8653122203c429c898712ee04943649221112a22343e684a910a1005e00b81a50042007c92f896306ce0d544c24367803e497c4b181a511aa008400b941f12ee14041f04355924a0f82195c32b082a2412195c0f1114e132400f856906ce03c445386810a72069400f856d0ac60dac24d84150ca619d446a95f3283e25dc247859f0b92260499288dd065614940d8831d05a61eacb06432b83760b948e5835512260c3c19593b512310d9e45381a5003e15b42b1836b1156126c24e84150cea034c46a88e3283e22dc1fd88f906ce09244c043678ada158c33a801f283e25dcaf98367076a069446a88bd035e0494078841f0876252c4ab8505095522de4bb82d503620c74b0687d70efa239c282894a915703c4264801f0ad315a447848a7882a260a31ec2c72b3517be00f941c882b007c92f43e181de007c1b5901108fe44320d2c415034a007c96183e1117223022f5c2e322d50f8600f92c30bd6158c00b84c707c224f22f5c1a5003e500220ac1a5003e03c447884150ad3258c45b8eb12a7e501c2924415803e132492f8982834b007c1b588be81e3007c92f896c803f505c20a801f245657cc078893d2812258c482947f0a4a17bc0b6863d0a4e244c45382c51189007e20a80f1034a505c2b489810bd6260c2648963003e005c46880888bd750c4471947f123d0696078801f002e02242f5816d02d205640b1835b0a4a3c1424793ed022e06940d085c921ee22aa2f5c41512c61054a0b856906ce13242f58982882b230ca9f80f111861054a0b8569003e005c044813d26de234c464893311b224d2464c0f111ae232446648d7803e005c46d48cda82e240c2b448c9a82e15a426388c3082a03c400f8017011204f49b788d311b22332461c01f01e2005c04488c31192505c2b480f10ada158c1b581690a464b3c33988e1206624da461c8f31192235ca0b856901e215b42b1801f002e0dac044813d02d2148c9678673206625944b485f111860f04b1488cc91e72324a0b856901e2007c00b80890a464dbc4be84c912bd) (q (ReplayFast.packedGroup 6 0x46c610091b08ce715742b38672a82f0f644bc4f3188fa3cc2279c36109e5201e7e783e721691bb637682a105ae201a47fc8ff093d50262c68698a80f005ca0d54038d220af28edc1bb23b550063489302a403164490053db834217ec12153d1a716465a9dfc09312454ed634882c09eab12d43964a098bd215ba082cf55020a282206ac0d50a5d4e7636f86db12fd4e4677391d89fe707ec7f9538f97121b2c5f353898e6a1ab268ec5790df234729c2c30d0db649c29bac5791e0619d29b8cf031e1a127a864d0c90e594dbe39086bca6d31b6c36f89529d67163c8b84a75868e1cb47598a74a6c317a421b535f8db60c32350d0910d4244229aac9470d714d46063910ca69f1b84a624c2798f6309c63e862d18254d1630481812b2d4d064c083929a773c349254cd79b5632f432b8da8943b35e469d8a1d19ad4cfe563928ea66b3c0c9074f7393020e420fcc20303f23dca994c01d01394c9e78186790aba1a62337c66f17c94c960028efaa63b46f488844f589ea222a0c3c683030d4c3e37d872ca61b1a4439652f1869608fc120803b250d4ba601d81f2a5bf24b408952d7a386111a95ac15b11154ace1de8390a52f21a4379528d8c1e0d2c4a3872ca50f00140f95285835e26fa751cfd51fc20e847b243f38a0a0fca53ac6db0add1a4e75186930add1976a858dea89ff13fc6f0404f8cba013a50ec62d1c4d281e53b89ef14ea281c3168a1ca4f30ee41de843b251d18ce21f8632a4eb06840c9811892d3005c4b452718dbe15ba937c34b0b2647aa933c0c9249549862458489224149562c9838e8d2b404c7b683a1200d1a4634a86910add494630b86130302506a919c5e30e5948c6359872ca1ab46f4a2e40d181a22372869cd21059236a225dc0410975421e84390d521be1a8c86950d58d421a9486a4fa38e5218ba0bdc17b245a3ebc1ce8fa2a45f52e49eb5087a116421c34f9084a45708441de5225a30225e2910c9410e01482e2cc9432a3ff4a3c1dc51fb882a14aa8fcc19b032605ca8fac16302b206aa8f0c20f24e5474e0da881aa39f251c48951c79e0615ba8ddc015221946c601a85832895466e00281f4929b25340d551958186008a1d9c1250d920eca8c6d225285d462e48291aaa3130b34150517b80de008a8bcc2230bd145de3908630a2c304ec0d5515fa2a259042658c84a2af091c1288bf2a2ab276c1228a34a2a7290c1258da0a26f240c25f44cfa61a133a682cd05054135360c08d4c85e71a0c1795135a8fe119a894c9cf145209144d9510d9dbe09da87ec5e307b943de1818230a1eb091c1288c3aa19325446ab4525868e149439640dfa4364b548f7407d8056037c03e4d0599ae132c6824789868a3b9a301c1350262008a2d0c6bd0d0e09da25dc4bb26a90bce0e882cf232902ee3408737263e41bc98282cd01f21814301882b10461efc3ec887b054a58349d786ad0c7602ec17985a10f1142c61a480ff0355428e17092ba82430b8c34681210d7e1af42da85c10b96005c489861309c1424e1e686dd27b61072112c225026a4c72847c92f0111422625a84e509ce1cb44c0899ca0df14ec1a084cb01f2527c98250658a1a3902824c101022940fe200928ea06b00fc01d81aa8c9f033c327945ea05f1254a4150218aea45ea133c28704cd4036774815103553ffe24c93fa9fd340448068481202d3f6e2e594729faf01a40d544f587b20f5c2f184f49f9b08e4b004fc382720c2c18491812aa64c2a4afc34506ba3bb476f895e986319cc618863f0c823eae315872c986330c433946ed96fa2d6415082cd16b908de376823693031bb44c049638dda258a2c9c6ed0b2523f637688fc9ec71bb48af4f5b8dda3ffa7acc6ed24e11fb637687ec9e9f1bb49b041378dda04da34ec6ed0d393d0637690929d9f1bb47674d1d8dda3472799c6ed21ed3c4e37695cc9e1b1bb48514f038dda3f32695c6ed1a553bee37691549ddb1bb49054ee98dda3d3a773c6ed1e813b7e376933e81931bb40644ecd8dda4d02762c6ed23e908ee376823a91131bb444449198dda2462760c6ed23f5244e37689129d7b1bb48cd4eb38dda471a754c6ed23193a96376918a817f1bb405f472d8dda1cb20d5c6ed0355390639795389c33048c36583b2999b06c41898ccd250d37260da93269b2309141238a309aaf1bb485194269a9b251c35e4d338dda26041c74d258ace15842e84d1b89923412680c3b50b1e173a65dc5610b9d321e2b38678985f083ca3b46eda9221bb4a474c298af608348f9435f8b220d7a5a9c58f07252cee174833a963716442e846ed92de1bb2253c4a723752c562658e7895f306cc52b463d8c7a29a4577c80b0f791fee39093d689c30b8c3468dc90d7e16440f8811722d648121f9c12507820fcc3fd8803106a0ff438884e08a8718642a1834b1b21128627484a095db247c31840a785a6195c2f880a694db092c1288b50945f28447a4496f8af625ba331c63b0aee1ba42ed866310ea1e4c3d28a6c940b025404c892c90af15e435b885693fb46f498549898d161af24b8c50712e1261e0d7850f1e2526164828112930715e433d498180823ba24bfc5c10b6a15ba4bec3db0bc61c124bdc24b1699001692a85910009153e2a7937c92ef02640114973859a583211bc30d035608dc95a48a78d96229a45bc51d116d) (ReplayFast.packedGroup 6 0x4d3c297499f8c1e255216bc2d717222d7c1698bb08ee31bb43b88d05133e0b541688dea9bcb2f945cd82d316d1346e1508d1b19f924a684d892921210c1e1a38a750e32501c76f830681ef03dc6f2554588be12d4a8f441b835e106aa2ac9b31722095c5d74f418bca1b8a6c4c00528a9286e8d48a1a932704043498f410e4236244c94f8d87523e32aa0c499092e0dc490f553ba83e0ee225dc4bb083954e60dd893caa6f163c7b942d785ae36a416a8cbc91fb23f42cc55339dce15ba50dca1b07163c042cb82beaa631a2c1c8552fa2023e541d39116aa5b4ccc2b745598b221562a94c3b9077a10ec1c9552392fe52d62f085e51d7951d650883b486030c0409d45f7a06a4b922ccc6b112263c0c4c144bda33a45cc25e84bf0b3217da9f0cfe904f14e2e390938aa6a310c44fa4fdfa8ea36ea74eccb5062a345273ac311063e361a6f2d4b51ade0c6c6f94b11962236ac1918af099bb3c0ca914b11863e0c745884c49a6a20e4244fcd6b063237b2436d3e1189233721f4c3e9113d0fb6218886c87d30fa488f83ed1fbd2cae74e8a8f085639d2457c8af1655371e6e38c431bca54946b755279b5e390c18f8ce08ac7158c65f8acf064233aaa91c6e3246142e6861847d2171158e2b18dbb06462bca2b1c31d0ac552d607b8b00a6a348342c944dd824a1372995c19926a14aae25b84f8a50715749554fe9818e52d2246cb7326562ec2241d2831fd21234241552187b245927dacfb5202a0f9c804551fa1fa0f52a8dc5f11d0954662b583d4a93b127c2518e7309c65272a87d16d0c8a2df606580c716fa09d2635c2a118d62d7c2d28cd898d7169c635550ba1fa0f6a8b0c34506a60ca48b045df8bbe178c7608c08a467561478150fd8bbe48ca77ad0fd1dea3bb2238c4e308e146362ed918ca4c7344493189f4826f04dc158823aa50f3bb4943550984360cea14bc0c3052d300e6018b6b1356093c59e4c03aa12091c12a8c02aa1327dca82c249138d035606a849ea5a717942f092309e834b4c7a0508da12a42641ce908caa0723ec7dd530d86924c32a80d3a5244953de86e94f6a7534ea49d254fba49640caa75c21f29d528d612a8a34a933295c71b842b1ca550aea4c942aa9ef475430f942aa933187ca4c4cbb8ace32ea7afc8ff1d8128d61298a3495232a447af4b3f849e2cfaa7ad4f5049209544f054f59526091c64a4a919522092412a89de9523324c1238a909ebf3d7c5f454f3924e090a631c24704aa318aa76d393126553ae0f5856ea9cb1a444a254198946127c28a8476a81b28442cd88c28e97212c3a5940ca6a306440b74121869204829a2c0ff2b69198e1428662914f0c6445346158cb61852963c60b26894a260d1935092d7140c4b541098abe042265cc50f1971444e0189112a1271844849422581260892478c42b258d238e07e88f08db3010447140518db20142002c1cf000921ce4398052a4f70c8ca0c4e71890a39c230ac31b0c293cce1a58f329e2f1cbc78b441b862e106a930c0cd24f53f4e18d8fd299730c6c65c5085836a322a713ce2716553b6676c92889a17342c88c5041a15a42bc842905d0cc641027a5d4e524c23d2aa73c1b524da462aa72d1152236123480754d397f6091c4f74f259e4a534aa71c49f0946147423b54d3972a26e41258b4aa25344a4123825118655346a6894d3063e0c8456a54dd925e1612a6dd4db29ba0b4c16b8bc0a9bb2e4c16a8db8a9b72d8416b8cbea22752942b081cc8907120c88954d9803207c2a69ccc906462bf2a68cb371bda0c7468a50d39f12081c86b44e78a6614bc273849e832b1cbc0ca4299865e486c14c4d3fa1a60b1469f54cf85a60b2469154c7873e4232235c46b0f5a4102a62cf0d0981530e11495daa983088418654bb9c4e2cdc2848b2aa04b40940fd8f80a96b032c0d54e839b72195c6dd4b15962a3a0a279c63b09e552c63228f84a37746ec0e643e5806a160c1f2532d8202336c3928f409d874f2435f4ae995d23b0c66483171ad53b0e761831d19692ba657e8ec315d1380e6688e011ae6380c3168d349c4f142c2878e8497132de45f38b6917ca18b45c44d79846a1eb2531c27314c609d2666c7332659323e5868e271b4a35e4615c7371999305e6488c17191e30043168c2a9c531cbc32b86a6943b287471454af8ce2247a6b8c5c71fed123e2478caa919b23346b854ab997e333c4758cc6a93f15ac2f294090e59524648184c0a80f247c504502392921adc3804ff792ae18bc30494069f730d54a4881fb1fee23ec7da82871f713fde7fb8287204552467b682871eed523e0348226a50744849418fe8a9171274064885891ff23fc2514ec986463b22560c8b31581521629984e5093d199e3338cd2a8f31a2c35f547792961cb2a36c645020d1a4e349872ca8d7252476054698c1e220aa32c06b07ad515681a81f0a89716f42b7544985fe3b3aa23cf0327f90b5e16882d70541510e36a872ca86f1c6c38253618e324d824c5c98b286d51060e781ef000b3bc40025437aae6247a95ac5931ee547968f292b4945f28bc1bc5435a83e044aa19c575236114067268e3f0a022c5aa18cbdb0a0a2aa28b8c50f15513d067a091710add1e1629787850a5111b6236919096fb0d1c0d546ed96fa1bb2a13c0170e01507e02081010725507605f80c9093d))) (q (ReplayFast.packedGroup 6 0x22be9d184e51eaa22ba6decdcd18723594a928dbc9b330e04204840122f5365e9bd867d0c9a4e9a6c6c6d52771102e1398f6304ea3fa4205958498b3006ca3148af9e1a493a255c4ab0a1a142c5e144ab955e14245514481890212aa254cc591baa0c446c6448189521204254911a913f366444f831f0622365a280c8af0a01371e95e919d05d9366674e8cc88957445425591209aa3140427e850b166513fe27f8dec966b389c71f4b158cfa09dc07d811290c72c5439540cd819a218a4d0cb35134210ac5914ce38e321c84392869296fb2df413b44818902442a651cce526a2344264fc55d0aca159ca529400991f3e6c1f78f64919734fc46540f181e218d2615cf9d21de0e848924b6592a213e2054d4c52a4202a24a5cc6f16ca0a822d9c5b3193e0b4c1628d508ee342c464e46a3ad2a37ca2d9cc9f1a4e0b246e94001a91a00021efc3df216903c6078844288d72a7c03c89b0860f3c3c5de41f9a6e6395a054c0a92989040e0518d9881ef004c0e3916907b502a605481b51bba476c235862b022e1dc4908927522d604648f180e901d616fc2d991972512241404280f7087a4b3c2a4816b0a3208c4a158ecd0206409c0fc90bb109e0d3ca9341f9ab860d3c7e74103a2ca558207bc0a9022e06d49f980eb23c645ac23592112a6e476c21a952d212902a605480ff2526377431580a90692045c15c80c31d9e1dc42df91c50d22088c38c85e9038e03bc235927508860f442008103125902a608b8ddd0ee2071c2d985bf03f2252c91a917508d610f4054862b037a476c20f93f3242249d42a481191dd213ec944847914de126428a9385067608c43818307193a409caa0833b185603dc64786a3054240046e34c8f9f160e7c8624c2b9856533cab68d4898570a842658ce2860f0c1c84094c7213a41741429040929737740fc862b0ee208a411581bd022e071c2d985bf23b64fcc90892751d9a3ba4537894b204e03dc7e7494b9bba06f42a484fb27e6045c3b881c724ea3ba431585bf0b6608a49088ecd087a460411580d323b611ac8b29361185507e68ed81f9086b19741508cc9059a328a0fcd09524ea48449f981f91f8a045c0698ddd0ee216cc2df91db08d618ac21a955d221a4e1419d894b0e5a502431f86ff09f6110c7e58401298e323a7e5cddd08d6045c0fc8fc524ea10d411791651f95557600d80e5072254b6a63872a9f9737f472a84cb1c8d10d6235862b046255fc2218703083907e67e281171bba1dc421a822f03f204042d985bf23b611ac31593f324223acc2b5867d270a0cec4a585e91f965574a638a46886b045c6ee87710b6616fc21a5025a8a2452a21ad1db0c5610d4a6890809f8b37748ed9025204e54b43b88229045616cc2df862b27e6527c2b78f032af63f12aa0c0f721754096a968ddd0ee208a411585b30b7e476c31593f3293e15bc781957b29a23dec812552da3b654b48138ddd0ee208a411581170b6616fc8ed862b086a3f16a688fce9ef73dec0518fc4aa5b37743b882290456045c2d985bf23b618ac21a90251f973f2c7e350259f02420221ad57b2a8210d264fc2a119860b3464f4ecd9d9a4094a9655819a0a270aabfd1b527ed3f3e7c380a31f9d55ee4888700aa4f549c6d88dbb1ac2348c1958db29bbb3b243b84d559aaa0b146ee5579930206ac6998095004535664c081ab00ca008a32ec65d058a0b4c6ac4ec9958a18c207bc34f159203dc76496949c031a448e24c2b9b3638045828c2b1ae534fe04380852315327669f8c9caae736e4a678cbe9faf01947eb4c9d993a0a82ab6c2c51b71327664e82cd197954b6766952ca8b3030c76750e982f63a8c1f790e887170e2c1c6856528b155ae7ee8f6507523f82ab2ca5d14a228645018a53065629525d4cba9170110d621a93fcaac319dc1f5909caabf531c84a53618c5610fc21e85450a2a14842b19081045207e419d94c7068e29d40548d3328ca4d82623ca3d1b36092c6234ba996e62ea40ce8baaaabb100422155318d1254c2aacc405035554a65cd831f17cd3d061818f40aa43171c3b854f7846a271a856c06d29ed418611a878a9f97028c7be4307a1020c1c4364f81acc241844cb446b8b921dc20fcc61d1f0242b40fc8fcb014608a423554c584261dc299fc71912893c3e21789be88cb119478748f7930223da7b7cb5d16fe0c645d04771a3b61dc4aa3933f1ede4a94508922d22511dc6aa38bff27923dbc0e78ef1242254848ed94c52a8e4f2435f933f254a1dc2a90c1bd0a7a3622a62d1db2a8e4cfc95294c522514cfe7b79547077a0ee421d8a1122e6183c93a92ff267d3dbeaa393c90d7e476c8e286ed1ede49d48cb954723b644a48e9d4c521293dbeaa393c9238a476c35f86ed212a551c7b78635087610fc93a919723b6045c9e486bf23a619bc0758ed923e615742af9529003246d4a9051d3aa8e3dbc93a93c9238a045c9088fa3243e474c06291bd287a4f2490f91db17fe125424b86ff29860c245609080aaaf19a4338856ea98b42641d48f7ca1373c4c0445097a136425c1f78fc6a6a7019c04e5129a2524d4a4bdc97b172d3ace759856f086e5312aaacf030fed29c65388a7b09922a32aa6c60f29d9551e9408116a04b088c2b741f983f24092a63d4c71ef94d4e9a989b29a0b2e7c5aac24b16a92ec6017927e9723) (q (ReplayFast.packedGroup 6 0x107c161852f1612117c8e68fdf05be0ee48de836d04564d3ca0e8a0d182e092c577541d982e27d41258cc8a39b46d4307802f12653f7e8da843b07720e4c2ae932289cf3e8c21d8f1f09cd3f3e14388c09e3f06d420892e72b7a50742b394e289cf1394203849f094610fc2978c1b1612139c22f8fcf05da3eb4aa68f1f24f2465a7e7cbff09ca10fc16f91bd29860c2424795cf1f9e28327d6ced906aa3f7c9a58fad239a277c8f2c2451471473632b8a8e9fbf57347d68b68880f101c8e68335244218ba203c40709cb1714af044078946127c79e843f0a5e13941a281bb05b64794203862e9ceb39d47ef55e1a792504a8f2c62b0b7a16c421f84a3093e4dc460d852f0ade035422f91e4a80f13bc1eb53e9a3024b5206ac5b10b7a035429793e9280d577e82680571fc53eb61238251187d3dd67d6820703fa3dd27c7cf9b1f1e0f9c7b250d59e924352aeec5cb0779560e0ef938ca3ff083c8ff510dab064432a5ed2bf25d208fa937d26f04851ca639482ad29c252f44c084132c09101e1dc81130b26101ca0f55db9b6a295c1258c609fa33f444f54b9197220cea734c5390a7639a2aebc247188557565b489f5048e305aae8c0ff253d54a635b92aca2e34adc08b4dc3800a07d2577cd6b199234b41318c3f1bb2370c6968a6915de4daa62fc24b18bd395ea948b68966f45c45f34b179cae2c5c59b850316654d2e9a589be81ab035429949d79b22275aa2ac1b513092a362479455151a37ac1258c16ab9f5154150525d848e30028abd15724b957364d589e7048a271a7e8ccbf04962fda7c4cfd11f11570607189189fa3028c7e8549f96a60ed2769c5cb0d810f960fd83e488db07f4769414f99c6053a099c13308d9119628e8464a8870d14a2154858932550a05dc4cb01754fa636a94849e6318e479841058ac2041211bc347046d46ee9f491baa3cb1784a4f43e58c420f920abc15723c90ece28383b29f871b847e1500d805a4032618c579186125f6031897ca8931c6ca2455bda7da4d0690c83b925524d02065c27704ea032c92055b985be4b22adbd32b253d56d646e95b3924e09027e2c24f142924660e78ef1123133ae6758cbf062a32ba5c7c5271f892a7654e8b8f062e2abaad8c3b10839340668083bcab5b240c74e4c97956a325c8a855a7841a0ef2350c6a1220956961dc83bd08720e4a457c495115d54eea9d81189dd300c477455a19fd209ca72bd5eb1cad379e044805f00ba3aa2581d5a115e52bee6f38afb1605568e52e8dbb04ae396a45ac8b50675461e12b9670910745cc8c388829bcf14142878de695f7140c57d5213837a4aa264dcee124262faa0ceccab198e326c0ce8cc4ab3f095c5794a6594ca111aacdc0c315e940160f09004ab2f078449955938d1e487a82ed05d05d9563e17e833aab1b0054a31d45f0ace518aac5c91d047a066c9af526392ee498a922d38d24890bfe15782ff0e59560e1a38272aaff08748315245a48a1d0aab6cc1d282955867c783a921f1557634195e8a9eb53d45ab8beb049e2712aa4d151156a195c81e50a9935a26bc31689c4916722cc884503daa92592a60ec9f9183931c6638809701360e32138c91d04e2418a7d6cfad03f640f260ecc1d23521574854555981463f6221bc43719b54bb6976823c9caf395c2828e98813b00f404e554193022d4aa97d627094554b60b493ec8bef4b94008927e847717ec11d85f695372a6c55650d19f3a028c7f24ff39fe61eba831c8dd0479401611c89329ffb3ff480290d1050e418aa93cc1d142154864f58ce7049e2fda59fca9700f22d1a510cb3f16f528365468a8f141a18b451054dda83a538aa67c0130399531612a8247191913f627e8e0d0a0a2c1a27ec4fd0a162c2aa4cc0871309523e556807913854b7e0de92dea8ab42ec861869f217d4ca69028ee9265203ba457cf0d115d4ee6973823c9d3f3a7c6f9825715292a1e55a8a871f0148fe0ba923f291d233646683bca6e706e40b950b9a17242ea922d18124892b06a2a8ac11492094c514536193f247548c3535183c608e48e74e119b3e384412b8a40a4fb332412b8d10a38b519ca6e8532a2f74e34233510b99ce43be4f58257197d431604290b5810e008a656c085010e32b283fccd9197a095c4f44cad836a24bc4c24acd995a32f41898acc9aa34b748ce94148a0335442804af79aca0c5c57b505d8d222bd27d0d40d20b92b0612a82511b4d28967d08ac11dc209545124c1d93f246a448e8c1d04794076018942303593ff680e8ffd051e41fa80ec283050a40721f6c3ed2931417648e8567118541062938964a00307d417081f081a308f40cd81a101a105be0cd819302dd06b611f891d047a1c8438d88dd018606b274dd251165723741204ac9873e41a21d1d52f07462b241d48f9095930e8c8824a9d86462a72466c43923fd22ce7ce83a72249123e2478ac911662332441ca1103da220c01d841c891f22cc2478ac8953b0c6454e4a65812a10721f6c3ed14ca108c54549779656195c74d4095812a25da7e5ccbf15e60c5c6b04fc581d62592571c31115c53e2e93e93c3026245b249dc93b02253d566cd8dff04ae28f257acaf505d93a4626684c71d213b3675395589d3b338c26043a59c4e044a1d1c3a507463e62713c16102aa06aa6eec249189510b6216842f1381) (ReplayFast.packedGroup 6 0x439e2a284a298b315842ae8c5928bd437e8de93c726fd43369c68ff8a17b55c41bc4fd5a9ae3e3c1cf90e307ce3f52841d1c308850ebe26683ae854f0a9c0e7938c8c670f04478449b8b9218ca1e9d49f0779037e24d80df23de0f4caa942bb857619142b742198bb60862541cebd2aa9162654191148073162401c46f18e661bc27d1d10721e20f8c8814a83aa5644624dcc62b1d7a511a270c9bf0c5e561c27088db1375138631a8fa317fe129427089c3137e561c21e89b31a5626dc1b784cb21cd13864df8a83254a26a4317860d136e02442fe8635083e561c8e189b31372131c98f84e113592a0e7fb862f0c1a26dc95289a90c6a107c841898d138a26fc317860d136e4a944d4860912ae18d420f93c92b0e26cc85e89ad1506131c35c8181137142f685e89b12a22537a85ec2dd23b5420e3eb880b14d226fc1b79587136541f61ab89b092cf145422f89670a921c64a7f4e91867614c49859181269d355615084c71aa937fea2885f490c708446ff472b90c63a443954dff841a02a26fac287272d10ae6ff8a3d085637d2579ca3314762854516908313992aee55d899b04962bca82fcc5704962932828d15318992c0e1a0833d1a412bee57d8b02828f06bc03c81469fbf40d49054fcf809a491ca304f41a49a187c2974edf81721a62481c4a323ea240ca6e480f9dbe3d04396473f82823f8a34cc361006e1cfa01cc2350072203a25ac4b50b2e191c34c4ea582a63a927e6c92f25cd3f0e65d93fc9f5b1c6c3804fab86aa3f3c7da4f93899a061a7c5c1190d6e2c248ec4f758dae1c027afc9830dee3af2571d25f24c251721c8c59307212b367e6905c91ef2b3447b831d15c53c7e23e8f929ab73c249fe4d45841608ac11e4c87802a4d125c8cd9f1a6e0b347094b178086008a584c55d190d131667184c4819719140654ab398e24d82546d47101b9283614390de933f267c89285772245267e2b98575224d22d645a901491ef586457848df9f16485c33a48b5851e449a394c3a327ee15b2328c2c505a6356a2b1d189194913ce08b928123e61574a9d44e5a282414489f907d0cc64332231cd470c5a360a230c4eb28c9101e5d1813b24590d4e40390c086033f8489183ef22390bf635b8f5e852f1ba40bd4115920a24b408a4069869242c47f48069060107a605b84f282ff1c7c380413b9782132c5dc40d597162d0412789ae819b05fc06688f501aa139457787010dfe125408780e503d2513c09d85c905be4f2431783b92b92487c47b413ba89e043c0b58dc705da0abc987896f05560ee44d2872900322604136813a83d313940f485c9015907a606a817f021a1394328417f981a033606a80ed03d20a5c075944f019a0d4c19d82fd1d522374502810f021a54fc84d896f07724f244c0919500ce05fc16f91bd116a126a0bfc0eb23e615741c9817f11163b621a9c0d503d2513c14b80cd06a6043416d82772b924434559860d080e18d4aa083b483d30354272846108c655f431a85b10b7a158c0f483b488c710fc06a80eb019a118421d84632a5e043408780ed067613941a3909b11be17241dc899f17fe0724114901d298651947d6499f868e04e46ac934e91bf0434328c2ed12de3c7a231c49502d62e448c088b488c3033406a84070c6a18c48cc85b10b7a24dc48f80c508c2118c075810d076a0e4c00c803d22c1101e17280d512de101a31ec1d928ca206a203c0d5021a03341a9834501da03ac84d82db01ca10ec20f854d09ca0ee45ff862f254a45cc2c98407093618f422f9545162e222c7ba8bbc8c7b0ee41a98345072600644c0803d2bb2222c8b083b906da04e431e4407868a03541dc92a5019a0d4c07582db0a9a139424a852f080e4c2c328463d977a339460b8d451c8e18f471b4651abaa283460b82471711033606a80cd12de0ef22b1d57d161107a61769177265e2bd43288a110bce07a42b788df1259101e2758ea9130228149a940cd81aa10fc21d80eb021a043c07680e5019a4a6c20382df237a09cc13b849b0ace15ac2b08fc30a5d101ea27843f09ca0bb415784070a5e126c90d91ef1e920e141d8802317fe04d46ac830a880f46847d583b9222604e46ac9480819b035420385c907724a6c546849b01ca03b4087810d01d610ec21f8fa317fe426c066845f070a2c5c01190bd0ac6123ca2d888a819b17245ff8fa3077247fc4cf80cd0c3e0c2458b8135280e222c2b190bc819b03347d6c88b2bb503360668fde880f4a6c06a810d09ca0bb478f83b11e92101a546c0d501ca03b408680eb087610fc24a852f0c3e4a6c7d682eb05be17249e4817f23fe267c5464fdf9d5226049a94fad821a4a6c6e3840789ca0bb44b784069e3f101c9528a2e95df25045ff40d581aa3c7cabe849f0c6a18c48dc85b10b7a1824a3a955315de417278fc5c528dd3c168ab95cc961318d42de85b122ee18c48dc86092aa651d457a4aef81aa18d48cc85b1037650d41da447780222692203d3c924f20b0206ac49f01aa23d420384e515de172431583b105da4fb49b88f4908ee005493f4aef89ca127c1b3921b27924a943178ac505da2bd4085927889cf430c82f82872005035620384a3087e139427385c90b6216f431582ed27da4dc407f856f1e0a306c06a821f17623eb2273c43b1f463c7c27384e5080e127c251843b087e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c2a483d90896069c88a8ed1090235d470a8cd3063242da64fc1d504ee13e6087802d021a03ac84d427781be08ac117802d06ae13e406191132646158413b8c9f06161c6ca76908a993f13e401680c3045e08ac88993230ac209dc64f80ff03aa063c84d4c9f805a02149d395c1267d13e6016927f256e1b0427c470384fa0a2c83c44f9845e0d5c95b80df0456484493a8305211631b411e8241210e57047d68a2481bf13e406f870327924c0c5ff822b015257040ea91b524ea4afc8cd470390c600b493f44f992de18d40ea802d021a043c78991b3236e054449780e30356260404a83b90a92110a06fc22b045e075401680c301be25bc5ff810d021e365c789911300464e9c8da40df8152484493a822f018608ac0168c2912322ffc0cb87030616529c13c82732436327c88987010ac21abc85884f904de06f429780de9b2f00b408681d5021e08ac11782df1b2e426a700c30b1c021b6c33e508ba116497cb15526195fe461c4cb4de783aa00b46f34f45a53250947a2508b82d23ffc0b49261045e08ac23381c92c564a8c0b481d50a4246cc81e8a8700ba017c0de90b11d52422c9b786bd128e22a42f4508b956a454464b8657211549e606294cca4c351449fd525b90c618ba7ffd4511ffd2bf657f8afd2a7e2bc2928c2a119520b34667524b868e063c0cd812d1dd13806182935704da15bc0f38e00a48300c4a5384990afa065c324939aa2f706d49e04477822e0ba48bd81b52756246c23b923f25ce492c9204d419c8638f46bf8d4100e638ea925c24324a20fea920c91b022e0ba4233523fa2e60ee223bc91b22f6485c19c847927d63e149f6841108ee3c0a91ec1b501cd485e0da926d293256da0b9c1b5243205ca8bdd217253e045c2fd82e9123645ec94f85b5283e06d497393ed022e0ba4208891b076a111c8e192c30a321a7481983faa42f1adc08b51ff97ce140c5de46498c922c5694f80fd036a32b494e4649a3fe47e409680eb065a192419883090db63e144ec464985c606d458a916f0c921ae28ffd1f923fb03a47c551f9a3f245ac19691eea3f306d40748221127947be0968d97060947668b785a0a39b31c49d24485a222449c24290149d3b370494a41a39d3a068c349473f8e7e40528e3c4b708e9462e3019240a31340cc24f8e12806700240198217046607c2886c57b22a511be237925925513f2e4d580791e7a2a62657c2af22192b9651a8a8a959f4c0444043139f960c4c5728311159d0c4e189831d195d460e1a590cd18e23c3425e5157841a2c6a8a9d1570ba941063ac81a88bef08342fb4f8b842249fa764c4e323a9356e7ce91250752446a69fcd3f06460c845ae4d3f95320c7c54f4b8fa06a3fd23e5d50b003a3d3a0bcd34d0cf205e432194908da70ee420083bc8b7332ac9d08cc689671b4c98843378f261f2a0bfc70702fe389a032cfad0c5d011619c80450e0e01940b1816901cf0214a4c40658672039c0228065057f16dc2e1957a80cb0ce403280e7265608448d540658672011438380e7046212cc96781611d420cdc03282bf013224ba15fc1a10ef608c41068211057e356a19bc0e70672011438381611d4212cc19b923d1e1215ec2e689310b1e15b4642433781ce0ce4022870702c23a841188ebf0ef63eb425992cf057608c4106821123fa356a15dd5b12305011669f83390576458ca1b80e7046201142e5820d04860cdc9a69152866f34fc5c742bb81ce01142938d3f067212cc967820d04220cdc11885cb0af219e431f85b9269a0aec6ad938d2c55356e22383ed244a42dc848834f2ae534fe0738085010e06d4108893c94cb038c9bc40458af2039c19c80450b6e1adc48887051a7e011419c80e70a7e1adc11893f3296901162598045171e356a022c4b3008a149c6ad40458966021404385790b9a0ce40da8a6524b601140b94a6581d6356a29fc66512a5039e7648085010e12cc19c92cf208215e48c4816902ba50dc7c58c090baa173c2c780e72316125c29f8d0123a229928c5cec9231205742598087208202147c58fc281cf039c7e14f8b8cda24147c551899d92021c820808523121adc8c55189867212cc7648087208246242bc8085259e30242ea95690b9e49cc4dc858f24b634042238045119205cc0118193083a474436a84651f854626a969358a0830ce476480870e0e05a404294549d930ce494095b693731bdc78195328967462419c84b312821c1429387010b7a16c42e485c51e7a3b242b7864524fe2ec4008932b208241749f792e5137246e2820d40303e602a2764c3390966250438087050a4e17149a644b3a59e12cc22190410b8e3b22820d189238e2ec482051c7a38e4b3c2598443237217da8e3c3390152408c75593fd09660ce4967844323434cbc38044b3a3120ce42bd886309664c8c0b7497d9f3607ec81c44b386724624306897d0a4e46648d0857b0966174c8b4858f083a3afc8e88230a3432524811870113724fbc054497d8c1a12cc19c87070e0a25942bc891112fa163c8fc841ca313218c9404045833604a40225157a4ee02a269fc1691a7d454e0da923ea283199413d513f92922ffa808cb090afa471a804c7070e0a2c242be89109fbb405480883e32011391629c85371c8912ee0d084ba922f245c7ee5115898612fc38c84f71e9d120623c924b0901) (ReplayFast.packedGroup 6 0x15a4a4a92270e5e1b9466b8c8522522b1451480f3188e2c44578850f00f206bc0de87890cee367c45380db1abe053480b8347238204e43bc867f10fe02b4409859f265238a4ae587708f5f092c5fa824b190a44a43d7856918a91ebe1258c470e6e0b4c3d78c57259e200c55c8c2100f2048caf3850b14de312a3d7cc8522521a6c0d9824b188e195ca4a8ab90a1e1eba401c32f15b11fb664281bd0a9213ec98a94952252187491387ed04962bf46258c570caa1ebc5fa47eda44e32140de854909f64c54a4a91291482266452686550f5e27a2356c3210e6e1ab4a6f47af86421cdc16993e50d5b06543e9870f10fe1ab405646f5ac461bd452287898a2a497a37ac0f30cae0c7c1699623188e1b2428181950362470c4cc46cd8d920652356c59f0d4d16268948c850ad31fec4624557858a2802079c0f313d113d61a0872f0d061c5a250c08f024a0f040a38775100620d41fe87111079101e17586c0868b2ffc37f866904f508b650394d3048e309a07bc0f70c5e182c30681bb0942044ca0f822d23964bdca34947f25360d149a081fd1e7a0ca475084e109ea101c2ab822f1d45155e03c8a9b1f9513d6750908e8943472c97b80f70c5e51a425081fd83fa07ec103903683fb3e640fe8f70894308b407b862f0c1a4bdc0dd91cb253651fc8ed92b71e7a4a941a2803126520334aff83291d4208bc270848d2ad648b405186cd299223a47c78406845b3cf407b862f29fa183431a93c923b606ec116921f2552125c0668442845b03dc31792a5037618341a292a900624ca207bcf3d23b6472ca3f84f5181a4a6c194858901ee08b41a281bb05e704047898568845b472c94d92f723b651fc27a8c0d06523cf42c480f7045a1ab42cf82c3068a5754a9f88131d5645a425094090dea14e417985fd0c621cb420f94510dc653248a58d3b2066340c2ab8cb08deb2d9c4f8824717f91ab6307920129790bce8e584f528fe0a84aae8f3d25360ca4606859f23b60b0c97b953f1fde204c25086f505e62d9c6598ca113e233bc214878885e71cbc26586ad10f64f8c5ad8c9905e62fc237acca913f63424adf8cf88b130a842cf82c325ee0d14329876d0dea4dd475586af0bfa183c306953f1cd2557468a872f0d4e21ec9f187ae81ef03dc2c4909b083e3cf494d8329181a51fc27a859f23b60b0c97b91cb1fde10f425087af0aae2dbc4fd8247180d1ebe5f88b5b048e27922abc2a10e5e0cfc36587af16c62d844d58b5915322cf429d89870d06181c2ab47af8f5e1e244f1824717dd1ebe4f6824717f11e263c489c715622fdc023808f035e01e468f89868f1314ec15086830d960cfc39781d10c0e1c5c42988d5048e202443f89f113d64b0446989f312ce281a07bc589213613d497b91cb088603dc441938d13ea4a6c1948c0d28fe13d497b91cb24ba2e22250cb5f17ea091c4f440f78b12426c315947f09ea4bdc1a2857b039a47cc2e980f70f1213a4250857b039a47cc2e980150b1a1fb42418cfc8b133cf4606947f09ea476c97b81bb2a7e16f4066853319ca162468d91f3255113d6606929b25ee51fc8e581bb068a426c31593750af607348f991bb045200541948f3d0ab223fc3d784f5140e44547f947af98de2a6c83c901701b62ddc1318b8689eb23fc8e5909b0c564bdc94d82290ab215ec79e81cd002a004c8dd91f3045e51fc1a2937503761ebc868804709ea028c0fd8fbe89eb18ac9ba912f0a9a10ec954921918360fac69d84f48f5f472c84d862b25ee4a6c1148559045e1ebc7dd81fb1ec91ebe051929b25ee472c84d862b0af646ec8f9947f068a4dd411782290ab23ee447f9235039a00540dd824718b61ebc88ad2a91a7523fe84d862b25ee476c2bd81cd002a47cca3f834526ea06ec06692a90ba623fc3c450d19eee43441438f6ca137466497b81bb213616f40e691f300224aa41e9509ba5ee18c4305947f1a25423e194848d891a2d7a69fcd3f17422dbc18e8aae8983130425f8597071d1ce684787390e66396a847cdb70e6236ea845cdb71cb20b346a3508788f253ea629ca4918a6091c5d7500da44652e42f44f15a81e138c2b581d908ea3c540644f218af6455a778ce1b1bf217c470e4e9f9d3e29726a8c2331aa100fe43186348077073c77891b5007600fc8fa4afd95fa092c55c4e9f98ce092c6dd42bd83420af49744e03a5ca02a26cbc1c52875327e04c822f1e3613e606f908b09f20264240820b039208ac117901d047e51f48d9943714430bac33b44f98902075427c48e382d21c1a259c6130965120604c80df21161204a2888e30dca026406f908b090208ac95d89f9039208bc01680ef165656d4831955b0d5e08340f0892d00c6089424789a52cde11147018c9d1251238e04c80df211612040e4822b045e00b4471801d00c651f41128f2101de56d4106955b2bf6123cad18e9f210e12640d248e38132037c8458481236d186e4fc91e3251e2d4c109448183aa05440ae8085125e26044714277944226b204cc1d5005a09dc8f9810d021e157464f900d01325704a288920813309dc04c82db05c60754087810d193e403406f822b005a422c11f88dd0e42566a04cc22f04ee043401681d5021e3c4c11580df256e25bc8f9855d0abe158464f867d211e0754806819b060a3c4c00d8099007a025c9fd861b0772)) (q (ReplayFast.packedGroup 6 0x1a7c4e1404b93f241340e182410096405401891f311ba544c05880c5222244642f38f3121d9012e06992e6809308bc7f195df039e009c5fb904c806700348918033041640e47cd8049045e3f8a024c229004e028c038904d2bbe3b1c041807a80670034891822f1fc6012480a91f3045215742b89513209a577c7cd82070146009c03d875b0eba1e4c8be87410ea23b1c81c91190d3e0ea493485ab0aa200ca024c2291f36012483b80b7038a08bc7f1802b001a448c82695df040e028c03d875b0eba45f43a8879f1d8e40e40258233142205ec5ac404ba24641348be8ec720721e4c05182070056085c12e8555246e188c449803721da0adc1e44049845e3f8c0068229209a577c0e1802b22463e6c10380a300f61d6c8be8ec72072193c8f4911102f63b7c876400d84223e2c5d88011002a00947cd8fe3001a08a4aef80a3009241dca31897c80930844024912717623e6c0068f8b004a08a45b3801116c64462024c21117623f8c7cd800d01463e2c01289b90452577c03d87610ede41345b3801500222e1c83b80b70cea1adc0ea8f9b0df24e4406e804908f24b943079446801b08445d88fe303aa3e6c5b389b91f1600544b7857b218200340bb848501c2028c025907705062642242d11f2182449c38388b50dd62b6a070c211176208c2006c21121822ec40ea8b6713723e2c00a896f0af600345bb907705063f8c7cd80a32b6e2642006c21121822ec47f18f9b16ce26e47c58025002225bc89388b50146003481c835f185e0a7483b826701c21ea4242876315fa01ea025cb77292e215c1818704801b028c0fd89aa80130034025800900162a3403d400d8eaa1d4c3b7875f001a03725b3c96f20291c9e2bd82110d6e1c9a4dcc96f202a3e2c012801104222ec44b7911916ce26e439f90c104523e6c5b1d1ad053a3fd45b14bf7814601224dccbf717f11c9e9568727181226e25fcc21117623f8c0a090c097ef2d9c130896f04224fb47c58011176208a45fb8ff11ed219d419a86fd0df24e44973925f257e4b947de81fb26952fde5b382610286449c33a86fd223d19d635b82290af625bc10893ed0cea54a48c286431d562fbc1da8bf501ee41725fac4bd28192fbe3159374970f525c197885696ef220c32288570dee1cb448f939096cf08445d8896f0e7e430483b8f9b1f16004400a821128c608a40128bb116c73f8c051904d00ae25f68268049a07225f401a823500921d3c3c9917d042e1544a444b598d3243b2193c6e9064d2c46311825e95fb577c02c8ec921f508061009020958b018c2008089088612bc1eb4ab98802477a558c2111a250c9e178832694cb110c06684469207058c03184e3281e3c540ec856b12050c9e1938df48c77082c8b940e18c760382331d13b209e41ec89c866321951d9623c87652065281e6cf8ba704a229024e7cc451742091c51d48a59fb2050485b44ef825213bc756916684d3198c13490fa8f97094450c47958ada03ca3c6c3a1006e3f3a34bc4e316721f2a34ad01320160e9c7b645f9804e46922c3cd010af60ef21c1c38307710d267838c2b051e1a5219bc2c504c60a42192c3490d2e222210cc5911239075e4888704817b1ba464d40b58c8a521a059c067012a0f62055c1691ffd0286050821880b7016c87c83e32239016e87c83e71fc2016c64f901280b743e41f38fe1045e42fc069822b2096016c84c8289015615f405986e5016a41d405e910f0c86124c33d40b58afa574c80689470d7d02ce84c822b20960d3c05982ef05e241d4a4b80c723565142059d215066e0c92055d0f907ce3f8411790bf00b6426414491252132445c36093f481430bbc90d405b9f320b0c115904b00b6070c0178f471e860d8c01488a50e464fac81b81f7006a17e411a87990f2a1d5c3a4878d009202cc05a80b703b6075c05080ab031a161c9ca48a5a17e08ac825912504d241d488b88a5221e193c8de9037053a00d40fd85f9046a23fe8bf81d684d30a3c05b863b04d123f680f8798914b02e414788a5157d235664f81168fdb1c843f641058ad60412462c3651b2d1c963928fde912f0d3407948838e4232ba429c0fb14c912ee39084ba8937183c24d4135826a530241ec06b280d1c7e38f944883db07cc2b3855d2b6607b211dc20f047516662bc85988ff70ccc8b0434b86964d423f6c725264d1ebe2bc88fc8ef339d467547718862109470446f58cda1bfa2c4c5150a9113f636a959481e7321489480f309fa35c437a905e89fb3214894834790c602b2079c589145203cc64287711b4a0d1c6238dab102636749678af1037a29bc98a8d9f1b4613f406d84a08ee332148948ac509b7107c3184347a25232142b486f5244e1cbc6428c47068e368c28186c90a6e30cc1a1949b1026107c6ce860725820f044028809106e13d438b84db1a421a04226919d20a11bd60799129190a0c7cb118c470dea1dc43bc824b03661ebc6258c4f0a12239444b87d90ad24f9416992268ef303cc64296230dea1dc4623831f139e29042848589244e0b4ca4d8813083e28fc3bc81b11332525452288e52a2a4b023bcd227188e290428481950fda1b2452246f5ac46311c079831f0e66470c3b886f5049606cc3d78ab9189e01e41d94771a25232143298657244e1fec2e386b88deb321489486f50ad2292a1a3d129190a) (q (ReplayFast.packedGroup 6 0xb9c5e08a5b04aa4a9472c42e785ce118e952807e85cf51fc1f042d99566110a03fc07f01ee01fc1738a5918c62efc27a8e5b2a42394c9dd91bf2412396416c832908c513d6606807e85cf01fc17384f5181a319a27ac2e713a209545a3807f2a4213d461183291e3513d663093bb237e319416c862d181d0b9e03f824f049226d427a8329066a2864a908a5d0ae20b9c16c8a5b0c5a280a2b8d1bf14ad13d61278249136a3c6c03f434386663c6a03fcf451db215c400386270c3a3a7c7e885e709ea01fc32b834305a61cdc2f395910fa221a43d585f90f12576a27acabb2386576a1a1cc350686179c03f8ed90ae2001c30a862506da189caed878914de35f43188db31d3e36b48d4841f0a6e1cbc364860714d2202427a871718a2348a312c6252792189e4318ed88c4b18540798c350bce01fc76c8571000e160c74f872f2bb607541a1878919b6204c318872d1c8a36c46d6841f0d861a04303885512011856a9f95da8bf3317c52a45e783aa3b642fc8fd100fe179c32c86150ae2001ca23911a8c3b4f242c1461580fe3b6426680f32b12576a03fc57100fd17e62b880ad1db1179ea108a508b5717249e4458383aa51dc31745719e8a15a476c45558b8e48ba1c5c401071515460ee848e89bf06f422544d99e0a03dc60142f183ee314c12a9364853f03dc176426b8442008a12fc20b18b207320f3c19b080a2d92041c08312de188c12f4083a56e4244041822b04523f6485b834f1f22028c0f3906d04fa3c6c4f341e7a56e00c42be8645294a07948b74083a56e07dc823808303ce42dc1178fd9220e3e448f680a31af21eb481882331852441456e90e50086166ca0a826b0c8a529492082ef07d24632135d1a72565020e8239091256e07dc13590b7045e3f648838623269240c47c88035046a020c14e829f22de41b2135d04721224adc187834f04d641b4178827d09b20d5c0ee8caa89b3187426c8f1b195513663a68ab484d74adc322916f248209ac76b868d06e2483a135c645294a4adc018857d0c0638020f3d2b7006215f4187825f2122137c1a78645294a45bc06192411e36440c0f290472b6a52048ad90ff007e07546208de3046a40c426c82b503ce43c487e856e83cb09ac0f282b684bf4adc0fb803112de1c8c882922b07463e448188583220e15cc96890610f16217c82382330f4608ac44b955904bd137e836830f21220d3c13e803f094f3c6c665448583aa337433b446da1760fc6859839f1f0d0e9ea79846686c71e4c8be846c84e3083493940b9843609c203ec5070d9204940d887d70fa21df43e6886911ce052c96d84df0de248ec05c807c856f088c11094e484bb36bc6ea85f11ba1096653b8a730be2294210bc5050f89077610d830503362b3a098c21b044a0c2c09881c7004607160f09062838746cc80b41c18c1e50a20d4d5bb089505ee0088019130904fe27d8ba3174a2d145d38bb316be2dcc5c095250c2a2eac28c8aa0816302a42334099862e2852041c8ff1ec1012e37b8004809329bcb154033835252342fc4009a36a462a000c001209a02c401990c1001a012c04c800920ee0bc45ad89e5048e09545f892a5196d0026025809900124054058800d2246020c893899f009102660049015016200cc8608283116a41dc041d3eb002a525a025c001016200cc025951300f74c8c118404b80660bbc0049015218200348918575051e012c83b804980f601241508e7105c64c7203dc009202a00a47cd404b9bea1e9443a8661223100260588001006602641184001816200cc860800d224608ac7f18f9b000247cca898207014626ac142907718b2020c81c4001a23202c4115803321821cfc80a8fe31f36009c00090fb001a448c1d48207014626ac0048283116a12245739077223e033c41240019f3602c4115803322323f8c02c90c1001a448c1d48207014600048f99513009640e462c9077050a26aa000cfe3004e1cfc000807a816304fc82681c31f3602c401480d3001a448c1059039006a07dc01990c104563f8c39f817b009a1d3c3a9873d0ebe01ec02c90fb23020fdc8cf90ed038a18d431186d3149105ee06990c10e7e3f8c7cd80292246160c01a81c102f60e9c88381c50eb645f40ee829d282243ec1b180590e7602dc05c931d20ed071603d8059282243ea09fcf9b01620034891820b207200d40fb813e838702c40069123041640e47cd803503ee028c7f1822b209a04fe76387910eae446406ec3a912b502c67cd90150162028c64f8fe2816340540e480b1027e4444105903903ee00cc00682df193e45bc7f180dd046104fe24b864301c30bac33c40dda0ee448c7cd803522320ea4934874f22fa528c11987530f421cf401384a7118a43b402c90fb28561b4c2008897162102c680a8f9b041640e40fb800d2246449c64f8fe30146020e88c804b806a0ea434f9269248e0802024c69f223100ce1148f9b045e3f8c013904d0386577c0069123009240e41058207014600cc81d8a11055605ec87690770d3202dc80a91f30ae2544c88c869f0f1900ce0069123009240e4103820b045e3f8c05180272bbe4134019830f058608cc0258083202a050c09f80b103520e542ca817a81631d3c3a987930ebe1e84425942f04ba0964312862706a20fc43fe87d08107082c006912323e64adca8991192836) (ReplayFast.packedGroup 6 0x15c45018d4909ea183c30e85830b3e17242df820f0cfe236469a90cd0212132c21b8d4284b70b0c019418b82760a7430a81db03160b14ab941db835e06c4515418b8276098c18b812300fe08cc26d818b1456296c3418f392c1a4f5460a81890fae1f3c0e787110d9e202c3e0938d14aa0bd452782150e960ff491a823f083e0fb492293668317048c18b813b09b6098c03f823303161f5c3e7878710161f040c482f526fa0be410a874b0e1e1c444fc82a3039e48d411f823d248a066c0ed82570901076e7278e3914fe0fb41fe418b84c6048c18b813b09b64dac093807f0c36062c07a86250f8e202c1df81db2b225844b06870b1caa396472482a30936236c30e81cf219a16fc084932c83b704ec09381f700fe08cc6dc8db127aa073c9c681091b5a076cab787351b6e36d4307861d093616fc7fc843683b717fc302825b28a6076a1dfc1d504c64dac09d812700fe1c2438786c30d9e0d441518db31b62073c08483bf0c1e18742df8692877f01fc0e7938d1b5a049c0fb82331b6e23c475a83bf29520e5422293671b6918961318317024601fc17a937d05f20854384870f06a20a8c6d981cf047e08f4922819b14fe36d226dc263027601fc11987bd0f721edc40587c30f9e0bd49be82f9042a1d2c384871113f20d446d68a2b11e2023c6db83fd0c1e136a30dcf39054a36e438595908c2b00cc17581268a7b04ec093853d1cba0bac01945f9824e0b84019453d9b7606c418b81230e6e0b4c1a887d30f9e1eec3e0853d1a9615c609382df006514f603f826327aa0bd40e78215246a568a280c9351f5913d669182571a8d12064788dac8867077c95d821d1289109e58c959f13350f860dc852324da243485a817685df07540da894c8067049c03f80331dee049c1a3803280b30074abf403385de045c09d812700fe49d41f080331eaa111402c810904263cbc12181c70c2e559c49e856d1a9a06d49028fda80b346a42b6403387c249d41778117024e01fc019824303c224bc49681d5041a3ba40de93ca806704ec1ca83e105de045c09381f700fe1c843a1955127e210cc0e38481120a4a4c1f684471f923dfc852805900650f86177812700fe004c00c801d043a2cac83183e1038211140de861b084d11669ec8ce68867422cab98257204d109e10683b887c301fc009813b043a007483181272b4e01fc10e8f55183a15b2177c11700fe04ec4fc821d024e4e340f0892f04360c4c49682ef24220f8421c807f13f208748db938d0136186409381c9038e08a4106893103d61b4c062805123f614047c490d721b2188452c43e180fe4e34ad3812685df045c03f813b13f20874093938d03c224bc10d83131eaa0bbc2258f55024e08341d142efa71a07844fc821d125e086c0de917518e22124236931506750b9e0de8922856b0c741888b191a1e360a11bc433084e293a0f5d59712a904ee97b81278276049c8ed83e08277049c1f0813b024e0b9c03f82db19ee30340f58237056a18b476d42b594ba095472d423799ce09544f541eb9a8e0954501413b824e0b9c03f83e1181a0b6c67b8bc316ea2e0c3168b60824f03dc0938bbd2706049e03f8127087e46e2093c81300fe183c317857b00fe0b9c34d81270c1e18bc7f782ed22a5049e03f860f0c5e0b9c34d812705de3aac8b4857b24fe49dc3488c86824f049c03f8fef0c1e08dc10d92ff047e066c0c981a1027601fc7f781eb046f1f2c6b041eb80fe183c10d8237047d049e03f860f024e2e0c10d823f03d608de2ac92a483d701fc30792ff0342064c0cd821b047e04ee0f5813b0e3229d42bd862e827707ac29e82b5046d049e5d1807f1fde2e4c30782e70d36049c5dd845908c645a427a8bc3062a04ea27ac4fd0daa15e4986413b88c6167c4da807f1fde2e4c0d98ba305ce1a6c5e184f52c1a1f4c43f88d3176e259c09d865f177113d634d94da88b326d403f8fef05ce2dd495282ef172606cc2cf8789176e1334b358315062601145e1412785de26d45da808f00fe3fbc5c981b31746183c173869b09ae049c22c887d16ea41bc5dc81bd0a9213ec3178eab1ff25174226846f2a96470c41f83130fb2583222cc07f254a075403f84d705de2e8c7f7860f05ce1a6c8b48eab1ff215ec2e98691261a4834537944703aa135c177869b0e5a336c371813b177229bc96786811b1a2edc1898aa323e2034c81942e780fe0b9c27a857107c2183c2e2862703aa18542b885f917261ccc4da81b305ce13d41f085af0b7601fc30794bd042a1ebc10f821b08b24a345c18951062a2eec97587c10f9e0d4416186bc8bf3185417384f50ae20f842d785c50b7601fc30785f90c4a28f4515864f297a280c10a821f04360b2c49f928d1432192c4a8831514aa4bac3e087cf29be4e0c4cd91c3257a294452984c72ac9193e03f857107c2183c17384f50b8a189a312c2e709ea15c41f085c50c4a01fc30786278d1a149431391b91d72110a313c5bb0b5e183c77689510b8a27e49c69361230653aa312c1d50ae2094403f83e10c1e0b9c27a85af297a086c6b085bb043e4a344a88db3127e192c22c8d230f5e185495e86bd1b620b0c0398cbe8c2b15c42fc8dbb14ba09445e145f98ae213d4173807f07c2183c2dd85af12924a34776821f297915c6a3f84f59782296c12a82511cb203dc6dc42e780fe)))) (q (q (ReplayFast.packedGroup 6 0x8b463b40bb98ee02ec486949b01ee1112116d1bf24124bdc16d832916960cd411640bb837a275463d8c390366152427d890301762af4967851918fa31d43648bfb2a2e1ab618f8194817731ec4868c391e4a312c4ea8c69085206f46988c5b0a9213ec48180bb18e604043568c7d262a31d408980d309411ab60d995170d5902ee39b89d5036631a40478c4b085223bc265836f129a304c98280bb1056208c3df87d910f64dac1a88285275d253616f8a1b214125163259472922704040de8401080a2b8c0d5490d98ee0bcc4098c7885e727541798c3925ee09545a5490385a62fea480c59f03f923fe4b4869091e3222c01948e99a823382473c4810daa1d2a46cc731276d234e1b8859d03ad0bce12b89d483ab0754179469783aa1a5a462c1d51e2922d60ea8b768e4f075439348af83aa2fba449c1d5120522260ea8fd690fb0754808485f83aa2e3a42bc1d515050e460ea839090ab0754752484b83aa3ba2407c1d5101d0e960ea83a4904b07547af481b83aa568231ec1d50c790bfe0ea82fe85fb075417e47f783aa22ba3e5c1d51c4d1f1e0ea93288817075420547c583aa3b323d7c1d528b11e960ea8eb28f4707548fa47a183aa35623cfc1d52af11e4e0ea8d888f0f0754624476f83aa264a3b0c1d519b916660ea85988ebf07549f0475d83aa54da3adc1d50f5d1d560ea94b48ea707547f445df83aa177a3a8c1d525a51d3e0ea92668e9b075487e474b83aa547a3a0c1d524651cfe0ea92868e770754a35473983aa522a349c1d50d251cb60ea92b48e2f0754987470f83aa3472385c1d526e11c260ea8f728de307549ba46eb83aa4cd2371c1d521911b4e0ea92548d9f0754992469d83aa48c234cc1d521111a460ea91ce8ceb075481a466183aa30c232fc1d51aad193e0ea8d328c9707544c0462783aa258a2c9c1d50b2518960ea8f628c3b07547ac461b83aa3d3a30ac1d50d3918160ea8ece8bf3075478645c983aa3c0a2dfc1d51a55160e0ea8efa8ae3075440d453d83aa3b9a064c1d50191141e0ea888889eb075476044db83aa244a26bc1d51d79126e0ea8ea8817f075405f448183aa1cb20d5c1d50355118e1d4912c88b3075436a8ee6877f18d42e29199077e5974b3a8d9d084a366a1dfc3bf293618d48dc85c7084f30fc1238b9a877f18d42e391b9265e0c4c4e689b105c651044ff81d120610c4e93f80111c0508e60ea823912c50be675587f685eb0754a9142b583aa5614786429781b6196480b4133803a4d3433c813307b90a4e0ea8fd7044d0206009808084b7529c08b418ba5160b8c346925f1d7206f49d586bd1ac609b424c89828277093c12b8b42824f30ac14b8f0680ff01fc83c828f1ff501fe1418285202d00ce12d813b052600cc09d825b031636ec093807f0ae2348c11d8d610c5a32fa0c5c25b031604ec9678db4852718546dc425b806601fc0c5825b052601648cb80971f990a4e03f825b05f2049a02cc01300b1096e09d861500660b0c2b8910b056a0bd43e987b1077e568c189829304b613d2149c13b0c2a00cc88583bf2b460c4c15a82f50fa61ec42b882c31406096e12d8292877f04ec03f818b0c2a442c15a82f50fa61eec2b88045259e0ce468783bf14b629645018a191ed64f540e08447039e4db21dfc18b006601fc68783390276185488582b505ea1f3c3e087d30f7615c416184f504ae096c72c8d83095a4df40e78e4f271a042428f8a1f286e429a15ac07f0276062c188831f2b46343c15a42f5831600cc16183bf259e2be417a43bf824e00cc2b8807f02761854161873906a206cc52d95a314b243bc501862d0476286215ac2b504ae286217ad6111ca5096e0c5807f04c2098c17a81db865a07720c5c13b04b6109c0ed86e50316442a0edc13b04b600cc093807f2b4615c488583bf09ea076c1758db90c5a08ec6b041db8066049c175813b04b6109c01982c32b46537c3e88869077e095c2b884f522160c4c72c87ab0c5a393c0ed8d82877f04ec12d910b0ae2568c01982c3084e049c5018a2b29be1f4443482eb0626296c3d5862d14aa28640edc6e103b50bd617a8a1884b7049c43184628477082c0e481c70171076e03f818b0dca096c30b8721027600cc10d89f9024e076c33b823b088e0efc2bc8857041e562a1dfc3a3077a3d5211dc1d5037a27e4a4d84450a92126490c92e72b7a08ec11e41db8276062c189807f024e1b9410d89f90066096c1df8481047a066c0c9809701260c3424d8459088e152426b892d03b5135e298857113f91166372807f0466116426b8507227a526c297449b80fe27e420f918f07d91206093820b00651166829874b22650efe105924483b704ec189807f043627e40ed844707da44220edc13b00fe27e409381db037a1e2403888e9038e24ea189c6e51d06195c22c825714b5076e37287390646076c1d9878914aa36cc12b8e4e84b700cc03f821b024e082c11f418b824e01fc1df818b065e04c636b813083170efc09d861504b6062c093807f062635846c28a1903621cdcb0682570fa6360c43f860f0c3a160c4a7859f0cfe1a9c32986590dfe35fc2908d80877f04ec0c58d872b4601fc10d8127246a00cc17cc20f25490bd612b8d82831704ec093807f0a7a062c17a85f91dee13d450142f582760bd42b88d2285eb04ec093807f0066) (q (ReplayFast.packedGroup 6 0x1c320fac1b5195a0214043864b02a226120cec0fd1959062e0c5922c817702ec9614149920a06aa05dc5230a3211bc0a48b15036a0524074816b017645ac49e822123dd02ee0b481b50a3202ec174810d071a0e941cb81d91faa00ca0c5c18b073e0e747cc418b9f1a43aa0a4c2e9017606d428c8149069a4b3c0ce816902d6062c086838d074a0e5c1f881d91faa1de20c5c18b0a46067407482e9017605241a68519259e06d493a811922d624f407e87290f0e531c15881f504ba1112158c5b3099a355212ed36f0d82155420e418b8a4606740aa816b02d203a417480bb02920d3428c92cf036a19dc6e0949b03161c241f8877904ba046449e80fd03ea111415885551fa90ac69678523129a19da12ec523259e19dc07482eb27d5067617480bb0a4614640a492cf022e4a7c07e8729065611140ce825d0cee045c1a6891b1b8214d415884850c1e07f42708f250496131c5a6425d90c61adc17c419da53e03f417481b50a4614642e392190e520cac22280ff25ce045c0a4834d20660674431885f04ba0bb20ced29f01fa32b40da85230a32171c05d82e9033a40cc94f80fd0e520cac22280ff25ce045c9678ea3071603fc2e3881b126e18ba1c5c2c30abe0f54a6b956107ce23a2195c38b10264a7c07e811705d206d429185190b8e05241a692cf0e520fac33b903304160caa1f5d2a1253d0e2e409929f01fa05241a68519259e246c3c3936108cd0ba60a4834d07160fac17582e910262b02174c38b0c920fac0da92cf0316113c94f82eb29360ba429185190b8e45ec81982c3083e1adc6e085350ec20ac430781fd027d113e967838b0c9205241a683eb10da0bac17481b50a4614642e380e902d64fac85c43eb87d60e2c9678649017606d429185190b8e05241a68117023205ac07e886d0f0e23b21f5d2cf0716062c32481490a3213ec69c8e171aee0fac1628cd487d7387418a86c9148606cc3998df906a233343eb8ef10f9a204c92b8e0487170ba405d8149069a146429184fb259e06d489783eb18ba03fc16b929f074a0e2c07180e911ba1324626824b14850fae1a6912f193a0e2c2648e1d1486335470b81b3063e1b321c5c2a11c46292c717831f03661ccc1a892f911c90ba60a4834d0a32148c27d92cf1c2a382c5208e0d03661b241748e1307162e4489786ad19a50e2e1a68c5d140d0ba60a48523148206cc9678e150c92062c6ba8d3727be334a05dc1b50a4614642e384fb259e02ec1748117253e0b0c07f838b0c920bac3338ba920661adc6e082b103f90e2e17480bb036a148c28c85c702924b3c33b9033231238547058a412872334a174c0bb029206d407180e902d60ba408683a511ba225a174c149069a148c967916b05d2192443690ba85d344bc33b8c9d215d02ee29192cf036a02ec0b4815505d21c243ae855d0aca37041d193551ab60e2c42783ea85d302ec0b5814908da0ba41a7909485d315b40b48519036a04341d281d9109e00ca05dc1b50a4614642e38149069a4b3c08b929f25ce03f4394819d245a17ec05d86b7206609761749197065502ee90c922d25ce045c1a6825d2066446c1958f330176092c898432b888a4e34698419da53e03f428c92cf162a1e1a0a4d2cf0a4614642a79387033a104408b82c3253e03fc0a480fd036a171c19586490f0e48b435b903312c6330a195c0fd0e52486412e90331ba6375488d86571985097633986610e1248b20a4cd9f1b4236ac6d18d2102920cac34288231abe21ec32495631b51067697181b5259e14642a7938701d205a429185e711de17bc08c80fd22d609740fa827d212a16cc0ce957284fb327484a425d836a4b3c28c854f270e03a40b485230bce23bc2f785c722d604640b5844f212a11b4a6b825d033a55cc3248778833b05ac23681690a3213ec4278b3923aa4a248f7907104fa0672227cd9f1b4236ac6d18d9b1b4e113c2f891428bdf046407e893d24ea17bc1c593470f0d17be3948d0b1b35179e07180e9036a04341d2809511ba148c0b4854f270e1464a4d81d9088a213c2f3454fa70e153a1c6c1b5021a038c07481550f960254325838c8b8f40bc973861488df06d44a7846e8a9f14644a9854f0202130ca2e84110d1e4e8a2a7c90d0586146429192cf036a570c2e3864903160bac4aa81a10c2a206c2f7890312c6131c6ef8a311bae34a45cb8d670cb6011c18c82630a9e11fc7bc49639baa372c6e68d6500e6349a4aad49b083e0bac32485190a4613ec96781b5253e0e9407180e902d205aca4188dd03b202545798dbd12aa4fac7c586b892ab1acc85c886d1ede011c7c749538a32148c96781b512a6570c324878701fa00f41d249538a32253e08081b5253e0e9407180e902aa00f404a879f0982159c9d1446f820212fc261868f08dd243608b852311de570ca4d92cf0316192428c81b501d205a40b5937b127a006499881f5088a2434360894da97217247c2490d80321e1c2e395c30aaa45941a98f8f10da0e7c481827d20d1240e66284c71985171e6d78d9b098e36c22aacb3907a20bcc2e486870d790bce4a9928083eb02a474e81f51dee1d1204cc9970132279a174cf250b8e34c2116c0bb05e60ba411642f3817651fc79280bb05e6155463c48ef836a478a116c2eb1e4902ee11680bb2a7e31da116c22d1a6120ae161901a845b) (ReplayFast.packedGroup 6 0x2940438f3f04d205dc29d8539087206e4719815702e10c9e28c812f037205c2146c0871dc63b2c14683751e7e050c1938b0486eb0a340438ee31d960dd479d838d078637dc7718b0501b633421e1c537078601e45858365160d0f0e29b8a4506ca29021c6c5370a2a2c2c6fd807914890dd61468ecb161a37f403c8a46851b021c7718ecb0a6e0a3405d8e1f1bfa14747078f3b06cb11fc79b84e30a9e3d32146cf3f010e3b2c29b828d037205c40978dfb064f0fbc7a6428d810e14dc2078e1e84d313ec29b85391d1639a4097843b02e23a3c53d81b704ae37620f4c3c50fde502a081c4890951021e0528ecb010e040c0b2cf3f02ca3b2a081cecb1d5e07a479680270a76040c7a641e9880250440108499248208c437e9543034605aca3f8e9082cb3d341f78032814314ec29b8cf319e227b466f807915a214647a683ef1e7d021e7938eaf0042009c01b803b0fce1d64051804d03ee4ada02ac7db090100ee29d8539254d00867a9802125e600840b28f530a6e3b2c7a68f3f0dce00ec796806300aa2104043405582ca3b2c7a98f4d00423cfc01d8f2d00c61b9c29b8055010f144c09e95fc80ab0594765884710ee327c7a9873d014a3d340108f3f00763cb43738eaf0a7614dc77180551e4e10042518e611cbe13f473240558a7614e401b919f06ea0dec7a383950afe154c4518453051a1a6c5588f1880770f8c1e140219ea63cec0438ee3091600ec0108f4d03d200bc115822f01123bfc78e805500c6018413487f91e161e6c050406180c6018423b4087807649e40f4403b83d200ec64f8ee280773d4c1c68f3726ee205443a8f4d157e3c7411781e880433cec7a98f4d0aee07a429b816902da3b8c78e848b0dd20a3c01d8f370042116a01dcf5303d205b478e81691dc63d34147813d04563bfc1938f0b010e02140ac8163014a224c0678f2d00460f2c01d864b0fe23bcc79387df0aa907a6765816582ca02920d1c0c51eb9059624384711ea63d342bb84690a6e14e479681e91e6e0d9431c9377103a205c3a3879b0fbe068c22184011e4e1554779816523aa25d47458eff2762176c7b0855b046615fc2c081ef041a3d1a0b2c4871e5a068c2348f531e9a07a479b844308023c9c201840508e24ddc40c884308fa3cfc40b87df0a7213ac0b2851b079e39e20b2cf3726ee2064421847d1e7e14e40b2851d099e14467238b3100f229ea267cf271e6e4ddc40b87df079f4ec496685551de614e433a835f1e8e4fe475741659e6e4ddc40b87df1e4e155477987470c720d942bb85391c7e14cc4b08e791d0a4ec437485ed1e3a156c11481650afe09042c141a39ea63d3423881e91e6e4ddc40c884308fa3cfc2438f2d079e13f40d143cf88e2121c796853b0a6e14e41e78e771226397a1e7cf4d08e23d4c0f48f3726ee121c7968819108611f479f83cf0a8a14ec29b85390a4614842678e8d1cce2cbc2f8843d0b8d133ea2e84010c790f3e29d8537099e145471a8e4504b31004a2e41a38a7614e428a8519099e0f3c21e81a304b201e459443cf963a01e452f41a389d2100c2009093079e068c0e59136899f14ec29c8e3b122638c20f4c4871e5a11c47a68f530a7207a479f86e707de1444422886511423bfc24291d509fa390c22f8e4a890b121471f44b98a7639a422f8e6083d3121c79684690a6e138c0f484431c3e100479d84271e4d07a62438f2d1d923bfc02b8f4d0bb6138c59c81d908e23d4c2bb84690a8a17e479d865f27463b8c01584b9080210f479384cf1e8e43547908f0b03d23bca25cc83d0e9612e40d545c780f22a12243cf4d07ce00ca242c5370a72391c22f8e4c88e3121c79f84791e9a3d4c1c685c7018a1764796939f090a11c43238cda8bb311e429d85d907ce0f1c3ee88611eba480c78e45c79e76122c77145558a7614e4a74454f87ce3cb2243cf53090e3cea267c539073a1a7c2678372895314ec29c839f105911a62348f4c88fb0fbc28844699ea60e5429d853909520ec479d8eaf1e4e00dc1ba87e30fc220c43f983c71e5a13cc23c848b08fa121c2348ee31e6e3cfc81792590ad6158421b44f38a721342254cf471d5e3d4c1ca82070a723cec34f84d3208220ca242c40108d254649cf44779dfe0f2c796446f9e76109e1cf8eae872f0ea479d438da6ba3cda1c5ca6d084d0d6601381028657487c66d81bd24be1a64a4d42e98d9635a2158c05b224509ae2548cc319620c5468140bba92a02ec1588410817709ac961816b25ce4b0c29192cf017654fc135816b05d20cac0da861520650cae05d826b258654fc291833307f602ec158929f01fa32b48428519022e1044135832d259e0cac1c5821106b10e2e07e84390db25814a0f920d09010d661de80ba86570ac405d838d022d0ac613581b502d61522135c0bb259e06d419581c7071603ac0718c9f235e4b0c0aa83970032113c118835923c658a464f81c7245254fc135814923aa0ac4769825d0ef2325c8b2444f821a0fc64448230872f02ec19581c707164b0c0aa81b5125e24f4325838d84220ee21c5c1b524da2612195c0bb2c5206d4279832b01fa0434656932a86574b0c05d81b50e1a038c0748c9f02aa4a041dc87a104610be6427835507ce11f487942e988ee19da158c6771b821d0417a95a48293237410e814884bb0d4c0194221a596))) (q (ReplayFast.packedGroup 6 0xa6212cd19d065e486a099c6fd0c8a09e49e6813283e7172c9fe41e9865e19140259620800b00140f84133803a0f7477a855f026507060088019127906363258f3482d32bbc382400b80161e020b0c00b0f050506005818c81c3002c44e406180162142029c6f90901012e070833900a6012c95b88ca809703840e381b50672014c8eb8161119603ac0718c9f028208c48ea900511e21bdc02581550d9e0184945934c82c30384022821281c3014c0b085270afa05a40708169038e082c0198053259e190c32286650b92001c02c8743038225e442988dd1a8905a6029857d02c21bdc29380450672481c8f993eb2646004c118816f03d205a433c939b269a17241988acc83d3159c025827b074d05a63a8942682c3014c0b0857d0416508c991896482c30ce402294370c5e481c967962b067250dc11f82430456458a037c5272699018607480e301d6011419c8053046215f495b8141066201844978905044e025c3e5943703d5018611881b50032113c10e94012aed014e03080530672071c903806f09f2539a037c339008a0194903806f182234c40298ab50ef61aec8a886590e0e00cc1188ebf06a901be0da806f00c20ce40e3836926b607aa0a4c979006501be28f805300c206d40e3816102d20554071893d03d623740a48619088201ba0b0c06100a6071c0b094e6833b4a3c9374161a642014e19c816100a656da0b0c3390e0e05840ce87a282c30684029929e81bb2324177405386721c1c0aa816100a600c40228231240e038c08680dd02ff1e840bbc18b077203ca0b2c15f10a9055e33a81f2820744fc776406186720114032920700c2119c06ec0e901c6237419c8fad02fe03f44994061836a0ce4383923d02de4cac1d2405382ce238a015c66b228100863d1852e80173cec0058f271d5e00ac7a3858f00c2014c0698021022e1adc55840a583764aa2015c05300c20294069802b00420ea4017822f0afa040c06e8ac51e590186010857d072a014c05293431e6e034c015810300c20374796840123ce138c79f8489097200bc11784af0111040e010805326863cdc32185390fea20c426884d308f2040a06ec3cb01ba3bfa081c69b0cf10376115802a80a7055c771403b8082006c016815102ba1e7a005ceaf00563cec01d8f47073a0dcc3f087f300c2002c8d98ee30fce1d6401b820701b9002e79d803b1e8e0e74010800b1e6e190c1b6802b1e7e0ee475781031dc6125c927915b018a43542fa8f490202497c02984c30c3e0dc450e403b80763d320abcc9f005500ee052803b08f23cec2548eae807711bc0108579001600ac0ab8f371d5e190c01d87e10fe6059479f88c51e5a0f2c77f82f50cf105960158f3b00163cdc019810307c63b8c7968a0b0042190c2bc915b09da135c33c415788de00842bc800b005614e479b8f3b1d5e00dc01d87e70fc61f843ac88310fe601840ab81651dc6256c0fb84d30d3649da0b2c0c5123246da0abc46f1d5e00ec3f38759006e002c79b81571de63abc01080a912da07ec4ad8ee282af112c222802b045e48249c680f280173cec0158021001611ec23f8ee301563cfa005c5390016205c417842709a1002e29d85370a72115c22a800b0aa60dec3f18831084e13ca0a1c68b06550506a53864522de15f495b80311f0a492c9cd82e103ca4f0a015c02b02c9028637c859280573d34765802b0142050475780210afa02941ca83971e8e218c31581431e4e0e7c79d41438802163c3ed84d70ba5050629d81411e59028601580a1014a0e54222414186b23aba050c0a500560e5476580210a76112c050814308f2126428a84931dc6050479b92fd10321fcc1e382591e59050e0158ecb0042050c28b81770a9e055c31b86430c8a117478541778a2e029479d80210802100c2748f2710ae0e747a341579f0a00820a1c0a51e7600ac76580210a6e14c437b8141122603642a784811c7a1a2c2668e50828314dc29c8b2f1c8a01e453c40a1814a0e54043c0bb089500ae7a68ecb010e3b8c14680a502ae02840a08143087605dc79d802b0a6e07a428e85271d3217c474a41e99d96021c771828d014a055c0508141028610ec0bb802b0a9e14dc0f48e7d1d02147ca8d41e99d96021c771828d014a055c050814102ee00ac010836508fe14a479b86fd09de1612015c13d005614dc726851d1c7e11fc79b81e909c63cb20bbc157051a050c1be80a502823b2c04380a11dc63cfc77c8f3b097e12247a683ef0909050e0a08ecb010e0294146815701423b8c29d8e370a7614dc7358f4d07de153c79f84e30a3a3cdc730847f1e7505067658087014a0a340ab80a10a7614dcb14843f259e3d341938e6d1c6a17c473740a19dc614ec29b81772c5210fc0a08b131c6a050c79f85151c62036c05041418a7614dc0a08b21164a3d341f785f11e7e145c5934141804214ec0a1814100f23cfc78e8a670dfa16b45354177804214ec29b81771cd62c8c0a181411e7e3c7437e85331e76117c9a18f3682ef00cc010853702ee2ccc7a683ef0a9e3cfc20183cd09d215f43494177887600840a1814100f23cfc78e8a8b0dfa16b45474157851a0294765853902ae144429d853908722c7c719807914c1055e14680a50a7614dc29c815702ee10e428c8e6682ef14dc29c8e8b1cd2147c21d8e471d2616b47474157851a) (q (ReplayFast.packedGroup 6 0x2f045ef85f1291e3c421c6cbe5285a070e6368be5038602ec55641c3938612945f68bc12b02183c1c68093012e06845f292df03850e3697f8241071a2e32252cbc1027a2e7c4e18be5291e12942548bcb011e12bc28b83f317bd12be92f8be48953270c5f2843d23722d52252c9c317ca10944098bca89273eb433494ae83872f4c2498aad012600cca47850d0dca0a8433b90ab01b644840e18fe4892702ec5f2448ba37e03dc22541f983f22cd2244c401088611843ed85450c961b4a243c5f111b112164f48557145111f67ca8f1f1f3911ee23d847c88ff11fc82d890b054111fe6058bf30592310a23ecd2f19960b246f7447b8ca2158a23bc1b10366264223ac5e10bca13d2239c9af16fe095c5c54397872e4232238ca11031511be508817688d32c6c48e445fa5ba062a22ec21b01e5116eae587c688af16c4a254455809614d2229c6890d7d113e2db85988883183c305860d29b2576221bc57b0a7a173a215d17329da28421f4c3e90065109e18e8d8e856b0ad423a441baa0e032211bc42b046e38e42148a58880b183c306950687533e3c15883a9109d07c62b3856103e24ed21f7c72f29f21bba00fc6cb25de007a1f1cf090ed90f6e2bc836482bb0314321815c879f15ec2c783648797292c71582571b510f1e33b90ab202d0f161458289202d0e96a4d9158808301041dc4397872e425202ac43900a90e5e1ca93f7298d0d2e22383d282bf054c0af81aa85f715942af8364802f0e5c68c83a505f6341c44c868b13121afc2c78c1d0eaa005a17dc3971a32012c56b83a513ee06cc1d58ca5078e073c1a593bd078a1ee43db861913f21f0c3e788f9042a32dc575812305f60d421a5c1e325ee332c1d58ca5079627e410f82cd05420e5c68c80170696170c20343cb8756329468891bf19960b340d482a0878f01640e38905252634421e2c9f719ea129466c8c7108520dbc222909e8757077c9f892bb05721c8410d83aa8787203c37086048757090c3d79306874b0bac2e58ed324ea23843358930872f344405d81a915ae27dc673809b0c324bfc4fc8cb7071b085465c438b8a7a0d921bdc04b0a510dd68ff8bda86e72f9c2848bce86e33c3c5d643698a7a164c1dc43658ba6218c2e642dd8daa0b661ed88f0857b0af40188116857b218c93f42af8c1e4a9443185af0b760abc16c8d4d06ca1a3477685250d7a179495f923512ba0af216cd2a50b5e218c30784f506d23fbc16e94bd0bca0b621b4d2a50c1e13d435a85250e760abc8dc802110c60da47ab85e5127e4a043854369a54a183c27a82af237217148e182d90bca27e484142d9a54a16bc2dd860f09ea25449ed91b90b8a1e9416c42afa54a16ec2e285af10c6183c1b482c327b61cec35a86b709ea14944a88371297a179449f87a50bf231c407b837312de0aba1b9c33b091e4a04819846d0ccd0dc61718369a54a16ec30783650d1a040c77686bd0c8219ea1b2d2a50b7616bc431860f297a1d6c454821f25190d760c993be86b3016486e4331a82e00ca195c6b300a61994335892683df07bc0fe430b847e08a465342f58dee120213bc43b233107d69b4922283530baca4d84452a9e172c94986d90771053e0a7858f086d06361c59155137d05760188f85009603ba0a8c57915d903561948277152253d431680d4827f0dbc3f483aa816b11e43a7903280430084431922f05d600865d8862f29722ec4317860d2b5e18249e48957254a008420f82c302a246d46f3900103fa3fdc35c8181077203c40c58aa1174e2d7c5d98ba30646036c7ee90030afa02d4079832906ba04fa0a8cbb100420ee45d880bb01e102b6346944081570694019404183ea514446a83b1004208ac017822f01124f245ff805d00be4afc185802b015a07342b08279007703dc57a402b84162842010c021005a00ac21d803b236a022479a805d00be126c6df403b805610ec1d8802102ba05440c6864b1b7e0434952861c8057008401588630c5601046f3802b004216bc0ae81510eba193c20485708057008401586b90d7e02ac6f392c301e100ae3449531007646d2010c02b00420ec4963862e8043255c0158021238610f4b2a402192ae00ac0d4844301e24f5c20485bb00821adc39d84f50946127c4a88c830041010605482f500861c6439f402b8056514400d8cac8057010401585af0b760ec431593f72a6212044a8861b243d00ae020832b06b210ec79a941300563704208839286570104198862f0876010479a9413005637041c9843f06561c6c90f907324324c221acc04106632674317404180824a7c8da432b8e9a2ae2193d12307523e6a17ac5bb10c602a435e86272a4d0bbe07982ef099658da177cdd914f6092c63f42afa7b64a7a14cc26320f10a367bb8ac920e109a68078f6d073e401a12dc05315c109668c3967c83d3341412895d68267086c55a412184d2191419782750df204847768c04824319141978279003609d490d919d026604842bc89a48243191419782750266048433c4133865e07a432282590cd61be412d8eed12721bf437a813311e1096612c825b865e501212cc25900a60abc197825a84b30964322828d04d219e2146c1e900961914a7086fd0df215e4338847323220cbc3228279003a006c98983910316222c6b98a3d1bf22c146688dfb083637da134c32f294e) (ReplayFast.packedGroup 6 0x3e2c2bd8ab11762004c00a891f07163ec42c682310dae4cdc302830b05310ad635a852485334f4417641519f16004c00888630af21adc8bb932f0c6246e40a88507000a58043228b6d20b90a4e0d580c9238d09fe11e938b047d097e12f80112b1907e6a5d81f883cf106c15a41b7835e01e42434173a16e0f7c860412f82e6012c0b9812f01760dca097c4fb03ce3ac40b981e709f60dd409781b700da1c4a0f3c17304fe079c9c7864904fb01b41f541e784fe079c149827d04fe0dd414c8e5717361ccc19e89bf0366070c6f288710f9e0184341868116f2345c5eb42998bfa1c5413f827d1cae2da40b9837503ce2e6c4df81b30526070c6f288710fa621fc1258e2916a2167c7948bff171211949c990c511710a4e157818c83cf079c5cd427f817605ca13ec17301762f9a0b9c27d02e22cdc0b98aaf0a061e24553417384fa05c4287850502e62f8213ec17109562a942878bd482e705c43c48b3682e305c46068173286209f41878b9b250a1b542858bcf09f612e40e18de50e6e0d443e9887f03ce262c37f84810ca619c433f86a70b3e0d120f3c1e7137d09f60b884fb083250c20f3c25717c505fe16d91be82e72aa40b8c4fb24bd056e12b8a9e82af01b446540e7855607f2028c06d036a039c028412980da4a7a028c06d036a02ec0ba830f0572373c0948cc902ae20fc3e4815b0c9235ac0b88de1081e13ec28f8ded0cb601420b8d1c926fa09849458d2c82b704a40368dc9017637ac0ab8835111a33240ba830f09f6056c6f6923b0d960c520adc33902e9055e05d81730176332409482b91b9e01b40da865b02ae13ec0ad86491ad605fc6f0805180a205c482482b9017636d43248dcf1992196c0948175061e01b40da8dd9275635ac6648d2d280a098cae38fc10f72003c94b41718176332403685eb1a5a0b1c48d8b9a80a302ec6da8649199201b40da901702e209fc83c93ab243609cc40d8275003a159c2b5856100a20f640f38d5282ff223caa58dd9089a4af20b8c06d017619246b58cc902520ae46e785eb1a5a098c83c91bd0f69056e05d8cc9025205d403681b51bd60cb40bf8d6a82af09f4094c0bb0572373c0ba830f00da06d4664804b1bda196c0ab8171081e04a40968de109fe0ba46b5815b05260b8c6f58e41112a1f34aa5844d09050a4e14c8cc882b737b4161867705c60a4c69641578176012c15c8175036a056c1a186771b823e9417182eb1736055c0fe42939bc241cc1494343817633240258ded02ea0d0c17582df1bd634b43168314868701b4ae880bb0572373c664804b1bda196c0368d2d05da19246b5826323ee41e214ccd2d2b920a6215cc04b05710c561968d6a857302ec6f688b91bc20704161817500da06d41968d6b19920c546f593ab057234b218ac0bb02ea0cb46b58cc900da18b4ae88d2c857701b484242b980e64aa46ec4293a57a01cc6ec427d80da37220e0c06d022d05fe31692c91a5905d603695b682e7012c6f6416b80da05ca0b3c50f29be0c8499c4155991e3e5a0a9c06d1bcd03ae56f81c081d31a940e140e3936207444e640b38166419c147907881670a0c506409580da485a043c44307d101b6043806d01c603ac07480bb036a4a040e68c9f256e15742af80b32036054c04a80ff0e8a040436081fd0cde1bb484a41538066021c03691130166054c15c901b256e327c94090970d821bb20a9c0b301d201b40e6855d01c606d43a28921035604ac49e40b3806606d407480e3010e327c03681cd0abe043404a888b22ce02cc24d409582d61f2c11888dd0525021e03680e301d206d4096832d010e47e408680952502327c0b34095865a4cf2043c32d025a038c07481b511ba099444d90b10db62df2036c15302aa03a40da80e3010e043404a80eb27f601b417287cb11ba059e0bf823082cb0e8c0794153812a06d464f8175046204bc8ea88f0812b038c074808702ca23740a982e500da06d404a8067125e192c0bb409582d6059c4784087a036021c036809501d2038ca5c81ea812b021c324806d036a101c22994a72516025410941c199960c5465b4095a422160a043c09500da06d48f183b9010d037692886a3058a0b4c6ae4095836a478c0368c5d0426038c074928f282a18640f54087810e03ac05d872b18ba09f2043c06d036a084c1ca91e308bd01b61a1808701c603a405d81b50382025406e893d07a627e430c806d05750f4e431962a81bb021c086820f01b9070643180bb088e021c0da91fd0382478c1e940dd81c603a404a80dc810f038c1f8808509a606d407484e9012a251446e8087127a15b417280f287e303a40da84d109d213ac0da81a107e113a6275808709a603a424d81b5127a0d5c0e084e9216203cc1af805889d7059c0b5808707d113a62b8875d0ad9021e431808689a704ac07481b509a33e2c49e41378e4a04da1c6c5610719133e36f917887430e8489541c580220712250c4250941130e2178770820b1a3c08244b98cda23d20d1c495034509c62bd827082bb125c0ae4305a74e04b43268304826f04dc3c944a18a0a1282257c3950e5112a641293fc894b43d44eb438d8ad61914a004307860e2eb20c8c19103421d7a0e1c38d17da2f940e180bb01ee270c5568be9035e1cc41508323094a2f4c4539381171912963988be501762ab44e181af0f12))))) (q (q (q (ReplayFast.packedGroup 6 0x188c103801e8073028c1f24027a06200d42ed8057042a009c05181fb00723aec11a90e50f3226a460e8757072a01321d3c48f01722a1a13cc279183e3f1413c8d6c872718ac201844487172c3c4cc825715e10df610d934e86ef008c444906280ff01fc2734375829e045a1b3c58f06fa0d921aec92900c624aa192c94309b507c64a08704829f1adc108896f06ba08841b3814f03e2483c37e800c83e30d9c2bc82110d6e0d7417680ff27d600540a788b512de4b9c008856b03e200ec307884c829f0d9c10886b706ba0bb407f93eb0022053c2b586450b92183c0f8414f8af225bc35b8ae106ce08441ae82ed0cf20dd4192814e86eb1adc2bc867906ce247c4b78ae1042248641ae82ed04424fac00a885908b21b54962848124ca0acc91a818c86cf25bc10892e70d6e0d742bc91e119760e9a1aec96f04224b9c35b80a501ee0ddc0dd8727103e32ec9568fc32812510c39c4049953e091c4cb40459c0e01142e585c508cd011670380f3054e119c024866d0089012670380f3054e119c18a835d0a7e113c02486112bfe15b21aece07054e011423340498a7e113c3088444808b172c70380f313120114431891b24ea0124902884b09be12ba0b4c44702d10a9e1ae8863054e46e4508856c86bb0a9c431839506ea0e2c390860d0c160f6c8d080a90ada16a41b3833506b90e2e153863086eb0a9c31882a710c651fc307949b03190dce4a484d686bb486c57a42a7872a040c153886322190a9e1ca810305f6218c01d927f0af60cd400a927707161c7c82e41038c56218c08182af0e76050e92180a8828306f40ea408d811a51fc0a0408d9d0e050467f81431d12023467b8d8b0c5a3a040bf8d4e811b023400f8a73048e08b20a1cc0d02830fec046c08d25ee3742046c08d045a092c539408d811a0dcc6c98d4f058a33fa046c34d14e6050c73d835d1d0e1a041c987d30f763a040a0808d054e08b20a0c35d1d0e0e4c3e987bb0fae050c73d833d14e60dd459681af2452353c07c936b0282098409181251b1639fc9a783c38452187a1aec3751d0206f4175891b24ea212a0a1c375165a0d7417592bd0d1611341cd8e8912e23a0473f954f02850e6e17594790b960c521aec35d037a3a021aece812552034c74383930fae1df41ba8b2d14e60e6c744925f262a13ec73f835d00650e6e67f8375165a0c8437292a901a63a1c1c987d30f62114414d43938e6e0dd4596959119fd0dd605d8e8086e73a1c1698cfe854f29cc0c4808f06e6398c6a785b3054d059e03c816686e70234047822d2b06398a1aec125028d0d168788f2b20610d0e029833a85ff0bfc8de4237898608da19cc6e5078d0c561758899257a012c4c494790c8619ac22789391dde481408b430b865e2202181c32f24990b5e16b958319390256196809485d3066c99d404180820ef214cc57d264505a61f6816882a3192c209839281b30544312401f803e2aac05d8be2803f03645ec82e903861a0414c8bd1099227040d78b6b0cb22f8c00f8b9d063a0b4c77542e997c60ba400f8b9d1162532a174d25f01b22f6414c8bd105d242542638baf06062daa174d25f09f6007c5ce81bd01b22f6414c8bd113820b8c5b58b7b01f20c0c5d784c705d22fac98a8bbf17ba01e4092839b2bcd0ba618e80db29be196c17487d28607007c5ce831d05322f4406d84fb138258a45e48bbf094201e45ee814d0a2e1ddc5f587d129bd036614c8bd117c606f400f8b9d01b22fac19091e30586537c5b587d301b6196c174c7b1053503665f181bd05322f444e0931529362efc5ee841f00f2036417481c3099a2ebcb148bc9011e0fca174cbe3037a4c545ee8bbf003e0a645e889c1257a2dac06d84a11792150c23340d993822f8c0de8bbf00f24c545ee813d03aa526c92f829917a20ba495e868b11321a5c7f38b6b0782036c5e48fb701b21fda174cbe3037a4c545ee812513822efc03c925f09f6007c5ce81c316d60b1e39b82d32bcd0ae615c835d25fd0ae6309936f0c2e060214ccbe3053202ec5378aab003e0ae43c48bdc857327045df8b9d17d60c8409e812508ce4f4c3ba87c1106a23ac5e4809b0c3227e497f821525f5007e90489c1035e0c3c19a832917d62dac5c5947f038618b45bd82db01fe497c93584fb01a6007a14cc12f177d09669308259228909e68ae8c2d0496288a135c031044701b40cb41699f4600ca0a8c273080a206a01dc03b2a7e003201dc03b05f6218c2bd800d1f62482482e403b90c63aac7c58bb11562005429e90f704f10036006815110c63e2c2fb8bb10022004c00a803b0b8a08c40b488af087603348c091c511e105a611885c510c645dc07b82ed15ea05a422b8223268905a62b5826d044d00ee7c580130022218c5d8800d007608c423a8227056a18ac3068eef0ada08c411380f708b900ee0068ab10b1a0bec7c5801310c62ec42fb857b04620e2c1138303007500360a888630c1e0abc00682fb1f1615ec5588bb1002a3ec41c5858d0462329c1e1905c801b46e421d816914ca183c0a88863001a25bc5d88231043e086c8c084570bf240cc07b826b100e00ca0b4c1510c1e0abc3784151853205a44a092210b7a218c006896f1f162ec40088015046222d40a8862b08761204019918124163e3c7da88071182540c14181fb16d10a6681188631d56) (q (ReplayFast.packedGroup 6 0x1ec41484145949200c444b80c701864dec58788dd255d022e018834d20fe292456088970116030c46e81eb0e4205149bd80cb255e0c741c5414585c210ca045c34d1582225c04581df0f4d022e1a68a49112e41fc13980cb050e34f4131808b02460512139c30f062207746bd408b869a2b04175834d20fe34f41629055011605160368b0e81170d3452480cb050e41fc69e82c501a606cc5608897027a0cec04582731c36571c46887bd013e0512139c31506d62622045c031069a41fc524804b07160c74065828704c6048c16281b3112e022c0d0809b012e237446880c50982386a063c26104ae1aac69e95c5069a0f2c44b907f237a0c74ac880cb0fa60a1c13a82730f76048cae385670ad6158400d80c705ae386c1c784c4846f0b7c1d540cb869a2b0412b81b3112e086c60e82370716032c8518d3d06ba388409c837d0e3a41fc8de82611c5a0b1439983510fa61eec9b5840d1c350d761a682370716032c56082570366225c092835d03ba0cbc83f8e2d0e661b2493d8e1105d60ae21aec34d046e0e2c09282571582225c10d80cb214634f46748e09011e30740d9826120fe0b141a7c8d1068b226470d423784ae225c6748e09065a099479482250dbe0f747108033088a08dc86340cb84ae3364ae2834d0796225c10d8c1d1582095c16995910fa61f443dd8869068a4aec69e834f1c5a1b5c197830b01961c021a7c2d30cae1eac710837d04c243549b58e1a868b0d34560823b112d0be616d82df1581002e3dd800a85af4e344fc81cf042a56a4256426785d6099a143cd5f04ae35ea133c04b25ee08e40798267038e082c02c8109271a0224222833084cf00cc11c92f701e6099c16b804b038e0a1ca28822f0a0207aa143c287212d0b5e1d58c9c84cf00cc97b823901e6099c16b8c9d088a4aec115922484cf08e497b8033009603cc133828728a246d40e381eb00461864222835c850f24ac8b284450896122428b936084cf425ca28914b022d08e697b80f310c64a92102ca01149627a450b862d149907fe20f83a483f7157c0e6415f8356057cac782c082cb159c2c89492823f3d2c1fd40ab8a5e474405541058bd2069436e852e817b0f541eb855f299d02e61ca84890315020eb048df2807300e40c54057922e0be43624039a44616fa013d24b061100960368b3a8023015c08f8f60800700948dc80b90106161c05c91070106009400180110b1e170401393a9271a27e430c821f047208a4348895f221202f485b40278022000c05c802500722d4c013803118520164084810512fd009e0418f910022045c01380a520d500e605c8003070a010c01c40b98006020c01280110b1e15ec2e882af06c902c601891948107004404182112121020e00882c3041a000c00880250b1e4e3402c81091e5e071c2b780b929ca00e40828c1d14c608ac11490ad029100e6012810900b2000c008858f118608ac1984037942202c2012c0111f2200948488211004e1362012c003002215ec2c782c3004a284405491350b9d00960088f910406441c1069031006a009401b90b7045e08a47ec91ed208e028c47e8eba804b0044106903110c63e4455a8f1b045e08a47ec9047014653da008c6350c4600e40089105004a020c0a4820b06b1020e0088003220a00e47ec81fb01060e5460e8025045205920fdd1050ae6441a041c02503ee08cc04181650452441c82383c70f59059684890b7069e00dc25340398456441400180110c46009401c91070ae608cc60e83950107082c7c8878b206100e63119091045e42dc1ab834f006e332a008c623002200e41728082816f51341b1879c810701347c880a31fb208bc78d404da37e2a2a01cc0110c46441c8828ab5009a42dc11782291fb2411c01c90911f22028c51b82d322a257740b2403984163e4401c9030809b004455a9105220e15cc31180372122082c7c89031009a402c01480830456411c1b185db046a2184620831f0be5020e7c89105220e15cc3118fd901460e8c8d8404d9f22188c8828c9f01063f648f6910901460e8ca19403785160a248848083201500460018a1103fa188c00f40038022000c88286350c46009600f82071f21000e0018011004a119c89a8c0d15224ab4a7a8c030cae4422012c00321ca440407b8f91073e0ed407940118022084401291bf1f220ed42b688d51fb2028c523402580060ed43ca4011a20a3e440fb90e5220e07fc1d08fd910ba327c3ab83d32015000e1198205220e000c108820b220a3b443118f91206215cc3c540039f22000c88286350099000e8728037040a0d8493f8bb112de053c00880251fb2402c88480a3004e26ac45681fb2062097c1af906d04ce02dc3d487490ec6015c82382292a0222940014027829e44244b7900b17623f648838287051e41b485b825f0452009c8234205a1220d141028fd91f22080c05195471da20edc4d94205a12208bc0178c9f216e0d5c805834f05122d74102927f22090d169d2823321ca07dc1ed820d206204247c8803528f61e443c787570f2e0f7c11591df06890f7e7ec91ed287d0f6e84890e507b60f7c115822f007e188c95d8357123611ea1efcfd9220a43947c881ff220d0f6e88281f7193e020c7ec86a1221215d47c891ed01461e32133c29d0556099c83643d3a1ca3e4401b856d12b50f1e0518f90809b) (ReplayFast.packedGroup 6 0x2a5418787d902fa28ecb0681b1151e02ec4d3417d951e284c05d89a70f921efc3bf81d7152a0c3c4fd8329144e098c9be8f39151205f43c48eb114ee13ecaba41d7952a0b244fd41d58cca19ac37e82d1064a12a4a98818a80eb569432583b8801308bc03a802f0456012c00440758532012c017822b04160724044806300ea012c0a7822f0282075a03ac04b03aa00140a0814f034e0c4403a41a78896069c0014075829e01d41dc43118c224f2a0ebc1d70e3217a467141d7800a0bd446981d7071205a20eac22f25360c440258de703aa0bb444c866b0cca4b9c8b994f283ab012c0ea81931a890c4e1d1800a8197062c065431180965144a4b837903be0a62185cae5146a37a2079c3bb01e6002a17cc279207a2ad48a8862d10010bde03680f707d50bc60c5800a819b033429942e181ee52b20edc56d03b50b5e4c6824f152d0b4e1ca8371085a10842178813136d0b464a18fac8573590c62042a9803e2d845b789ab153206dc5ad4287857a3b0a13ac43d015246a4a634273a76613da056c6bf24464a9405641f18172213a002c00510c62ec2002c275000a09cc01f862f1416182c2d58507009646d45ff958903e2555c29581c9038e09ec32192aa84eb14b43174273845e08ac3178fad0afa01ea078c0f70319001631a80f103e215147508021009646d4139852128a24a945ff800501524fec11042739ae20d1a133c2d105a6070a0f8c22f286e18bc1398267045e1c1c38281f10af225248a94273845e1c1ca1b814f0c5d099e117943724b5097e02d8fae84730af435f42378caa1a042648eea80df1c140378700843359bc005421591e6083e2218002840b171400541dd90c60c4a0edc3b50015065e9a6887c831f082c12f41158d96419207cc2c32b323272079c39908c63e7c1ce8fa681970ee4005408b8c8a1994a61401d803a006c08a400b801603dc005823901e6183c045862f018f0abc755803b156215ec11482188117002c079860f00c30af4317400b80c2032c6d2800b0196063c83f83cb00c203cc05d838b011633a4a50408b817632746908d5f11ee098c09182d72941002e0658ac105d6032c0308051019601840638d5f03b6073c0c78d21160628a4079838b035e048c045800b04c632f2045c0cb158203e40308a290716031c6af80f303b6078c10a821f039223fc0458daa81f3032c560820d03b5002e60e89f9113236746d0808f0d0a03e400582a8818f032c56080f303b607840f1821b018e083c2e1936904ca0ae408b8031032e180c9c240c7818e018406580f3158233a46ce85ff043630740ed81e1031e3484581907f040a19240e3889905720e2c3018da11c22036c38e86851b561cc49248da306fa065c0ee420581960bac56041dd888a40620edc0cb01e601849c68da5019606a4560418f81962b0411b80f282ff086c7a8826481974bdc065818f02fe2eb20c7d47f25ee032c06389b3049e2d1467b8c0d0919032e063947f05e209540658cf7181a0812065c2f9018e09548df8a46818f01846d392f7175e51fc17885d519ee07f46bd80c7019638b40c791bf1c49063e7158cd90c5a0b6c69e40cb9c0e0cd41ad82310326090401787230a59031e0308da7018e303471640c7949201846d392f7175e0bc467b8d7b042a3cf4587808b997200ca030c34d1582225c83f80610116032c063821b183a428c5008485031e293418f93e50fa61f5c3dd877d0c920bac15c88990716384452185d726d629140a2c26106f9031e04580cb149201841a6907f1582225c50b8311018e30748518a01090a58443e987bb2b8e226452140c78116285c1a68215028a280424280c7019706c452380bb1331031e1a6907f04c60c440458a4903b6584452687cf00961f0474b838a811701841a6907f1582225c0d982570116031c14380cb042a364c1a68ac11a7a076c1398e2c83b7098c162831105ee4f92065c34d20fe031c1438257036601845608897183a27e48518e091a7a023c16280cb161e012c71693df0689032e69e826302460d3a063c25700c20d3483f8ac1112e086c06590a303b501861a68897158208dc030825703660d3483f83cb05a62b040fb8897046634f40ee82870622098c316960d1c5a1f4c3e7804b04ce1eec3e0838b27aa571c74b80c72952085460e905883bb018412b834d20fe225c06581db831e0c7c7164061869a41fc1e582d32b8a225c0a28275031e293418f806103b60df41c58a450362564409286c924f601f2030c34d112e2b0413a823b069a0f2c0a2907f112e0b4c13a818f149a33a40308a4903ba4f3c196838b014f029c01941dd87c619147c193c524d611220c7c71d065e1b5c0c7819b03ba543c3804275869a05140308ac1040a09ce1338116828b0d34560889705f20eaa030c03101a60d34560889720fe32740a2827504ae1b0c38d8a0103d6030c170834d07961a0c12b95c5112e0cf4ac887d30f9e1ec403082730bfe285c6748a3e84eb57141a683cb0062034c44b907f193a051412b8a0104ea0984061937b11ba086c132823d0716073cac893dd095909d6500834d193a41fc44b827505c3266402581db040909d6ae2834d0796225c0d895910fa61ec41398a1706fa0c2c5229699149909ce18e8336828b0d3464e907f0796034c44b8a491a7a06cc0a282730196583414387d304c6))) (q (ReplayFast.packedGroup 6 0x7c19982d68207022c07b80d501d702ec0c640d5952e2a7c125898c8117022c07b818d020603540458013038629bc08f86572a7e45d408b925f001603aca4284cb2235040e045813d0026070c792865901b606344098129065e040c019812302e254fc0198f250026070c00582a7099a124427088210efe051a094cf250026047c19c81bd00621f1a06ac08b027a004c06a8129023e04dc79280db067200c408782950f8d04de00981c301aa04a408f8657027a0cec045829f05860c3c0c688132a7e1e2492f800b006613ec169813701d61a0426594b707de221438886c91052202c2588bc6826f53f48ce82ff145d04a600980d501160a7c19780f1000a004c0e1953f021600cc00580eb054e132ca9e84e0823f2e845ab824b1389040e5bf8b41049626ba075c97b1375035607b808b8026119c19a80d505b6119c8df92f48027009489a808b02b6004c11480eb12de4ee42fd812881d7004c114815b02062764a0d823f0482066c0c9813680270094a3f808b0096326c08f815b01d6040c009941b0292090403692e6829300940ad947f0116040c0258c9b023e03ac0a1801392de2ec47c590570462004c1fd821f1ce6097208fc10301160094132817f13b24e74790410382b6053c012947f0116012c64d92b7053215f4065810301d6047c11484111f41047e0a1823081d741ac0758319063e11cc12a8a148207086c196807a811751fc0ad802503ae040c0a7811f0afa032c0a4807b1f42307419d838302ee1a74309892710e6066404541778c8249c20a4c21b029e05da08fc6b3029e2384195866b124e08c434e82f5043a087c16e410383de040c4ec941b1dda08a49784103833a00940ad947f03de047c102814920660cec114857b02060b8c90c939d237a530a102c5df0c26133c19d4149804a51fc0ce83fb093e047c0f78149067615ec08185b512fe554c90c935e829351fc08f950903dd047e0ad86b503de0094a3f819d023e075c38b86130c323e2c009814907f60814198414982b6075c012947f033a07bc08f86b50e2e18647c580130c2640cc11c91a3029108e60eb815b03de0cbc0ce9033243611e4012947f023e1ad483586971f5600ca102c521088d07be0eb819d28fe056c0128231043e07bc7c5857b002a08147d687010da24f6c3d2908705fa0fea102c1d7004a0674a3f906b0462086c512905707f6127c90d807e83df075c118821b004a51fc4ec870102ed075ea3f815b03ae0c3c5d8829904564c8c4ec941b0e0208fc62c855083af0a64a3f8025033a08bc82b83fb176208ac01794511d35047e251811e833b075c95b80cb033a506c4ec80cb271a3bb48b941d792de056a0cec6b913b2506c345819c8303108c516407380e6007a0bbca250676050a0adc15b2a8e52e49118d630d7e4bc410f857d128d056eaa386c0828706c40eb41039a4a11a2070c0e11462094c53e40e184a209546ed407382b62632012c2af04ea05dc08181ef03022714a3f80210c5616ec4ab8143058613d415a82e312a226bc07089ab135a26f419d802500e610444dd4181a8fe09d401081770c56040c2dd81ef12ae08144e78143058613d415a82e312a203845bf84d916e22e6419d802500e610445cb414382ee08e4346814282ef18bca0d862f0c1a18249528957030205dc018806d0f8e043c7614177a54a18bc4ab81ef09c20814306947f02ee507c08981bd173507be15d82d103dd0aee15781dd04ea008431581030b7651fc4ab82af029e13d435a82b501c20cec4b78951017606d415d84f108221b8c3c240e18462038499b41ef92ae4a940f742d185c61a3411c4275800646e431a91990b8a002c13a947f077e091412889d3059310840194275800618d42e2800b05a600ca102c24b04ea000c31a824d040909d6157824b069a0b245a48275001610fc0c642c9869a0a56409818c84eb092c14a8b5704ea023c20f81b30592077431585bb0366092c4ab82c309ea0ad4438895116821f5c5a787cd10f200ca164c29516ae3b0c31782c30bfa21c43eb880b07fe0db41b7889916990a561538ff684eb0d34782831d063e2a5c0258b56849b107c21491b923322d220ebc01f045242fc31090c083633e1c10390be831304bc5c9417d9e3658aa076c21110c658ac2e5927504e208f2070c0131f15006654780e1237e2a540708a8f01ee2a4c39a81bf02fa221c406883f1426075c34182e513f627142d293890d4e598c08d8eb12992107c27d8a890492278400c80ed24262a02076c0bb134e1504526962914d617fc0c483f909b9006617280ed01ca043446e87fb003222240f6837683130f0452e40e1951e28ec05d833b01c2204c549824d19d22782070ca1302fa28ec05d833b01c20e5454a818909962a0446d81d729420e54a4d862f10c60a7c13a4189952a284c0eb8a3b017605f419d80e1110e425446b82ed068e2a4a070c9fb061e2a5405d89a7036225cc3eb877d0fa61ec40de81d7149a038453b86772cc6036c2eb9017052a2a24130837d006258a43e340e1837a29342a68a93061e02ec4d381b112e61f4c3dd880d14ba038479c936b03122a04b14896714d62a2421188ce81c3293434183412c52098452681bd14ba15345498737101a29ac2ff80e104a61b0c09a892305922a249a7851527d10b264e286a9047627820beca1303ae) (q (ReplayFast.packedGroup 6 0x79c90f83751349041e332866b0072247c49c81ff088a000a01cc6fd0dee1a741ab86f70d3a045c37b84810d161a2426b869d1dda1bf4332866d0096041c927920524220c2401c413da42201d201cc0392b4a04f201cc6f709021a2c34484d70d3a19b402588f703aa00e209ed1dd23f504de1ca83911e0d04be48f837304f504ae0c9845a803b49f44fa4015802a007208ac31b022904a623c8338824f066c0a8411f8176050200dc01b0389042e0098c6c800f001c00c401785d6005a03ec32100f9041e06191d882070c6c70c40fb861e154206cc0d9081503ce211821681e31d947a5409b80de022e036821107d500961ca808b004a026c00985d481370844045c09b05be01bc1ca8025009602ec0368411162a0be4638844b239a022a04dc27d00df0bac009403f91661a5414786c6804b01b407b802507d6002c43180f101361474012806f02da02ec03684110e5600fc0f88032813702ec078837b2a6a026c00580bb042a03cc4318849004a03c4037816d01ee02ec05c803305de213a079c02505ed026e012806d01ee00fc1f5406f80de0096175802480df03c40da806f02ea0564325809b01f6431204dc06f02ea02ec10a80f10f46102401d863480df03dc03782ed10c60bc2037c0bb042a1834078806d036a026c2c293ad02de04ac174841d0bc601bca3391851e92527204dc2df01fe02ec10a80f10f46026c00c40f182d601b40da822f191503ae0258a6f01c74a4c08b80fb2879024695e92dc8117456407940658892076a026ccf725da067c1ab4049803227e4009800b0baa3074a784037924a09b40e595b28033013407b80490116004c01b804d053e03fc02493c901c6002c00c847105810066071800b009201340098f0501220064032811f0cae356c009801900920134ae980658c5e0194249857d2735038e02480f1009b0064233920925ea119c01b82db009240ec0fe4049806e012400c8013029e013407184671522300c60682db29ea490c32b80eb0492091c4d18a0f0646074481640eb81c6119c00c920925e9038e01b8019002600ea048c0490026070c0f491e4809b00dc00c801300763cf4233403780920134123824f003e00dc81d80a8806f01240268247049e007c04893c90032004c01b862f00ca182c24980e2806f040c0058049009a091c127801f01224f2400c83570026047c0758037024d040e024804d048e093c00f809100320d5c078d587031903ae94195d3020d038e2be946d0cf10246024804d048e093c0ee801e809b00641ab804d03ba119a026c04d003241f400c8357011711bc0fe404d80920d3412284e108cd0126026809103ba022c4e38019009a02441ab89cd002601245ff81fd01c627843178065092651042be838d0cf1038e18f81b08123004c04589df009a012400c80910016169c4ed9209139a038c4f089c700760c7c85f40e3a4120a9c03280d5a56e0882048c04d0122022cac389da8123004c02680190075022e02680490032004c045920903d2024406a862f2b0e002c0198441008e169c12f40d58122022c02680132a7e4ae2048c049120207f41288019011648240268813186e023c00981e900a254fc55b800b035e011c21482a7139e00cc03c80af0ed21d9c3f58835075e23ac11687891879022e078804d809200642339209298a276a024cb5113520064904846710262d24024843f00061094019404993520064904846710262d24047800b049a00cc024804b15b2035459f83f3169d012600c9209023e119c4d4800b006604bc4098b490026070c5a187370176035459f8b3d04ce564416386570fa6060c0818827184a2d3200cc4d900323cf40754019809a022c009801904a2091c02480f7000a2adc0f4818d102630dc0198079084a000c21f800b008e169c1538f668093022c00c824704a20134009804901ee310a024c04d01ee022c16a8019048e094402689cf0cae1cbc024818d102654fc0818c370016129402384290b4e0dbc1d681488093022c026801904a2273c32b8147026e129200cc04d0116004c024801913be024407183290026277c16a89e10cae273439795910fa621fc00989df13c21cbc0a484a50206276a071c9e102520cea048c08b0026277c16a804d01ee0cbc4e687372b221f4c43f809101c63c9432c814902161292071ca6f13b502464ef82d501ee273439b95910fa61eec19789cb053e272434182630546073c09f40198116091409e801906520cbc51d40198116004c0268245027a056c16a830f01220a7c00c80f7142a27fc0718263095a1ee43e1937d1176510409fc1dd03f90246009804d011609140ad80f7067605dc0c68813021654fc5168d910016570c0198607012210842d3813e82ef03dc537818c82e30a9c317413d811609140268013027a056e07b8a38827b04f4397865701160b54122804d01ee36440a488851052202c0c688132a7e28b40058607059212c20a4d3af028f0634265953f001504f602680f70cae1b9409bc18d0207040400988132a7e53f431786310de2497c019814105f60d5424483d509c612fa024c04d0116263c12280f7009101360458467066a0ca4a7a810300262a4423381290492288c3168a0f05b60132094c9cb0c5a272416d91bf13b5040e0098a9104aa091c616862d1832119c16d91bf2989022e045810308ce) (ReplayFast.packedGroup 6 0x22c01686fb09664c3204dc07b254a0062049c03300ae0034002807b0032002c06383a880af015c01940618126045a02bc00d00ae00148b24057801a015c04d820900c1026e006807b2a8e0ac2030c59f0152001403d884f015a03a202bc005001a3e3a010c6c10162488c29981210a5d003600680570579003600686350172026a006c057004200340194021804235f413b800500f60c1c001840100c2026e01082770015015e02b863500ae008420080ca80c343a40194057804209dc03d80c7003100b6a9f80cc804301ec01080bd230200b40c7934f0882001411880f700ae026c2ac833b0566239a02bc07b005a1104317402d80f60d6401680672b9607ec1ec402d80f6460495f8018804301ec054844100c100360028057060100161178005001a008401d802c801b08bc016800529360032020cc1d003100160988005004251ba002c0df243200b407b800500f60bb413e8221026608bc0208d3f091e039c7a04041845e010410c41338266037c09884a28267037c01680f700f6088413e8131000a08bc0fc853329a2436c869894a826301ec14c412b98e20062016c12b005a0af4020402d815201ec00582bd022e062c01680e50b2a10aa095c11700da4092090c4b704e501460288ab6820f27e400c405782aa082484b402b8002025c0a9888b12f204ac090810707ce04cc87183b1026225e41d882b1111604341ca81bd0176015c34f84d51062216c10088fb00624a44466859b0056508c105920b097a3b142b0849512420a4a099c09706da25bc1dc412b8242025c0838153111625bc095813186aa12640de80bb256e15f40ae884b05d619e40cd8b092b2601d2095c96f05620ee4a9f839501761a7c02b84d51062216c1008fbb0c76082c16d810a80af194c23c8057018a50f2090c1531f1d041e0a9884e812f024c019800b012e054c4b783a8812f526c049810d0016041c0de8121012e1522090d25f01720e4c27a409781720bec04b4107837a178ca4d809724bd03e630885e8812f3a9c3e284170355024e0498287012d024e04b80f722ea06f408c959927ce03f4780809301f21bb4431818a812f025c01940b180121b0204bc1bd24ea02ec42581bd0162497c08c80fd012e111424c892d0d7a1b0434384bb07a20bca058c1bd24ea02ec0588a6f109502c60de811901fa566404b9175001646fc05887e527ee327c1d440b1872e535c23d85f101b9025e8ba81bd023203f4257800a81270e5c005407192ce58a409c81bd0176484c2b8812b0126025c058837c80b71a6ca9f96290352042a022c121199201c40838cc300a22b2c02d8ccb13ce0a8402284c9199e19dc66290ab197e047c03c85f11fe104860908cc880e333240838cc300b6332c0908045199e19dc85587732291011602283f700b622fc0384121808a0fdc02d81a920d5041e083804507ee016c03885151991041e4f38051159601141fb805b199632fc038807919920484667850f049e17c40db8bf31fda32ac1178f22808b3304664805b156a33a46558cbf037a0144565805b1996279c0db8045262a333a02dc9e700b6332405d953f159632f40d788131982023c2148cbf00f201ec5ae8047015e041c3b38789106a52aa083ccc900f6004c150805b199e54fc65e8cc30cee42ac266911a80f715a41a3405b80f632f4a9f8cc8808b01c4b148cbf199604c40838071197a011415085a3156a27e49b08ab323aa016c2bd83668263332c0388acb247258a465f89e700f201c4665824f17e6212408f8fe2820f01c465f89e71996333c0288acb049e06dc0834071997e279c6658cc7198218cc402883710d201c40988ccf10f225ac655830f026608c2098c9e7198e332c65f8cc10c66332440288370eee0f049678acb035e01e4098407193ce331c6658cbf198218cc6648805106e1ff43bb83c1086201c409b8ccf259e2b2c0d781318a0a04940a585b920d62ad41878130826f17c428183f481e7023c079412f80da48f2090c51b24bd041e6558ce917e501ee0b880450c1e001a022c06f00121b0415388a90dfe0e540228521034d011600488a90dfe1b041538989072a012c08b9275240a12bc2258545109500e6004877b00260afc35c40098cda002401c8045286e113c00940458072199433586b100a6249c0a7804480cb246c009403980ca19ac01c81cd00120bac911870480cb19ac01c81cd0cca19b402581210df2019490282eb04264a2c6e192751261019633580391236073201cc1c700250026332866b025e00e437b86fd00120da4a1340098cca19ac032893900721bf4336804b0aca178403d814f046200248da95a5069501eea5c81f300f5019608386f70d3a1204345868909ae00e403284470a8a04f2083c6f70d3a19ac24089470d1600e403286650cda012c21c852b079a041c9088414820f493c08b403980ca00e437b86fd088a250c26b821880cb004caee80390dee1bf4336804b00ca120426b868b1236481409b800a80cb1994335893900721bf40ff90b680731bdc37e86650cd619b402580391272247c2ee8107240a051ca4d81412aa20e6c1c88064828f19943358039123e24e42229551020e19ac8f941078cca19ac01c891f1272041c09f4141800641ac21389a0827f0fb42238002820f19943358039124e247c08389390e4219b428b81bd02f6)))) (q (q (ReplayFast.packedGroup 6 0x2341168601007246247058cd31bba35d47068d370e6a1a04024950c801b29bc01c80070019012647b8f1b009104a600d8230810737ac0418d6f017e28e46dc80bb160206dc45f8df2810704e437080bf100637cc041810b023a4e641be8f29025213dc86f81df06b104a66dc8a39160201e402285152a86374c85580db1fe237fc094419f8026494c00c419d865e0ca40cb419b81ba1094067407b80f602720adc5230372056c2a5419980b208740f6404997022a8418b8b5e800b00140244143800a050a070c00501c105f6002817c832f0014aa44193800a0be20c6c005057105fe00282a882f300140ff4177800a09e20bac005074d0236002808c803f001400f4173800a079a0b8c00526c505be002847a82db001421b416b800a0f8a00bc005002d05a600281a882c70014138415b800a4b5a0acc0050b0d05560028f2082a7001412c4151800a326a0a5c005192d0526002830a828f00147844141800a40f200ec005003904fe0028ca2827b00145434137800a31aa099c00507f504c6002870e825f00148af410b800a042a096c00520d504ae0028ab4824f0014b154121800a52fa08ec00522a1041e0028ee4820b00142ea40f9800a2b5a07bc005194903a60028cb681cf001462040df800a33d206ec0051b8903460028c80819f001451b40cd800a27da063c00515fd03060028d06817f00146f740bd800a344205bc0051ad902ce0028de28163001464940ad800a2772055c005185902760028d1881370014646408b800a2b0a044c0051831021e0028906810b00144844081800a376a035c0050889019e002844a80c70014673405d800a37c202bc0051929014e0028d0c807b00146444023800a100c02b8b388003054c0a780cb256e05740368023021a043c16f82e505d645bc9078677230a190424c805300024f1c16c400180da008c086810f256e0b9416f916f05d6483c3208053230a053c0188723091e0cecb378231217e3e1c1138001046600f2029c889026a3d5a01ec6210ae61e2c815402380ba018c03386690afa24e401e810d021e24b424d888900d608c4011859700a5019e0028499070229bc22583e880c7001402e8499256e29bc0438447245500f602e8193007a22440028499125a2814033816880bb002495b857d006201b4040826b01de05e4584934d021e0b7c17280c1017e1fb4488830323d6049c1a18d9480af145c223404d8486006201dc0050422162c27a85d4805f04ac0c5401b803600ec5378005045e006c0259451005e05f400c402f803600ec115802f165624d42964037877a0c4a011c9111411006e01b8057006e327c8a6805d006608bc011803711aa082c0178f8b217e00042f881f70456006c1a6902b016e411200dc023045e00dc10581c9007608ac03189f9003608f4a3e804d03424b7a031c0052a920be446f90c280bb008c11780632102017406e4063800a018c01b803b005e08bc1058f1b116e026c81e4063806e018c105808480c7008c117806301ba4202031c023006600dc115802f045e4824056811d2036001c031810501550216002822f006e00ec115802f1e3640f44fc801b00b2013448292de804700dc1178f1b00450136002813e8047022401b803b045608bc64f8023009a006c1f0889e80f7095c4fd404d800a2ad4026903c804702240428037039200ec115822f193e231c18293a7025a01ec999856f0046148c9b940238e361c643248005156a00bc64f95492ba60f1484e8f8b0416069c2ce838709460dfc04e802302c61d4a044c005005e08bc044805d091e0894543405d845e3c6c01b404d863209e201bc019053200ec115802f045e0134991855d006e327c24f4037819e486c8de90631242089401b404d800a0134115801913f20a641178c9f1762017483592092796012202ec00520f2405c059828321c218840d8801e809b0a6401d822b045e0134045800500ba001464f801913f2004c9048977088e3ff2045c005176200644fc8013054241ac904926313f211e402f84e50d3e198a02fc005088d013602f8005003208ac117932320d61584026405f800a0064115822f26461584026805d8216195c64d403b845600bc1178c9f011600ec04293eb009652c4463857d08aa3e1433b89470c863cf4510826f00ba034410686be80bb001481e8279156a200418c92e08077022c2be822b005e08bc04493ff00ba017c058803b007202f433c86430c7e190438282f523f6001c6a280e2817b0a64045403b800a52c4a2b848f241214cc01d810702d102c6017808900be51449ff8033011615f4115822f193e400c0b981a5016242ec06380bd0a61031e00292090afa2b6437b9073122a0fec69889f90966418c222876f041a233205ec57d1f0a37043218b6481630014299852b0dee111ca2891b5255603e4a22864312721a4a056d2ed04160d5a045c08b025e08bc64f929b0153001408583fb20d6196480b80db00e701cc00280a915fe09444d140a984aa094c4cb4073800a01ca045c08b025e00bc1178c9f1e3623541058093013701640444093800a09646989151052e2ad2045cc9f00c901ee182817f2666078c2b74057993e246a01dc8ab201219da016c59b1d8a2c5a006c5c9032e00e47c2400580ae0034002807b0066024c04d814f0b7a17144bc888b0c56006414f803b01ee) (q (ReplayFast.packedGroup 6 0x5402b800d0135005600c801501120b7cacc809a802b006414e801500aa02c416686e5013602ec04594df0fa221a43e987bb002a0a740088657006a1eac01e86e1027201c4068936b04c20f0c1864015815a06cc00580150162026c166868300ba02ec116808b29be1f4443480110cae25643d584cb007a259c068401580161b9400c82eb00b6026c0de949b002a014c14e834d00220cec06c88bc802b06f400c82eb053a07d400882c5212a018c1738015003a04d2031c01905d608b48ba84c701a101767c9808b00b702ec04d40558b960bac1dc94150425014e4e580ab0092095c60f4049a5ee0062023c5cb002501162c6819102c9000e0058067020e000a015c02b02920112015c013008e00ac04b40478442045a01dc323002100ae01980bb002600ac00680452c5200ec022810b02a209542d28a2d10ce28ca01dc03b15f6033c063805d01ba02cc05f8079035e1cbc04788eb024a0f0441c883b107e21fc3b587ff10121dfc05783f507fa4f4c10182070e2a1ba4353403b8092066a015c03b037a478c01d802b1b8e138c92f402b80760404015403b8076042a015c70d00564a4a01dc789008e003401d40498862060201dc0451dc2038409985f10075011e3c4800d00ba02ec063850f019e01e40d78081011a016c041872f0992195408180b700323c8c33b822f1fd501165cd80bb03122e6c0068ba1003e042c39a89b1153e06bc5c9846b0be206dc09d8b7f008a011c10d85f1001a1a6c09c80110cae452433b921d0eda145477e4045803e2a7c4d88b9b001a2e845c981b716fe04ec2f8846b0312011402485151e4608bc7f64049803e2e6c0068ba1153e26c45c985f108d606bc0858735008f2e6469f8f10808b007c5cd800d17422e4c2f8846b02161a6c5ca865509922e5c08f86771fe100e61939118806b02c402b80ab0c5a022200ed16d0b41005e7ec822f219d004600e8035002e011401c80490022037c21c800b00a6011c03082e5003d014e00e80390092004406f8439012e002c00b804523260a840df806125520b9417080c1026e132c7d440118092018c008808d00aa007400b8045006a0fdc0ad8eb101f213ec28a805311d6049441f877f1dba4f4a02ac01d001a01545b7809d04aa00d202ac01725ee0112008c01d002e01148c9800d08f219dc1508035241246fc1878eb109f601240428087013a1cbc8558333065203e407481af25ee0b6c19f86cb024604540818fd3003203dca8e88690146027c03b823301ae05847d980f50021012600e80bb003a005c022803504aa482400692f7065205fa01cc01d0072005e01a825700c600d412b834d025a04ac00b801d245205bc006807b0e6606cc02a80f906420d443eb877d0fa61eec15080f70d06059c4c38183024a03a4152814500a500d6024806f00ea007484a803522ea27c201ac03513de00740249193098e27a4b148169025901d6024801d1162278c8c9804505860b2c4d5806100d758a40b440358092007492f84fb2326003405d8f811322526c0de8045006a03344fd87310b1227cc4f586c9024a4b642f881d313da333409580d3087204445594049803a00344fd80490176264428789ea8093012403582db00f9012605489ab019a5414035801d241201ac00e91bf054202a44d589e3059e1a0c06685a500ea0074035800d13f6012419489e905c227940fe86cb22e602d44f790ab099a0fba05ac78902364d8440840a980d60b9403ec06b237e007203ac06b1dba0072024c0cd003a00344fd8731009258a44f589ed0be2219c2ff89f30c521e2443594ef13dd01ae02282a1003a00344fd805513223e0423b806b13de42ac096807505be0b0c4f18237032a061c4f886c90d9613344f989e500e227a203ac2a1008a11dc00e800d13f604b47c09229204e45d411b89f080d70154022801d001a3e044c882a100d60b0cacc902680d7007423c80cd001a27ec398804929be1f4c3e887d500fa21fc434886f13e6259c28a89f10a8e15044f4843913d627b42f885ff0de6451c34f862880ab02ec00e404f843604a200ec04f0586007402a8e071a29015600e805515aa339405e89f5049e06dc6008cf719690156415804f809e0154172801c80ab02f44fa825516d1013e08b801d25ee2da40dd91e3009e02f484a92752396046468d80fd049224b40cc8c00809f013ca3f8044809f02f412b89f48093107ca4d813e80771a6c23c90ab0992567201cc11b008900d605d8476801b497c075800d2936145c04b8439006a00ac019403583b2118424d4023a94600d4027400da936497c2a292a90046045c90c800d0e2e1bec01c836900ea084435a816c8073497c37d949b0a8a1cb401d80ca80470034114833524be08bc537949b00461bf42a292cf1276071c054400d801a526c92f85170a8a00e403592a9156500e6a4d84390072497c28b854514de4b3c00d92a9016a1dec3808fad01e200cc02a80491f6902d6a4d925f243215149548a6f16120dd403a404986a6023438083550d8602d2006d49b24be145c2a28a6f259e006c006877b0e023eb43618049087201540b9825d2066023401983551f6a02d61478ad313de33ec0798cec8093526c92f800d0e021b447ba92cf003629bc01c85170a8a045c97392a90226185405a80ff006601240d080b90751068610881048093) (ReplayFast.packedGroup 6 0x56b2013c1170422002411480cb012e009c011c0090016356c00980030165005e004800b0452004c10980cb1ab64b74ab68097016e2b1a001c00d0005004e009800900160bac00b40218912007e1d48032802f002400b801f041a01ec0bc8061041d007e0048213080e246c0c5815d0121005e004806128fe01e2004c01723b6007c0048017008e15ec0b181292a8e071c01081170052026c011402981fe0adc76a4023802e0024008804702c60084aa381c7015e016449e81bd0cb900860048017003e551c0e3804702c615ec0ab908102ea003405a800d002a2ba200fc009003e00c493f82291852005c023927500d2008404d959901d9008600f8009185208a400b927500d248440e0857b008e00d402980b3208608d4814401f822e005e00b896f0011005e00482110026002497381630af6067a004c02100da0024a3f800925ee005c0108009037649d48e5811901fa00c4a9c80490171005e00482e500420b0c00880d300120b6c6068023247e07f400f804918de070c00b807b21521cd454e8a9b053606bc3d9880b07720db475a8bc5179a229c5c24023801200840dd803101ca008c024808500d208a41ad40238042002416d80228043008408b402785ca0062010c00905b60b940dd817b25ce029402640098012009c018806d00521b0400d92b702ba0ee4aee8213257a01ac021903f004223c2014c06f0011009e0328009804e00240088055013648a403c4027804e0024161806d00220154109805b0052038c21a40298012004402a82c30392009c93a80750426019c01880e50d5e26940544027a62e0022011d1f30aba52ca004c01b005a07240e380091efa009c014800d0096008c077909524ea031403c80752b2629c40518fc68053009c004802d038e072400d802300da09ac0779095242249d407180c500f201d404f805d2b263dec5384027805a00241098027001a045c07281c700360ef41dc8029045202d40474027801200b408b80e52636084c0e3801b004e0ef41dc80290452023c0449080805348446cc805e804f0024016821322ea2332011c117001300b410582df038e006c00481b500da012c94e898501620162004c02d24560024087810d000200b410581c70392004400d80230252222401481751f5a00f404e8317015a1b5c027826b004d013e006810d125a2324532403d8002071c00d80a70152048407280c500ae2bdc04c8917014611f2014c05104b9008e004800101a600b40e48011061e08a4046809d07720db401a8077083e0254059872f05361ecc3d8880b0fa629a4ac88079087203741278a2c801300b4915802d04160b7c0e381c900360ee4004812900e201e41dc802d03920b7c10580090036071c094807103ee0e540538ae91f0e42fc8018029004640aa004d21925ce08a40348007007a0024027403d800e486497380930946127c25a91bd0e2e530c19d86db0dbe3adc01e807880e34b9c00681bd087226148c08059268e02c201ac00d00f10026114805301420022016c27d005a00ac08b927501a600441dc810b00e6006439b831d2b2242043e982290f6201a44878261052100b613e815900220bb401583b900e6006418e80bb045200b40558069006a4b9a016c22900320bb407f801b05662fd40388031021e068c016808311e101c611080708177050c0944071803208a4038805e80bb08a4a61871b00b9013e2e48678809b2694958804c802b013c00a4035806a0052024c233009102e60cc8014816f08cc0ce40938466024a016c02d002900661198018816b08cc0be40b38466065a058c233032502be1d58014815b08cc0bb40ab84fe0052054c1eb0029029e11d8014813f03ec00a405980b2005204ec23302a5026e119814a812f307400a409584660502047d0050029023680e8014811706b400a4089846604f2043c233025d021646e801481073d6c00a40818212005203ecc71002901ee9c68014800f08cc00340798466049a03bc233023901d6498801480e327e400a4069847a0052033c1e10029018e10e801480bb090400a405b83be005202bc25713290156133802a80131bf4004800d093a19c4aab84b504b6184402f4053ab560cea028c0cb282200da01ec49f21ce0324a0c403b872a019c1d1403585560ab40618883000200c4111906311ba043c8e5806911ea057a007c00f00650076098816a802f33dc00ac01925ee005401d8c4300660074006818d188a004400b80510a1e3c5a00bc015003a00346228033002e273444a877d006a014201dc019003a01ac01e801c806b01e428783230299005e00b822d002a014406d8010802f034c00a8019002e246c6214017802a273400e8051035e039c0068c450e62005c61e818d006601e401d8f10802f005400b8c33003a014428a89671876132c00a801d001a31140c680330a1e451a00bc69b002a273400e8051035e039c0068c450e6200649148c0b08fe00440c680330cae18b4191843100f2143c029801707663c5ca6a8439187a22549e98c370a2a4b5440581852631007600a8049187d005602a8011002a0d3400e800d006a05040538152806b00d48a7801480ab02ec02a804b1921015603681b5017600d400c86e52b72025460b403d80aa006201ac03d003200d44ed805585d6018201ec01900d6007201ac257002900761a68126802b))) (q (ReplayFast.packedGroup 4 0x1f485e8a62800f004c0048001020a08a4020818a8007004c0048001020a0064008801d031608a404b40018002002400140018026002400b801100020f3c0d0816b000e002caaf870308d9001e0098009039200041b281a1028e005c0948007006201140f2867c8003005c09481c9000e00c4009801f000205748c28213001a032a00fc0090016007c10581c9002e001c018966f00da3c6c0ba401f802e004400ed66f1ab60a2c8e940178012005c00e81550195007600b80070062004c0048011039208a400e808b0016007c0a381a106ca076caaf858d19b6008488d80b7050252941464021802600242458086803f005c065401d800e004c0048001003a084a00bc0070026002400f80210392508c1e780168043002400983cf042608a404b801f0016356c17280b2803f001c01880130012000400e86770426125c6a8809701ca023a006c0091aa24b7403195ac800f00240018023000e053c06580370012002c00d81c90026008457040078012002c0038011002600341e7955f04d20a24236400d8012002c00d8213006e032c1e4801e800f008c00481c9002608a400e800b0196025c00380270076003457040278dfa1baa011c117042200240058027002201fc1a4803f005205c401140298416071c0e48009014e0164040807d2436) (q (ReplayFast.packedGroup 2 0x2c00281bb256e4aa401740058012002c008801300020414015800d000e0094002807304520c740a1400d800600048b840078026000406a80038012002c00480010006006c0098105007255ac00880072cde356c1428019002a444c00740038002000c003801100260024082807f0692063c00c807b002a) (ReplayFast.packedGroup 0 0x12004c00081050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38306 : (runProg 6 (evenMask 217) (s38306,get4 s38306 0) p38306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h82 h86 h88 h90 h98 h102 h108 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z7111,(R u1 Z3 1)⟩,⟨Z980,(R Z4828 u72 72),Z980,Z980⟩,⟨Z2004,(R (R Z5427 u48 48) u90 90),Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R Z5759 u102 102),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3861,(R (R Z7633 u34 34) u98 98),(R Z272 u22 22)⟩,⟨Z1292,(R Z4893 u72 72),Z1292,Z1292⟩,⟨Z2142,Z5496,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z5847 u48 48),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4396 u90 90),(R (R (R Z7749 u34 34) u98 98) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1490,Z5146,Z1490,Z1490⟩,⟨Z2355,(R Z5570 u90 90),Z2355,Z2355⟩,⟨(R (R Z3225 u118 118) u128 128),(R (R Z6312 u34 34) u98 98),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4712 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1798,Z5248,Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R (R Z5676 u48 48) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R (R Z6824 u68 68) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R (R Z7322 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u86 Z1057 86),(R (R Z4845 u48 48) u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2031,Z5444,Z2031,Z2031⟩,⟨(R u24 Z2872 24),Z5780,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z359 24),Z3884,(R Z7655 u108 108),(R u24 Z359 24)⟩,⟨Z1344,Z5063,Z1344,Z1344⟩,⟨(R Z2187 u98 98),(R Z5515 u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3086,Z5883,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z620 15),Z4524,(R (R Z7765 u34 34) u98 98),(R u15 Z620 15)⟩,⟨Z1516,Z5167,Z1516,Z1516⟩,⟨Z2386,Z5598,Z2386,Z2386⟩,⟨(R u127 Z3257 127),(R Z6528 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4764 u48 48) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,Z5267,Z1828,Z1828⟩,⟨Z2661,Z5711,Z2661,Z2661⟩,⟨Z3547,(R (R Z6851 u68 68) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R Z7429 u108 108),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),(R Z4861 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2077 u102 102),Z5461,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u113 Z2943 113),(R Z5800 u102 102),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4048 u72 72),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u65 Z437 65)⟩,⟨Z1393,(R Z5098 u48 48),Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R Z5534 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),Z6052,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z688,Z4584,Z7831,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5210,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5618 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R (R Z6556 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4781 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,(R Z5283 u102 102),Z1873,Z1873⟩,⟨Z2687,Z5727,Z2687,Z2687⟩,⟨Z3589,Z6959,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3810,Z7579,(R u65 Z226 65)⟩,⟨Z1235,(R Z4877 u72 72),Z1235,Z1235⟩,⟨Z2112,(R (R Z5477 u48 48) u102 102),Z2112,Z2112⟩,⟨Z2989,(R Z5819 u48 48),Z2989,Z2989⟩⟩,⟨⟨Z484,Z4228,(R Z7732 u118 118),Z484⟩,⟨Z1429,Z5127,Z1429,Z1429⟩,⟨Z2319,(R (R Z5552 u90 90) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z6130 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,(R Z4657 u48 48),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5226 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R Z5654 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z6712 u118 118),Z3376,Z3376⟩⟩,⟨⟨Z949,(R Z4812 u72 72),Z949,Z949⟩,⟨Z1928,Z5306,Z1928,Z1928⟩,⟨(R u113 Z2739 113),(R Z5743 u48 48),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R (R Z6998 u34 34) u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R (R Z7129 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z990,(R Z4832 u72 72),Z990,Z990⟩,⟨Z2010,Z5431,Z2010,Z2010⟩,⟨(R u127 Z2834 127),Z5765,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3866,(R Z7641 u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨Z1300,(R Z4897 u72 72),Z1300,Z1300⟩,⟨Z2149,Z5500,Z2149,Z2149⟩,⟨(R u127 Z3049 127),Z5851,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4411 u90 90),(R (R Z7753 u34 34) u98 98),(R u79 Z556 79)⟩,⟨Z1496,Z5151,Z1496,Z1496⟩,⟨Z2365,(R Z5576 u90 90),Z2365,Z2365⟩,⟨(R u63 Z3232 63),(R (R Z6410 u34 34) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4724,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5254 u48 48),Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z5683 u48 48),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6835 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7342,(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4849 u72 72),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2037,Z5448,Z2037,Z2037⟩,⟨Z2880,(R Z5785 u48 48),Z2880,Z2880⟩⟩,⟨⟨(R u24 Z369 24),(R Z3984 u72 72),(R Z7671 u118 118),(R u24 Z369 24)⟩,⟨Z1367,(R Z5069 u48 48),Z1367,Z1367⟩,⟨Z2192,(R Z5520 u90 90),Z2192,Z2192⟩,⟨Z3094,(R Z5959 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z645 79),(R Z4537 u48 48),(R Z7774 u118 118),(R u79 Z645 79)⟩,⟨(R u86 Z1528 86),Z5172,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2395 u102 102),Z5602,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3261 127),(R (R Z6536 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4769 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1838,Z5271,Z1838,Z1838⟩,⟨Z2670,Z5715,Z2670,Z2670⟩,⟨Z3560,(R (R Z6875 u68 68) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,(R (R (R Z7448 u34 34) u98 98) u108 108),(R Z162 u12 12)⟩,⟨(R u24 Z1189 24),(R Z4865 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2081 u72 72),Z5465,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2953 113),(R Z5805 u102 102),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R Z7710 u118 118),(R u65 Z447 65)⟩,⟨Z1398,(R Z5103 u90 90),Z1398,Z1398⟩,⟨Z2245,(R (R Z5538 u48 48) u90 90),Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R (R Z6062 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R Z4604 u102 102),(R (R Z7848 u108 108) u118 118),Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5214,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5623 u102 102),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3325,(R (R Z6560 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z4800 u72 72),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z1896,Z5289,Z1896,Z1896⟩,⟨Z2692,Z5731,Z2692,Z2692⟩,⟨Z3596,Z6975,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3823,(R (R Z7588 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1260,(R Z4881 u72 72),Z1260,Z1260⟩,⟨Z2122,Z5481,Z2122,Z2122⟩,⟨Z2997,(R Z5824 u48 48),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z496 76),Z4329,(R (R Z7737 u34 34) u98 98),(R u76 Z496 76)⟩,⟨(R u76 Z1439 76),(R Z5134 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,(R (R Z5557 u90 90) u102 102),Z2329,Z2329⟩,⟨Z3195,Z6156,Z3195,Z3195⟩⟩,⟨⟨Z715,Z4672,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5231 u48 48) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z5658,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R (R Z6729 u68 68) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z960,(R (R Z4816 u72 72) u90 90),Z960,Z960⟩,⟨Z1938,Z5310,Z1938,Z1938⟩,⟨(R Z2750 u118 118),(R Z5747 u48 48),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3652,(R Z7014 u118 118),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R (R Z7133 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u82 Z1011 82),(R Z4836 u72 72),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2019,Z5435,Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z5771,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R (R Z7645 u34 34) u98 98),(R u15 Z320 15)⟩,⟨(R Z1309 u18 18),(R Z4901 u72 72),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2162 u34 34),(R Z5505 u48 48),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u127 Z3057 127),(R Z5858 u48 48),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4428,(R (R (R Z7757 u34 34) u98 98) u118 118),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1501,Z5156,Z1501,Z1501⟩,⟨(R Z2369 u48 48),(R (R Z5581 u48 48) u90 90),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3238 63),Z6439,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4754 u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,Z5258,Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R Z5694 u48 48),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R (R (R Z6841 u34 34) u68 68) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3729,(R (R Z7355 u34 34) u98 98),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4853 u72 72),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2046,Z5453,Z2046,Z2046⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z5789 u102 102),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z406,(R Z4008 u72 72),(R Z7685 u118 118),Z406⟩,⟨Z1375,(R Z5088 u90 90),Z1375,Z1375⟩,⟨Z2214,(R Z5525 u90 90),Z2214,Z2214⟩,⟨Z3099,(R (R (R Z5992 u34 34) u68 68) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),Z4552,(R Z7790 u108 108),(R u79 Z656 79)⟩,⟨Z1536,(R Z5179 u48 48),Z1536,Z1536⟩,⟨(R Z2399 u102 102),Z5606,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3266 63),(R (R Z6542 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4773 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1850,Z5275,Z1850,Z1850⟩,⟨Z2679,(R Z5719 u102 102),Z2679,Z2679⟩,⟨Z3566,(R Z6882 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3771,Z7471,(R Z166 u12 12)⟩,⟨(R u24 Z1199 24),(R (R Z4869 u72 72) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2089,(R Z5469 u48 48),Z2089,Z2089⟩,⟨Z2961,(R Z5809 u102 102),Z2961,Z2961⟩⟩,⟨⟨Z455,Z4168,Z7717,Z455⟩,⟨Z1405,(R Z5107 u90 90),Z1405,Z1405⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z5542 u90 90) u102 102),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3151 127),(R Z6084 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,(R Z4620 u102 102),Z702,Z702⟩,⟨Z1629,(R Z5218 u48 48),Z1629,Z1629⟩,⟨(R u49 Z2514 49),Z5636,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R (R Z6566 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z922,(R (R Z4804 u72 72) u102 102),Z922,Z922⟩,⟨Z1913,Z5295,Z1913,Z1913⟩,⟨Z2696,Z5735,Z2696,Z2696⟩,⟨Z3615,Z6988,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3830,(R (R (R Z7592 u34 34) u98 98) u108 108),Z247⟩,⟨Z1280,(R (R Z4885 u48 48) u72 72),Z1280,Z1280⟩,⟨Z2131,Z5487,Z2131,Z2131⟩,⟨Z3008,(R Z5832 u48 48),Z3008,Z3008⟩⟩,⟨⟨Z512,Z4344,(R (R Z7741 u34 34) u98 98),Z512⟩,⟨Z1452,Z5138,Z1452,Z1452⟩,⟨Z2342,(R Z5561 u90 90),Z2342,Z2342⟩,⟨Z3201,(R (R Z6254 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨Z1771,Z5236,Z1771,Z1771⟩,⟨Z2541,Z5662,Z2541,Z2541⟩,⟨Z3418,(R (R (R Z6769 u34 34) u68 68) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z4820 u72 72) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1945 u34 34),(R Z5419 u90 90),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2767,Z5751,Z2767,Z2767⟩,⟨Z3663,(R Z7036 u118 118),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z7155,(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R (R Z4840 u72 72) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2027,Z5440,Z2027,Z2027⟩,⟨(R u127 Z2852 127),(R Z5775 u48 48),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R (R Z7649 u34 34) u98 98),(R u79 Z344 79)⟩,⟨(R Z1313 u18 18),(R Z5059 u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2181,(R Z5509 u90 90),Z2181,Z2181⟩,⟨Z3068,(R Z5865 u48 48),Z3068,Z3068⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4500 u48 48),(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1507,(R Z5162 u102 102),Z1507,Z1507⟩,⟨Z2378,(R Z5585 u90 90),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R (R Z6455 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1824,Z5263,Z1824,Z1824⟩,⟨(R u113 Z2635 113),Z5707,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R (R (R Z6845 u34 34) u68 68) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R (R (R Z7360 u34 34) u98 98) u118 118),(R u1 Z104 1)⟩,⟨Z1168,(R Z4857 u72 72),Z1168,Z1168⟩,⟨Z2061,Z5457,Z2061,Z2061⟩,⟨(R u49 Z2920 49),(R Z5793 u102 102),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4028 u72 72),(R (R Z7691 u34 34) u98 98),(R u1 Z415 1)⟩,⟨Z1388,Z5092,Z1388,Z1388⟩,⟨Z2231,(R Z5530 u90 90),Z2231,Z2231⟩,⟨(R (R Z3118 u108 108) u128 128),Z6030,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z660 79),Z4568,(R (R Z7825 u108 108) u118 118),(R u79 Z660 79)⟩,⟨(R u86 Z1546 86),Z5191,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5611,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6548 u34 34) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4777 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5279 u102 102),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2683,(R Z5723 u102 102),Z2683,Z2683⟩,⟨Z3574,Z6919,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3794,Z7569,(R u1 Z201 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4873 u72 72) u102 102),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2107,(R Z5473 u102 102),Z2107,Z2107⟩,⟨Z2981,(R Z5814 u102 102),Z2981,Z2981⟩⟩,⟨⟨Z476,Z4184,(R Z7728 u118 118),Z476⟩,⟨Z1425,(R Z5113 u90 90),Z1425,Z1425⟩,⟨Z2300,(R Z5548 u90 90),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6110,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4640,Z706,Z706⟩,⟨(R Z1655 u128 128),(R Z5222 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2522 49),(R Z5648 u48 48),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3359,Z6608,Z3359,Z3359⟩⟩,⟨⟨Z939,(R Z4808 u72 72),Z939,Z939⟩,⟨(R Z1920 u102 102),Z5300,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),(R Z5739 u48 48),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R (R Z6994 u34 34) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z262,Z3854,(R (R Z7596 u34 34) u98 98),Z262⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4889 u72 72),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2136,Z5491,Z2136,Z2136⟩,⟨(R Z3015 u90 90),(R Z5839 u48 48),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4356 u48 48),(R (R Z7745 u34 34) u98 98),(R u15 Z531 15)⟩,⟨Z1470,Z5142,Z1470,Z1470⟩,⟨Z2347,(R Z5565 u90 90),Z2347,Z2347⟩,⟨Z3210,(R Z6288 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z723,Z4699,Z723,Z723⟩,⟨Z1789,(R Z5243 u48 48),Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R Z5668 u48 48),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R Z6812 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4824 u72 72) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1998,(R Z5423 u90 90),Z1998,Z1998⟩,⟨(R Z2778 u22 22),(R Z5755 u102 102),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3670,(R Z7077 u108 108),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7118 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u24 Z987 24),(R (R Z4829 u72 72) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2006,(R Z5428 u90 90),Z2006,Z2006⟩,⟨(R u63 Z2820 63),(R Z5760 u102 102),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3862,Z7635,(R Z273 u22 22)⟩,⟨Z1294,(R (R Z4894 u48 48) u72 72),Z1294,Z1294⟩,⟨Z2143,Z5497,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z5848 u48 48),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4400 u90 90),(R (R Z7750 u34 34) u98 98),(R u79 Z550 79)⟩,⟨Z1491,Z5147,Z1491,Z1491⟩,⟨Z2356,(R Z5571 u90 90),Z2356,Z2356⟩,⟨(R Z3226 u128 128),Z6336,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4716 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,(R Z5249 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R Z5677 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R Z6826 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3716,(R Z7330 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 Z1058 86),(R Z4846 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2033,(R Z5445 u102 102),Z2033,Z2033⟩,⟨(R u24 Z2875 24),Z5781,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3885,Z7659,(R u24 Z365 24)⟩,⟨Z1363,(R Z5064 u102 102),Z1363,Z1363⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5517 u48 48) u90 90),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3087,Z5903,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z621 15),Z4528,(R (R (R Z7766 u34 34) u98 98) u118 118),(R u15 Z621 15)⟩,⟨Z1519,(R Z5168 u48 48),Z1519,Z1519⟩,⟨Z2387,(R Z5599 u102 102),Z2387,Z2387⟩,⟨(R u127 Z3258 127),Z6532,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4765 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1835,(R Z5268 u102 102),Z1835,Z1835⟩,⟨Z2664,Z5712,Z2664,Z2664⟩,⟨Z3551,(R (R Z6854 u68 68) u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,Z7433,(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R Z4862 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5462,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2946 113),(R Z5801 u102 102),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4136 u90 90),(R (R Z7696 u34 34) u98 98),(R u65 Z440 65)⟩,⟨Z1394,Z5099,Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R Z5535 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z6056,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4588,(R (R Z7835 u108 108) u118 118),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5211,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5619 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R Z6557 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,(R Z5284 u102 102),Z1892,Z1892⟩,⟨Z2688,(R Z5728 u48 48),Z2688,Z2688⟩,⟨Z3591,(R (R Z6961 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3811,Z7581,(R u65 Z227 65)⟩,⟨Z1236,(R Z4878 u72 72),Z1236,Z1236⟩,⟨Z2115,(R Z5478 u102 102),Z2115,Z2115⟩,⟨Z2990,Z5820,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z486 76),(R Z4240 u48 48),(R (R Z7733 u34 34) u98 98),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),Z5128,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,(R (R Z5553 u90 90) u102 102),Z2326,Z2326⟩,⟨Z3175,(R (R Z6131 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z712,(R Z4660 u48 48),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5227 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z5655,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z6719 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z950,(R (R Z4813 u72 72) u90 90),Z950,Z950⟩,⟨Z1932,(R Z5307 u48 48),Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z5744,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R (R (R Z6999 u34 34) u98 98) u118 118),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R (R Z7130 u34 34) u98 98),(R u1 Z9 1)⟩,⟨(R u82 Z998 82),(R Z4833 u72 72),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2013,Z5432,Z2013,Z2013⟩,⟨(R u127 Z2837 127),Z5768,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3868,Z7642,Z300⟩,⟨Z1301,(R (R Z4898 u48 48) u72 72),Z1301,Z1301⟩,⟨Z2152,Z5502,Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R Z5853 u48 48),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4415 u90 90),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u79 Z557 79)⟩,⟨Z1497,Z5152,Z1497,Z1497⟩,⟨Z2366,(R (R Z5577 u48 48) u90 90),Z2366,Z2366⟩,⟨(R u63 Z3233 63),(R (R Z6411 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4731,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1812,Z5255,Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z5690,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R Z6838 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R (R Z7343 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z4850 u72 72) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2040,(R Z5450 u48 48),Z2040,Z2040⟩,⟨Z2891,Z5786,Z2891,Z2891⟩⟩,⟨⟨(R u24 Z370 24),(R Z3992 u72 72),Z7672,(R u24 Z370 24)⟩,⟨Z1369,Z5070,Z1369,Z1369⟩,⟨Z2193,(R Z5521 u90 90),Z2193,Z2193⟩,⟨Z3095,(R Z5987 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z646 79),(R Z4539 u48 48),(R Z7777 u108 108),(R u79 Z646 79)⟩,⟨Z1530,(R Z5174 u48 48),Z1530,Z1530⟩,⟨(R Z2396 u102 102),Z5603,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3262 127),(R (R Z6538 u34 34) u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4770 u72 72) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1839 u34 34),Z5272,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2671,Z5716,Z2671,Z2671⟩,⟨Z3561,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R (R Z7450 u34 34) u98 98),(R Z163 u12 12)⟩,⟨(R u24 Z1190 24),(R Z4866 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5466,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2955 113),(R Z5806 u102 102),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4156 u102 102),(R Z7713 u108 108),(R u65 Z449 65)⟩,⟨Z1399,(R Z5104 u90 90),Z1399,Z1399⟩,⟨Z2250,(R Z5539 u90 90),Z2250,Z2250⟩,⟨(R u63 Z3128 63),(R (R Z6063 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R (R Z4608 u48 48) u102 102),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5215,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u128 128),(R Z5624 u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3326,(R (R (R Z6562 u34 34) u98 98) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z4801 u72 72),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z1897,Z5290,Z1897,Z1897⟩,⟨Z2693,Z5732,Z2693,Z2693⟩,⟨Z3598,(R Z6977 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3827,(R (R Z7589 u34 34) u98 98),(R u65 Z238 65)⟩,⟨Z1273,(R Z4882 u72 72),Z1273,Z1273⟩,⟨Z2125,Z5482,Z2125,Z2125⟩,⟨Z3002,(R Z5828 u48 48),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z498 76),Z4332,(R (R Z7738 u34 34) u98 98),(R u76 Z498 76)⟩,⟨(R u76 Z1440 76),Z5135,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2330,(R (R Z5558 u90 90) u102 102),Z2330,Z2330⟩,⟨Z3196,Z6158,Z3196,Z3196⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5232 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z5659 u48 48),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z6730 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z961,(R (R (R Z4817 u72 72) u90 90) u102 102),Z961,Z961⟩,⟨Z1939,Z5311,Z1939,Z1939⟩,⟨Z2756,(R Z5748 u48 48),Z2756,Z2756⟩,⟨Z3654,(R Z7030 u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R (R Z7134 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4837 u72 72),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2022,Z5436,Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z5772,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R (R Z7646 u34 34) u98 98),(R u79 Z340 79)⟩,⟨(R Z1310 u18 18),(R Z4902 u72 72),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2168,Z5506,Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R Z5859 u48 48),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4456 u48 48),(R (R Z7758 u34 34) u98 98),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1503,(R Z5157 u102 102),Z1503,Z1503⟩,⟨(R Z2371 u48 48),(R (R Z5582 u48 48) u90 90),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3239 63),(R Z6443 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4755 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5259 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5699,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R (R Z6842 u34 34) u68 68) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R (R Z7356 u34 34) u98 98),Z88⟩,⟨Z1129,(R Z4854 u72 72),Z1129,Z1129⟩,⟨Z2049,Z5454,Z2049,Z2049⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z5790 u102 102),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4012 u72 72),(R (R Z7688 u34 34) u98 98),(R u1 Z408 1)⟩,⟨Z1376,Z5089,Z1376,Z1376⟩,⟨Z2215,(R Z5526 u90 90),Z2215,Z2215⟩,⟨Z3101,(R Z5995 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),(R Z4556 u102 102),Z7802,(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),(R Z5183 u48 48),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2400 u102 102),Z5607,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3268 63),(R (R Z6543 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4774 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5276,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2680,(R Z5720 u102 102),Z2680,Z2680⟩,⟨Z3569,(R (R Z6883 u68 68) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3773,Z7473,(R Z167 u12 12)⟩,⟨(R u24 Z1200 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2095,Z5470,Z2095,Z2095⟩,⟨Z2965,(R (R Z5811 u48 48) u102 102),Z2965,Z2965⟩⟩,⟨⟨Z459,Z4172,(R Z7724 u108 108),Z459⟩,⟨Z1407,(R Z5108 u90 90),Z1407,Z1407⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5544 u90 90),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u127 Z3152 127),Z6088,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4624,Z703,Z703⟩,⟨Z1644,Z5219,Z1644,Z1644⟩,⟨(R u49 Z2515 49),(R Z5639 u48 48),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R (R Z6567 u34 34) u98 98),Z3353,Z3353⟩⟩,⟨⟨Z934,(R Z4805 u72 72),Z934,Z934⟩,⟨Z1917,Z5296,Z1917,Z1917⟩,⟨Z2697,Z5736,Z2697,Z2697⟩,⟨Z3616,Z6991,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z249,Z3831,(R (R Z7593 u34 34) u98 98),Z249⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4886 u72 72),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2133,Z5488,Z2133,Z2133⟩,⟨Z3012,(R Z5833 u48 48),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z525 15),Z4348,(R (R Z7742 u34 34) u98 98),(R u15 Z525 15)⟩,⟨Z1453,(R Z5139 u102 102),Z1453,Z1453⟩,⟨Z2343,(R (R Z5562 u48 48) u90 90),Z2343,Z2343⟩,⟨Z3202,(R (R Z6255 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨Z720,Z4692,Z720,Z720⟩,⟨Z1786,Z5237,Z1786,Z1786⟩,⟨(R u49 Z2542 49),(R Z5663 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R (R Z6774 u68 68) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R Z967 u81 81),(R (R Z4821 u72 72) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1946 u34 34),(R Z5420 u90 90),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2775 u22 22),Z5752,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R (R Z7058 u34 34) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R Z7156 u118 118),(R u65 Z25 65)⟩,⟨(R u86 Z1051 86),(R Z4841 u72 72),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2028,Z5441,Z2028,Z2028⟩,⟨Z2855,Z5776,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R (R (R Z7650 u34 34) u98 98) u118 118),(R u79 Z346 79)⟩,⟨(R Z1314 u18 18),Z5060,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5510 u90 90),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3071,(R Z5869 u48 48),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4504,(R (R (R Z7762 u34 34) u98 98) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1510,(R Z5164 u102 102),Z1510,Z1510⟩,⟨Z2380,(R Z5586 u90 90),Z2380,Z2380⟩,⟨(R u127 Z3254 127),(R (R Z6494 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4759 u72 72) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1825,(R Z5264 u48 48),Z1825,Z1825⟩,⟨(R u113 Z2636 113),(R Z5708 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R (R (R (R Z6846 u34 34) u68 68) u98 98) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R (R Z7361 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1174,(R Z4858 u72 72),Z1174,Z1174⟩,⟨Z2062,Z5458,Z2062,Z2062⟩,⟨(R u49 Z2921 49),(R Z5796 u102 102),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4032 u72 72),(R (R (R Z7692 u34 34) u98 98) u108 108),(R u1 Z423 1)⟩,⟨Z1389,(R Z5093 u102 102),Z1389,Z1389⟩,⟨Z2235,(R Z5531 u90 90),Z2235,Z2235⟩,⟨(R Z3119 u128 128),Z6032,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z669,Z4572,(R Z7826 u108 108),Z669⟩,⟨(R Z1549 u90 90),Z5192,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5613 u48 48),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R (R Z6551 u34 34) u98 98) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4778 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5280 u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2684,(R Z5724 u102 102),Z2684,Z2684⟩,⟨Z3575,(R (R Z6922 u34 34) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3797,Z7571,(R u1 Z213 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4874 u72 72) u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2108,(R Z5474 u102 102),Z2108,Z2108⟩,⟨Z2984,(R Z5815 u102 102),Z2984,Z2984⟩⟩,⟨⟨Z478,Z4188,Z7729,Z478⟩,⟨(R u76 Z1426 76),(R Z5114 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2316,(R Z5549 u90 90),Z2316,Z2316⟩,⟨(R u127 Z3163 127),Z6122,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5223 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2524 49),Z5650,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z6621 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z940,(R (R Z4809 u48 48) u72 72),Z940,Z940⟩,⟨(R Z1922 u102 102),(R Z5303 u48 48),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),Z5740,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R (R Z6995 u34 34) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3858,(R Z7613 u108 108),(R Z268 u22 22)⟩,⟨(R Z1287 u81 81),(R (R Z4890 u48 48) u72 72),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2137,Z5492,Z2137,Z2137⟩,⟨(R Z3016 u90 90),Z5840,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4360,(R (R (R Z7746 u34 34) u98 98) u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,Z5143,Z1471,Z1471⟩,⟨Z2348,(R Z5567 u90 90),Z2348,Z2348⟩,⟨Z3213,Z6308,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4700,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,Z5244,Z1791,Z1791⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5669,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3455,(R Z6818 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4825 u72 72) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1999,(R Z5424 u90 90),Z1999,Z1999⟩,⟨(R Z2779 u22 22),(R Z5756 u102 102),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3671,(R (R Z7097 u34 34) u98 98),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,Z7121,(R u1 Z6 1)⟩,⟨(R u24 Z988 24),(R Z4830 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2007,(R Z5429 u90 90),Z2007,Z2007⟩,⟨(R u63 Z2823 63),Z5762,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3863,(R Z7638 u108 108),(R u86 Z281 86)⟩,⟨Z1295,(R Z4895 u72 72),Z1295,Z1295⟩,⟨Z2146,Z5498,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z5849 u48 48),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4408 u48 48) u90 90),(R (R Z7751 u34 34) u98 98),(R u79 Z551 79)⟩,⟨Z1494,(R Z5148 u102 102),Z1494,Z1494⟩,⟨Z2357,(R (R Z5573 u48 48) u90 90),Z2357,Z2357⟩,⟨(R (R Z3227 u118 118) u128 128),(R Z6344 u118 118),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4720 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,Z5250,Z1800,Z1800⟩,⟨(R u49 Z2606 49),(R Z5678 u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3463,(R Z6828 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R Z7338 u108 108),Z35⟩,⟨Z1063,(R Z4847 u72 72),Z1063,Z1063⟩,⟨Z2034,Z5446,Z2034,Z2034⟩,⟨(R u24 Z2877 24),(R Z5783 u48 48),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z366,Z3886,Z7660,Z366⟩,⟨Z1364,Z5066,Z1364,Z1364⟩,⟨Z2189,(R Z5518 u90 90),Z2189,Z2189⟩,⟨Z3091,(R (R Z5915 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z622 15),Z4532,(R (R Z7767 u34 34) u98 98),(R u15 Z622 15)⟩,⟨(R Z1522 u22 22),Z5169,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2390,Z5600,Z2390,Z2390⟩,⟨(R u127 Z3259 127),(R (R Z6534 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4766 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1836,Z5269,Z1836,Z1836⟩,⟨Z2665,(R Z5713 u48 48),Z2665,Z2665⟩,⟨Z3553,(R (R Z6864 u68 68) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3746,(R (R Z7434 u34 34) u98 98),(R Z139 u68 68)⟩,⟨(R u24 Z1187 24),(R Z4863 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5463,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2947 113),(R Z5802 u102 102),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,Z7704,(R u65 Z441 65)⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨Z2241,(R Z5536 u90 90),Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6059,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z692,(R Z4596 u102 102),(R Z7843 u108 108),Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5212,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2495,(R (R Z5621 u48 48) u102 102),Z2495,Z2495⟩,⟨Z3323,(R (R Z6558 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z5285,Z1893,Z1893⟩,⟨Z2690,Z5729,Z2690,Z2690⟩,⟨Z3593,Z6971,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3814,(R Z7583 u108 108),(R u65 Z232 65)⟩,⟨Z1239,(R (R Z4879 u48 48) u72 72),Z1239,Z1239⟩,⟨Z2116,(R Z5479 u102 102),Z2116,Z2116⟩,⟨Z2992,Z5822,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z489 76),Z4244,(R (R Z7734 u34 34) u98 98),(R u76 Z489 76)⟩,⟨(R u76 Z1437 76),(R Z5129 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2327,(R (R (R Z5555 u48 48) u90 90) u102 102),Z2327,Z2327⟩,⟨Z3177,(R (R Z6132 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨Z713,Z4664,Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5228 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z5656,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R (R Z6721 u34 34) u68 68) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z951,(R (R Z4814 u72 72) u90 90),Z951,Z951⟩,⟨Z1933,(R Z5308 u48 48),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z5745,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R (R Z7000 u34 34) u98 98),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R (R Z7131 u34 34) u98 98),(R u1 Z12 1)⟩,⟨(R u82 Z1000 82),(R (R Z4834 u48 48) u72 72),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2015,Z5433,Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z5769,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R (R Z7643 u34 34) u98 98),(R u15 Z308 15)⟩,⟨Z1304,(R (R Z4899 u48 48) u72 72),Z1304,Z1304⟩,⟨Z2155,(R Z5503 u48 48),Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z5856,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4416 u90 90),(R (R Z7755 u34 34) u98 98),(R u76 Z594 76)⟩,⟨Z1499,(R Z5153 u48 48),Z1499,Z1499⟩,⟨Z2367,(R Z5578 u90 90),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R (R Z6412 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4751 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1813,Z5256,Z1813,Z1813⟩,⟨(R u113 Z2622 113),Z5692,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R (R (R Z6839 u34 34) u68 68) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,Z7352,(R u65 Z66 65)⟩,⟨(R u86 Z1110 86),(R Z4851 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2042,Z5451,Z2042,Z2042⟩,⟨(R (R Z2906 u118 118) u128 128),Z5787,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z3993 u72 72) u90 90),(R (R Z7680 u108 108) u118 118),(R u24 Z372 24)⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨Z2210,(R Z5522 u90 90),Z2210,Z2210⟩,⟨Z3096,(R (R (R Z5990 u34 34) u68 68) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z647 79),(R Z4540 u48 48),Z7779,(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),Z5175,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2397,(R Z5604 u48 48),Z2397,Z2397⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z6539 u34 34) u98 98),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z758,(R Z4771 u72 72),Z758,Z758⟩,⟨Z1843,(R Z5273 u48 48),Z1843,Z1843⟩,⟨Z2673,(R Z5717 u102 102),Z2673,Z2673⟩,⟨Z3563,(R Z6878 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z164,Z3765,(R (R (R Z7451 u34 34) u98 98) u118 118),Z164⟩,⟨(R u24 Z1191 24),(R Z4867 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R (R Z5807 u48 48) u102 102),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4160,Z7715,(R u65 Z450 65)⟩,⟨Z1401,(R Z5105 u90 90),Z1401,Z1401⟩,⟨Z2256,(R Z5540 u90 90),Z2256,Z2256⟩,⟨(R u63 Z3139 63),(R (R Z6064 u34 34) u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z696,(R Z4612 u102 102),Z696,Z696⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5628 u48 48),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3327,(R (R (R Z6563 u34 34) u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4802 u72 72),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1911,Z5291,Z1911,Z1911⟩,⟨Z2694,Z5733,Z2694,Z2694⟩,⟨Z3613,Z6981,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3828,(R (R Z7590 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1274,(R Z4883 u72 72),Z1274,Z1274⟩,⟨Z2128,(R Z5484 u48 48),Z2128,Z2128⟩,⟨Z3003,Z5829,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z500 76),(R Z4336 u102 102),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u76 Z500 76)⟩,⟨(R Z1442 u90 90),Z5136,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2338,(R Z5559 u90 90),Z2338,Z2338⟩,⟨Z3197,(R Z6164 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z717,(R Z4680 u48 48),Z717,Z717⟩,⟨Z1765,(R Z5233 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z5660,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R (R (R Z6738 u34 34) u68 68) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z964 u81 81),(R (R Z4818 u72 72) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1940,Z5312,Z1940,Z1940⟩,⟨Z2761,(R Z5749 u48 48),Z2761,Z2761⟩,⟨Z3656,(R Z7032 u118 118),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R (R (R Z7135 u34 34) u98 98) u118 118),(R u65 Z21 65)⟩,⟨Z1023,(R Z4838 u72 72),Z1023,Z1023⟩,⟨Z2024,Z5437,Z2024,Z2024⟩,⟨(R u127 Z2849 127),Z5773,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R (R (R Z7647 u34 34) u98 98) u108 108),(R u79 Z341 79)⟩,⟨Z1311,(R Z4903 u72 72),Z1311,Z1311⟩,⟨Z2169,Z5507,Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z5863 u48 48),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4460,(R (R (R Z7759 u34 34) u98 98) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1504,(R Z5159 u102 102),Z1504,Z1504⟩,⟨Z2375,(R (R Z5583 u48 48) u90 90),Z2375,Z2375⟩,⟨(R u63 Z3241 63),(R Z6444 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4756 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z5700,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R (R (R (R Z6843 u34 34) u68 68) u98 98) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R (R Z7357 u34 34) u98 98) u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z1130 24),(R (R Z4855 u48 48) u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2051 u48 48),(R Z5455 u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z5791 u102 102),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4016 u72 72) u102 102),(R (R Z7689 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨Z2229,(R (R Z5528 u48 48) u90 90),Z2229,Z2229⟩,⟨Z3106,(R Z6000 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),Z4560,(R Z7806 u118 118),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R Z5187 u48 48),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2401,(R Z5608 u102 102),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z6546 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4775 u72 72) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5277 u102 102),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2681,(R (R Z5721 u48 48) u102 102),Z2681,Z2681⟩,⟨Z3570,(R (R Z6891 u34 34) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3774,Z7567,Z194⟩,⟨(R u24 Z1201 24),(R (R Z4871 u72 72) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2104,Z5471,Z2104,Z2104⟩,⟨Z2977,(R (R Z5812 u48 48) u102 102),Z2977,Z2977⟩⟩,⟨⟨Z465,(R Z4176 u48 48),(R Z7726 u108 108),Z465⟩,⟨Z1409,(R (R Z5111 u48 48) u90 90),Z1409,Z1409⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5545 u90 90),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u127 Z3153 127),(R Z6096 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4628,Z704,Z704⟩,⟨(R Z1653 u88 88),Z5220,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2519 49),Z5641,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3355,(R (R Z6568 u34 34) u98 98),Z3355,Z3355⟩⟩,⟨⟨Z935,(R Z4806 u72 72),Z935,Z935⟩,⟨(R Z1918 u102 102),Z5297,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2698,Z5737,Z2698,Z2698⟩,⟨Z3617,(R (R Z6992 u34 34) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z256,Z3842,(R (R Z7594 u34 34) u98 98),Z256⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4887 u72 72),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2134,Z5489,Z2134,Z2134⟩,⟨(R Z3013 u90 90),(R Z5834 u48 48),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4353 u48 48),(R (R (R Z7743 u34 34) u98 98) u108 108),(R u15 Z529 15)⟩,⟨Z1468,Z5140,Z1468,Z1468⟩,⟨Z2344,(R Z5563 u90 90),Z2344,Z2344⟩,⟨Z3203,(R (R Z6256 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z721,(R Z4693 u48 48),Z721,Z721⟩,⟨Z1787,(R Z5238 u102 102),Z1787,Z1787⟩,⟨(R u49 Z2543 49),Z5665,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z6775 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R Z969 u81 81),(R (R (R Z4822 u48 48) u72 72) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1948,(R Z5421 u90 90),Z1948,Z1948⟩,⟨(R Z2776 u22 22),(R Z5753 u102 102),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3666,(R Z7063 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,Z7157,(R u65 Z28 65)⟩,⟨(R u86 Z1052 86),(R Z4842 u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,Z5442,Z2029,Z2029⟩,⟨Z2859,Z5778,Z2859,Z2859⟩⟩,⟨⟨(R Z349 u72 72),Z3882,(R (R Z7651 u34 34) u98 98),(R Z349 u72 72)⟩,⟨Z1341,Z5061,Z1341,Z1341⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5511 u90 90),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3080,(R Z5870 u48 48),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4516,(R (R Z7763 u34 34) u98 98),Z618⟩,⟨Z1512,Z5165,Z1512,Z1512⟩,⟨Z2381,Z5587,Z2381,Z2381⟩,⟨(R u127 Z3255 127),(R (R Z6495 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4760 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1826,Z5265,Z1826,Z1826⟩,⟨Z2645,Z5709,Z2645,Z2645⟩,⟨Z3545,(R (R (R Z6847 u34 34) u68 68) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7392,(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R (R Z4859 u72 72) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2064,Z5459,Z2064,Z2064⟩,⟨(R u49 Z2932 49),(R Z5797 u102 102),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4036 u48 48) u72 72),(R (R Z7693 u34 34) u98 98),(R u1 Z426 1)⟩,⟨Z1390,Z5095,Z1390,Z1390⟩,⟨(R Z2236 u108 108),(R Z5532 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6040,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z671,(R Z4576 u48 48),Z7829,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5208 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5614,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R (R Z6552 u34 34) u98 98) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4779 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R Z5281 u48 48) u102 102),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨Z2685,Z5725,Z2685,Z2685⟩,⟨Z3578,(R Z6930 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R Z7573 u108 108),(R u65 Z221 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4875 u72 72) u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2109,(R Z5475 u102 102),Z2109,Z2109⟩,⟨Z2986,(R Z5816 u102 102),Z2986,Z2986⟩⟩,⟨⟨(R Z481 u12 12),Z4196,(R Z7730 u118 118),(R Z481 u12 12)⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨Z2317,(R Z5550 u90 90),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6126,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4652,Z708,Z708⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5224 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2525 113),Z5652,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,(R Z6696 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z941,(R Z4810 u72 72),Z941,Z941⟩,⟨Z1923,Z5304,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z5741,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R (R (R Z6996 u34 34) u98 98) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3859,Z7615,(R Z270 u22 22)⟩,⟨Z1289,(R Z4891 u72 72),Z1289,Z1289⟩,⟨Z2139,Z5493,Z2139,Z2139⟩,⟨(R Z3017 u90 90),(R Z5843 u48 48),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4364,(R (R Z7747 u34 34) u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,(R Z5144 u48 48),Z1479,Z1479⟩,⟨Z2353,(R (R Z5568 u48 48) u90 90),Z2353,Z2353⟩,⟨Z3222,(R (R Z6310 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,Z5245,Z1796,Z1796⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5671,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3456,(R (R (R Z6819 u34 34) u68 68) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z977 24),(R Z4826 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2001,(R Z5425 u90 90),Z2001,Z2001⟩,⟨Z2806,(R (R Z5757 u48 48) u102 102),Z2806,Z2806⟩,⟨Z3672,Z7100,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R (R Z7128 u34 34) u98 98),(R u1 Z7 1)⟩,⟨(R u24 Z989 24),(R Z4831 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2009,(R Z5430 u90 90),Z2009,Z2009⟩,⟨(R u63 Z2826 63),(R Z5764 u48 48),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3864,Z7640,(R u86 Z290 86)⟩,⟨Z1298,(R Z4896 u72 72),Z1298,Z1298⟩,⟨Z2148,(R Z5499 u48 48),Z2148,Z2148⟩,⟨(R u127 Z3045 127),Z5850,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4409 u90 90),(R (R (R Z7752 u34 34) u98 98) u118 118),(R u79 Z555 79)⟩,⟨Z1495,Z5150,Z1495,Z1495⟩,⟨Z2358,(R Z5574 u90 90),Z2358,Z2358⟩,⟨(R (R Z3229 u118 118) u128 128),Z6407,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z734 15),Z4721,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1801,Z5251,Z1801,Z1801⟩,⟨(R u49 Z2609 49),(R Z5679 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R (R Z6829 u34 34) u68 68) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7340,(R u1 Z36 1)⟩,⟨(R Z1075 u81 81),(R Z4848 u72 72),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2036,Z5447,Z2036,Z2036⟩,⟨(R u24 Z2878 24),(R Z5784 u48 48),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z367 24),(R Z3980 u72 72),Z7670,(R u24 Z367 24)⟩,⟨Z1366,Z5068,Z1366,Z1366⟩,⟨Z2191,(R Z5519 u90 90),Z2191,Z2191⟩,⟨Z3093,(R Z5956 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),Z4536,(R (R (R Z7768 u34 34) u98 98) u118 118),(R u15 Z634 15)⟩,⟨(R Z1525 u22 22),Z5171,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2393,Z5601,Z2393,Z2393⟩,⟨(R u127 Z3260 127),(R (R Z6535 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4767 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1837,Z5270,Z1837,Z1837⟩,⟨Z2667,Z5714,Z2667,Z2667⟩,⟨Z3557,(R Z6866 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z160,Z3747,(R (R Z7446 u34 34) u98 98),Z160⟩,⟨(R u24 Z1188 24),(R (R Z4864 u48 48) u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5464 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z5803 u48 48) u102 102),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4148,Z7705,(R u65 Z446 65)⟩,⟨Z1396,Z5101,Z1396,Z1396⟩,⟨Z2244,(R Z5537 u90 90),Z2244,Z2244⟩,⟨(R u63 Z3126 63),Z6060,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z693,(R Z4600 u102 102),(R (R Z7844 u108 108) u118 118),Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5213 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5622 u102 102),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3324,(R (R Z6559 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z4799 u72 72) u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1894,Z5287,Z1894,Z1894⟩,⟨Z2691,Z5730,Z2691,Z2691⟩,⟨Z3595,(R (R Z6972 u34 34) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3817,Z7585,(R u65 Z233 65)⟩,⟨Z1259,(R Z4880 u72 72),Z1259,Z1259⟩,⟨Z2121,(R Z5480 u102 102),Z2121,Z2121⟩,⟨Z2994,Z5823,Z2994,Z2994⟩⟩,⟨⟨Z492,Z4328,(R (R (R Z7736 u34 34) u98 98) u108 108),Z492⟩,⟨Z1438,Z5132,Z1438,Z1438⟩,⟨Z2328,(R (R Z5556 u90 90) u102 102),Z2328,Z2328⟩,⟨Z3194,Z6140,Z3194,Z3194⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5229 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z5657,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z6728 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z952,(R (R Z4815 u72 72) u90 90),Z952,Z952⟩,⟨Z1934,(R Z5309 u48 48),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z5746,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7011 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R (R (R Z7132 u34 34) u98 98) u108 108),(R u1 Z18 1)⟩,⟨Z1005,(R Z4835 u72 72),Z1005,Z1005⟩,⟨Z2016,(R Z5434 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z5770 u48 48),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R (R Z7644 u34 34) u98 98),(R u15 Z309 15)⟩,⟨Z1307,(R (R Z4900 u48 48) u72 72),Z1307,Z1307⟩,⟨(R Z2157 u34 34),(R Z5504 u48 48),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u127 Z3056 127),(R Z5857 u48 48),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4419 u90 90),(R (R Z7756 u34 34) u98 98),(R u76 Z603 76)⟩,⟨Z1500,Z5154,Z1500,Z1500⟩,⟨Z2368,(R Z5579 u90 90),Z2368,Z2368⟩,⟨(R u63 Z3237 63),Z6436,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4753 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z5257,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z5693,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R (R (R Z6840 u34 34) u68 68) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3726,(R (R Z7354 u34 34) u98 98),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z4852 u72 72),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2043,Z5452,Z2043,Z2043⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),Z5788,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z375,(R (R Z3996 u72 72) u90 90),(R Z7681 u108 108),Z375⟩,⟨Z1371,Z5072,Z1371,Z1371⟩,⟨Z2212,(R (R Z5523 u90 90) u102 102),Z2212,Z2212⟩,⟨Z3097,(R (R (R Z5991 u34 34) u68 68) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R Z7788 u108 108),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),Z5178,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2398 u102 102),Z5605,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z6540 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4772 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1844 u34 34),Z5274,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2678,(R Z5718 u102 102),Z2678,Z2678⟩,⟨Z3564,(R (R Z6881 u68 68) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3767,(R Z7469 u108 108),(R Z165 u12 12)⟩,⟨(R u24 Z1192 24),(R (R Z4868 u72 72) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2084,Z5468,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z5808 u102 102),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4164,(R Z7716 u118 118),(R u65 Z452 65)⟩,⟨Z1403,(R (R Z5106 u90 90) u102 102),Z1403,Z1403⟩,⟨(R Z2263 u48 48),(R Z5541 u90 90),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u63 Z3140 63),Z6068,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z697,(R Z4616 u102 102),Z697,Z697⟩,⟨(R u24 Z1617 24),Z5217,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2510 49),Z5635,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R (R (R Z6564 u34 34) u98 98) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z917,(R Z4803 u72 72),Z917,Z917⟩,⟨Z1912,(R Z5294 u48 48),Z1912,Z1912⟩,⟨Z2695,(R Z5734 u48 48),Z2695,Z2695⟩,⟨Z3614,(R (R Z6982 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z244,Z3829,(R (R Z7591 u34 34) u98 98),Z244⟩,⟨Z1277,(R Z4884 u72 72),Z1277,Z1277⟩,⟨Z2130,Z5486,Z2130,Z2130⟩,⟨Z3005,Z5831,Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),Z4343,(R (R Z7740 u34 34) u98 98),(R Z510 u90 90)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨Z2339,(R Z5560 u90 90),Z2339,Z2339⟩,⟨Z3200,Z6252,Z3200,Z3200⟩⟩,⟨⟨Z718,Z4684,Z718,Z718⟩,⟨Z1770,(R Z5234 u90 90),Z1770,Z1770⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5661,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,(R Z6767 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z4819 u72 72) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1944,(R Z5418 u90 90),Z1944,Z1944⟩,⟨Z2765,Z5750,Z2765,Z2765⟩,⟨Z3661,Z7035,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R (R Z7136 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R Z4839 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2025,(R Z5439 u48 48),Z2025,Z2025⟩,⟨(R u127 Z2850 127),Z5774,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R (R Z7648 u34 34) u98 98),(R u79 Z343 79)⟩,⟨(R Z1312 u18 18),Z5058,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2172,Z5508,Z2172,Z2172⟩,⟨(R u127 Z3063 127),(R Z5864 u48 48),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4472,(R (R (R Z7760 u34 34) u98 98) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1506,(R (R Z5161 u48 48) u102 102),Z1506,Z1506⟩,⟨Z2377,(R Z5584 u90 90),Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R (R Z6454 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4757 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1823,Z5262,Z1823,Z1823⟩,⟨(R u113 Z2634 113),(R Z5704 u48 48),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R (R Z6844 u34 34) u68 68) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R Z7359 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1167,(R Z4856 u72 72),Z1167,Z1167⟩,⟨(R Z2052 u48 48),Z5456,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2912,(R (R Z5792 u48 48) u102 102),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4024 u72 72),(R (R Z7690 u34 34) u98 98),(R u1 Z414 1)⟩,⟨Z1387,Z5091,Z1387,Z1387⟩,⟨Z2230,(R Z5529 u90 90),Z2230,Z2230⟩,⟨Z3112,(R (R Z6011 u68 68) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),Z4564,(R Z7824 u108 108),(R u79 Z659 79)⟩,⟨Z1542,(R Z5189 u48 48),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5610,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z6547 u34 34) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4776 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5278 u102 102),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2682,(R Z5722 u102 102),Z2682,Z2682⟩,⟨Z3572,(R Z6896 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3793,(R (R Z7568 u34 34) u98 98),(R u1 Z200 1)⟩,⟨(R u24 Z1202 24),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2105,Z5472,Z2105,Z2105⟩,⟨Z2978,(R (R Z5813 u48 48) u102 102),Z2978,Z2978⟩⟩,⟨⟨Z466,Z4180,Z7727,Z466⟩,⟨Z1412,(R Z5112 u90 90),Z1412,Z1412⟩,⟨Z2295,(R (R Z5547 u48 48) u90 90),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6100,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,(R Z4636 u48 48),Z705,Z705⟩,⟨(R (R Z1654 u88 88) u128 128),Z5221,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2521 49),(R Z5643 u48 48),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3357,(R Z6583 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z938,(R Z4807 u72 72),Z938,Z938⟩,⟨(R Z1919 u102 102),(R Z5299 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2699,Z5738,Z2699,Z2699⟩,⟨Z3618,(R (R Z6993 u34 34) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z258,Z3848,(R (R (R Z7595 u34 34) u98 98) u118 118),Z258⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4888 u72 72),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2135,(R Z5490 u48 48),Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z5838,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4355 u48 48),(R (R Z7744 u34 34) u98 98),(R u15 Z530 15)⟩,⟨Z1469,Z5141,Z1469,Z1469⟩,⟨Z2345,(R Z5564 u90 90),Z2345,Z2345⟩,⟨Z3209,Z6280,Z3209,Z3209⟩⟩,⟨⟨Z722,(R Z4696 u48 48),Z722,Z722⟩,⟨Z1788,Z5240,Z1788,Z1788⟩,⟨(R u49 Z2546 49),Z5666,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R (R (R Z6808 u34 34) u68 68) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z970,(R (R Z4823 u72 72) u90 90),Z970,Z970⟩,⟨Z1977,(R (R Z5422 u90 90) u102 102),Z1977,Z1977⟩,⟨(R Z2777 u22 22),(R Z5754 u102 102),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3668,(R Z7066 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R Z7170 u118 118),(R u65 Z30 65)⟩,⟨(R u86 Z1053 86),(R Z4843 u72 72),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2030,Z5443,Z2030,Z2030⟩,⟨Z2871,(R Z5779 u48 48),Z2871,Z2871⟩⟩,⟨⟨(R u24 Z356 24),Z3883,Z7653,(R u24 Z356 24)⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5514 u90 90),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3085,Z5872,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z619 15),(R Z4520 u102 102),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u15 Z619 15)⟩,⟨Z1513,Z5166,Z1513,Z1513⟩,⟨Z2384,Z5596,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z6520,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4762 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1827,Z5266,Z1827,Z1827⟩,⟨Z2647,Z5710,Z2647,Z2647⟩,⟨Z3546,(R Z6849 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R (R Z7413 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R Z4860 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2073,(R Z5460 u48 48),Z2073,Z2073⟩,⟨(R u113 Z2940 113),(R (R Z5798 u48 48) u102 102),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4040 u72 72),(R (R Z7694 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1392,Z5096,Z1392,Z1392⟩,⟨(R Z2237 u108 108),(R (R Z5533 u90 90) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3122 u108 108) u128 128),Z6044,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z682,Z4580,(R Z7830 u118 118),Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5209,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5615,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R (R Z6555 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4780 u48 48) u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,(R Z5282 u102 102),Z1871,Z1871⟩,⟨Z2686,Z5726,Z2686,Z2686⟩,⟨Z3579,Z6931,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,(R (R Z7578 u34 34) u98 98),(R u65 Z225 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4876 u72 72),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2110,(R Z5476 u102 102),Z2110,Z2110⟩,⟨Z2987,Z5818,Z2987,Z2987⟩⟩,⟨⟨(R Z483 u12 12),Z4212,Z7731,(R Z483 u12 12)⟩,⟨(R u76 Z1428 76),Z5121,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2318,(R (R Z5551 u90 90) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6127,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,Z4656,Z709,Z709⟩,⟨Z1659,(R Z5225 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2526 113),Z5653,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z6700,Z3375,Z3375⟩⟩,⟨⟨Z948,(R Z4811 u72 72),Z948,Z948⟩,⟨Z1927,Z5305,Z1927,Z1927⟩,⟨(R u113 Z2738 113),Z5742,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R (R Z6997 u34 34) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z271 u22 22),Z3860,Z7617,(R Z271 u22 22)⟩,⟨Z1291,(R Z4892 u72 72),Z1291,Z1291⟩,⟨Z2140,(R Z5495 u48 48),Z2140,Z2140⟩,⟨Z3018,Z5844,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4388 u90 90) u102 102),(R (R Z7748 u34 34) u98 98),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,Z5145,Z1480,Z1480⟩,⟨Z2354,(R Z5569 u90 90),Z2354,Z2354⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z6311 u34 34) u98 98),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,Z5247,Z1797,Z1797⟩,⟨Z2594,(R Z5673 u102 102),Z2594,Z2594⟩,⟨Z3458,(R Z6822 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z978,(R Z4827 u72 72),Z978,Z978⟩,⟨Z2002,(R Z5426 u90 90),Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R Z5758 u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3675,(R (R Z7108 u34 34) u98 98),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38306 ok38306)
