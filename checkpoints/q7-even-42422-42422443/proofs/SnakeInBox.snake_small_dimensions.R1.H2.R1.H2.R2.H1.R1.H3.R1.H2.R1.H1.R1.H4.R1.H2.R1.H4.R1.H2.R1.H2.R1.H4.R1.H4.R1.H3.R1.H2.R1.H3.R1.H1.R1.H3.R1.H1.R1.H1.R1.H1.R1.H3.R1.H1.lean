import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 972878680488017976) (lf 57349)) (node (lf 6509830161) (lf 13087211604) (lf 6509830161) (lf 6509830161)) (node (lf 120959836651660) (lf 117659958689846) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 14765514844) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3539313) (lf 1098989367538090058) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 9297969740255699828752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076869) (lf 7084387489496965791790) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 74772159971336) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 13087211544) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 98961684070424) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 1080963974181027894) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 945837291111759892) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 16912449603) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 810733701276532764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 9298239990318203011150) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 14496235590) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3162451) (lf 107757508788284) (lf 1335443)) (node (lf 100617059360903) (lf 131952335061104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 109964048269376) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242064) (lf 7248535612) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 1099005860212703312) (lf 1206973497100812292)) (node (lf 64325255864371) (lf 900799098364952592) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 8855274923874838855732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 127552744914956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840614172431630340) (lf 981874339434151964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 1080969471201902616) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 1135009369001230394) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 972858890620960788) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 878304194132918326) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 8855301932278463594524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1135026961187078234) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 134155988795496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3473755) (lf 107757508804676) (lf 882786900221427845)) (node (lf 15772115115) (lf 85771570872336) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078722576) (lf 13825114190) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443662547) (lf 115455969452114) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286285) (lf 9663963152) (lf 1286285) (lf 1286285)) (node (lf 134152566751380) (lf 1080943083460100112) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348761) (lf 8855364995867386429492) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 9002983962463372509196) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 12482723875) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311925) (lf 117654187327512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1135012667535917120) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 11945869362) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489035404) (lf 981886984287633466) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729796874249) (lf 981870488727535644) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033582820) (lf 9396019212) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309875) (lf 8560118005998136262698) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 7969939303522319876164) (lf 40133852274697)) (node (lf 96218744414351) (lf 105562780467216) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361344659) (lf 14630518874) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389300) (lf 127552476479496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361898509) (lf 1135014318145765392) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 13825064984) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376776) (lf 864791189650931766) (lf 14564376776) (lf 14564376776)) (node (lf 68727329235005) (lf 828743700665794580) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846101) (lf 14362001475) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 113260167282716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1080973869248675912) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 573500) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 109964249792584) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 138550143057966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498567338) (lf 516156) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375425) (lf 1044936275599523896) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 8117513249515194957880) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 117660831187030) (lf 12953329809) (lf 12953329809)) (node (lf 14765555852) (lf 12214796342) (lf 14765555852) (lf 14765555852)) (node (lf 16040943823) (lf 1564780) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3309941) (lf 8560262138778398425162) (lf 9597722763)) (node (lf 102816485367955) (lf 7084387473004291375120) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972254741) (lf 900815589428756526) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 1044909887320621064) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 98964099989528) (lf 105565532897460) (lf 105565532897460)) (node (lf 138003407855771) (lf 864793389479493690) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 7748542319452104507412) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 107214061338670) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 7084369465202851627036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 8053850196) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 118760812511306) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3424597) (lf 111056043720764) (lf 872488965)) (node (lf 1035927981531652258) (lf 702640708586242064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843434569) (lf 119859653066816) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952553) (lf 990899676537126980) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940491) (lf 3359103) (lf 9003002015344788996178) (lf 9731940491)) (node (lf 33538930286613) (lf 9298086833846011674640) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 864790090139303988) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 7969822179145682452492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733704834072708) (lf 1080971123422527516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855786745484361882) (lf 109956800512024) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556701) (lf 900825486644019264) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 11140562982) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 963877534855512118) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 900805693018800156) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1564767) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 7231952430489609371686) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 1044942872669372484) (lf 4764803079)) (node (lf 1392780) (lf 7379400270195359711248) (lf 1392780) (lf 1392780)) (node (lf 50033483997203) (lf 13825409102) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 118754504335448) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 783712100156669976) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1080962874132299828) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315739) (lf 107762072190996) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 12885426211) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 119853210615832) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 927851482454802504) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 12348522552) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 1080966176089964602) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 1080949680529866780) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033566408) (lf 972854491702034444) (lf 131957033566408) (lf 131957033566408)) (node (lf 3424567) (lf 972870985248866346) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499207) (lf 3309929) (lf 8560262135479863541828) (lf 110510650499207)) (node (lf 1433745) (lf 117657408552976) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 16107044960) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187076642734132) (lf 828737103596027912) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035389081661512728588) (lf 548888) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 786456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777864) (lf 7600959378354602573878) (lf 1777864) (lf 1777864)) (node (lf 114852675792889672658288700) (lf 8560117993903508357140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252196339615170568) (lf 786467) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1597507) (lf 10469769244) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 14496235580) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 981897981551394894) (lf 1564823) (lf 1564823)) (node (lf 15772278987) (lf 109963242962996) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 13154115652) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 882806687403638840) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 972878681830260792) (lf 1335429)) (node (lf 352291) (lf 119859854442586) (lf 352291) (lf 352291)) (node (lf 44535523106831) (lf 113262180548666) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 828755794152849450) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3424633) (lf 1098993765584617552) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 7600923328666862616592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 6863008549512073887796) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 81373255860236) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 100061195714584) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 102261024522298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 972858889278717972) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 837755298235498524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 981902372954128470) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 15570108496) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 7248412732) (lf 4630618117)) (node (lf 1400875) (lf 864770297587499024) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 138551351017536) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255348851) (lf 115455096930374) (lf 8255348851) (lf 8255348851))) (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966136882) (lf 1134986279256752144) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568621101206) (lf 9298023803242437673012) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8389615731) (lf 972854491232124940) (lf 8389615731) (lf 8389615731))) (node (node (lf 810733704834072708) (lf 13087653934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 109959216431128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 927847084408291392) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 127554489745446) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 1080963977066709046) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852101) (lf 927827291588378652) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642341) (lf 882780300131205128) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 9002956955159259398182) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 7969903274725300846660) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 702640713149677584) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026183699) (lf 16107044948) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 666607517010395144) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 927848735286345744) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 1080949679992307736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972287513) (lf 9298140896832749518900) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846119099) (lf 127553281785876) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 131949449314328) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 109957605916744) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 12348686392) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 1135014320964337722) (lf 188431) (lf 188431)) (node (lf 127556839309448) (lf 102266258800686) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742795) (lf 81370236370964) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1098976173398392882) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3260781) (lf 115454224498758) (lf 900799099506311300)) (node (lf 1974465) (lf 9664659472) (lf 1974465) (lf 1974465)) (node (lf 64327403610195) (lf 138554572243056) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513980596) (lf 882780298319200264) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940489) (lf 105564055535640) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 810743593928343576) (lf 31339772813337) (lf 31339772813337)) (node (lf 50033349713947) (lf 927841585239539766) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 972858889278554132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378259) (lf 16107462768) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 6641611578635998052380) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 963883576398102606) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 16375513148) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 117658683621460) (lf 2214830105) (lf 2214830105)) (node (lf 15772246155) (lf 12080382004) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441600868452) (lf 13556768842) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195205) (lf 8560172056890246201400) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 9003002001051137835064) (lf 1335431)) (node (lf 1466531) (lf 10939727968) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 12483035194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 101161445752888) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1098997064119550032) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 864770301345923088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400518164) (lf 8855256909476329340980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295481) (lf 9395732492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46731190542357) (lf 927848736091652124) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 102262634922008) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 981886979791339578) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 7969939277134040809492) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 98966986031156) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 9297996768450533867548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1080981566367072342) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 120960775323736) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 1044953867785797692) (lf 13221568645)) (node (lf 12550791339) (lf 79171279847440) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 13422559304) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 7248535622) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279629) (lf 117660831105059) (lf 10537279629) (lf 10537279629)) (node (lf 134702591025301) (lf 8855419019271705673744) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 8855337974269622157364) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255332411) (lf 990868890010124300) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910023) (lf 12214255651) (lf 1677910023) (lf 1677910023)) (node (lf 33539064504349) (lf 1080977167783411736) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 105561170018368) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 111062083518506) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117288054694580748428) (lf 927843788759089210) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166948361) (lf 85769960718364) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 990866691188293640) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506479) (lf 7453313361573549899818) (lf 3506479) (lf 3506479)))) (node (node (node (lf 747680011046158471) (lf 3162467) (lf 972885277557784644) (lf 747680011046158471)) (node (lf 11745452175) (lf 95667175669776) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 14362083414) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 9127378952) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 89619862126608) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 12214255640) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 8855274924974350483510) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727732019261) (lf 6789203541226405904404) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 48929945346057) (lf 688195) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564847) (lf 100066027552796) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 8855401035659521736776) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1080969474624847936) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 119858445107246) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 12819185706) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 909828284765143096) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1098993765584617542) (lf 1138699)) (node (lf 1466419) (lf 7379508356586416799760) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 810743596881182766) (lf 51132995624981) (lf 51132995624981)) (node (lf 138554908639412) (lf 882780298453483528) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1543675923) (lf 119859854393368) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 819754091852234776) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 8855401025763917086774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128732) (lf 7748515297854340235284) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6107127827) (lf 983107) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 7084360458003596869660) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1080977167783559246) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 127556503011396) (lf 3490065) (lf 3490065))) (node (node (lf 2214797329) (lf 10939531348) (lf 2214797329) (lf 2214797329)) (node (lf 13624713357) (lf 102266795671606) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 14094426194) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 972878680487936056) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 990893079265935416) (lf 90117)) (node (lf 6510092321) (lf 138551552344148) (lf 6510092321) (lf 6510092321)) (node (lf 13557596300) (lf 119858981978166) (lf 13557596300) (lf 13557596300)) (node (lf 16175194343) (lf 14764728412) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3178869) (lf 7969939306820854759498) (lf 2885804043)) (node (lf 102816619602099) (lf 7084369458605781860368) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672078421) (lf 837765193840148526) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 972852292208869384) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 138551552344088) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616408) (lf 963869282075574296) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510733373595) (lf 1135007169977974838) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 81371108786196) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 16913031292) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 8855247889082935050268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 117654187327572) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 15570108486) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3277139) (lf 1098986069003108412) (lf 1597587)) (node (lf 127005875364007) (lf 131954482544752) (lf 127005875364007) (lf 127005875364007)) (node (lf 130856783569038) (lf 113262583201856) (lf 130856783569038) (lf 130856783569038)) (node (lf 13577380161132323209296) (lf 107758515437636) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1206980094371930122) (lf 3441021) (lf 134148204101712) (lf 1206980094371930122)) (node (lf 33538661834773) (lf 9298059812248247402512) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 9297996781644673400884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943320) (lf 9396125708) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980840616371454885892) (lf 981891931620196380) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 105561169854488) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 7600959383852160712768) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 9002983966861419020308) (lf 1958111) (lf 1958111))) (node (node (lf 85837127537679366701088780) (lf 864791194952532022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 864776898415689756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 131949449314400) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 16375513196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3490139) (lf 945863679390826564) (lf 1105927)) (node (lf 15771984011) (lf 6641530507245635469328) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 117661569302606) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098993770618060882) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 134152768102548) (lf 9298239956233342550032) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526426882121) (lf 9298086853637220974644) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 97866467393556) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 12483584058) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 1080981565829988376) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1135012667536113728) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 11946033202) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 981891933633462330) (lf 270359) (lf 270359)) (node (lf 99135754527527676485861384) (lf 1080949679992864796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 882782499154460684) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326259) (lf 828755797172748330) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 8117513256112264724548) (lf 79791760533807327459983364)) (node (lf 131403384971431) (lf 109960827043856) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970954113218) (lf 131956025983066) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582258228) (lf 828737102253850632) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 44531361882121) (lf 107212852920344) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 688152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777878) (lf 864791190456238134) (lf 1777878) (lf 1777878)) (node (lf 68726792364093) (lf 7748461254658811691028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48932092846089) (lf 14362894422) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526433) (lf 10469670940) (lf 12953526433) (lf 12953526433)) (node (lf 1925349) (lf 109959216627784) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 13556596796) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 109964249989192) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 100067638165556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 1564732) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 101162318004280) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 9002956965054864048184) (lf 1106053)) (node (lf 105563922071696) (lf 1080981571400237142) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695823) (lf 138550679928886) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 884831) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3342709) (lf 972888577434910794) (lf 10403029131)) (node (lf 133603213615283) (lf 837748701165731856) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610133) (lf 900815591039369262) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 74774039101448) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 1135006070465789976) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956933029675210) (lf 8855301948771138011194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7969903248337021779988) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 963877534318641198) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 819740902141902876) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 138546787385428) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 14093533264) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 972888576092618812) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9663873040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523123217) (lf 12885688384) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541480) (lf 1044942872669577284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 3383707) (lf 9003002018643323879512) (lf 9731940491)) (node (lf 64325524332597) (lf 981863889644453904) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568621101266) (lf 864790090944610356) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955258445145505848) (lf 8117396131735627300876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 1134996726765027356) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078634) (lf 963880277192015896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12839492374438441861204) (lf 9298059838636526469184) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 11140644902) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 981891933365026870) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745223) (lf 900805693824106524) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365787996326) (lf 120959097626716) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162411) (lf 8117396146029278461990) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 1098986069003124804) (lf 2617368583)) (node (lf 1433647) (lf 7600761199080276983824) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 138552290541646) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 120953527591004) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 864776894657298456) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769429) (lf 1135006070466052148) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 9932767252) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 12886237248) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 131948912312344) (lf 532543) (lf 532543)) (node (lf 106389051217826615441096736) (lf 9298086864632337252424) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195139) (lf 107764488110136) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 128107668906121) (lf 1134992876326813724) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 76973062479884) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 828760191998033970) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 9002983993249698086980) (lf 110510650499205)) (node (lf 1974447) (lf 119856431841296) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 983136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 7969822176946659196936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728584) (lf 1597464) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 16107044888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 900819987475267638) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 828743702544842772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210760) (lf 1335392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 131951865233436) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 113256140800078) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 14764703804) (lf 3260685) (lf 3260685))) (node (node (lf 1564815) (lf 113262784675918) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 113261777895476) (lf 13893197963) (lf 13893197963)) (node (lf 1639371844329750628) (lf 1564742) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522881) (lf 7748515317645549535288) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 9002983986652628320312) (lf 1597573)) (node (lf 417827) (lf 1080983770423492698) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 12482936890) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 860288695306485802) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3449251) (lf 990910671452045392) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 864770298930003984) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 7084369478396991160372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 666609716033650700) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 878304192388087836) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 1080963973643681816) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 1080966172667183162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 990873288056635412) (lf 2105591) (lf 2105591))) (node (node (lf 33537051025429) (lf 1135014320159031342) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 837755299040804892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155989721284) (lf 1080981565830070358) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490077) (lf 884816) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 134148203872316) (lf 4630683653)) (node (lf 58827831894059) (lf 900799095143333904) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 113263120072776) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679251) (lf 118753631862854) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940485) (lf 3506559) (lf 9731940485) (lf 9731940485)) (node (lf 101716973740181) (lf 963849491537641488) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 7600959377255090946100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 7748542315054057996300) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966516703364) (lf 12080021539) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738222026805) (lf 1135017065582231576) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353181) (lf 9298086860234290741312) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 11140956198) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 1080971125167358006) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874309) (lf 8855364982673246896156) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 74773166604296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 972868786225610790) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 8117477227315245695044) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 8855139796094808195088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 983124) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 101164197019656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 107212048072720) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 85769960259608) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 1080962874132398132) (lf 66526426865689) (lf 66526426865689)) (node (lf 9298289549712696230074) (lf 9932996628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301653) (lf 13825761358) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 138546787581976) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 109959216529480) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 115461069619256) (lf 3293443) (lf 3293443))) (node (node (lf 778263) (lf 105564055699520) (lf 778263) (lf 778263)) (node (lf 127557845983368) (lf 105564793733166) (lf 127557845983368) (lf 127557845983368)) (node (lf 7315742763) (lf 945837291984273428) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 945853783786258482) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960357789828) (lf 3309933) (lf 118753162035270) (lf 109960357789828)) (node (lf 1974417) (lf 138548129792016) (lf 1974417) (lf 1974417)) (node (lf 48933972369429) (lf 16912449656) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908754100) (lf 74771488800776) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10805715081) (lf 109964249595928) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 819750793317302296) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 8855364996966898057270) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754468946164) (lf 1098959680723976212) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 16107044931) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 7379481341585722294300) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 8855401038958056620110) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 13153910852) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 117660831105108) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 131953475846196) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 655423) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 882806689282687032) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 1044936275868319800) (lf 1597575)) (node (lf 1368103) (lf 13087211616) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 131953878499386) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 105015709368376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 3219847) (lf 120953527566416) (lf 1155085)) (node (lf 1482805) (lf 9298023783451228373008) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 819754096281436212) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 107761535320076) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46732801155093) (lf 89620667334684) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 1135009369000722456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 981886981401952314) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 107214464090164) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 7379562406379015110684) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1135024762164019286) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 127557845188696) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 118754504278076) (lf 10000375941)) (node (lf 11745452171) (lf 1080943082922508304) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078771784) (lf 131954818023496) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7718199347) (lf 111057922941002) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 119859854393379) (lf 1187981) (lf 1187981)) (node (lf 101167217918100) (lf 9298140877041540218896) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106603545) (lf 9298059832039456702516) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255266907) (lf 8117540246923703418892) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 6443139096) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 981890278326222912) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 11409162282) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084564) (lf 927848738104918074) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259970569) (lf 1134992876326518812) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 74774039224328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522863) (lf 828755795293700138) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1044942872669454404) (lf 1122313)) (node (lf 16040452267) (lf 98965710602256) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 131955757547606) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306045013) (lf 9127460872) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7600842263877932630150) (lf 107212048171024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 12482723864) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 837769594302578742) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889492541) (lf 801722101559345172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143619751945) (lf 1597524) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 102265050841116) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 963880279473832008) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 12348915768) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 105564055994432) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 11677728814) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 12819251250) (lf 16846250187) (lf 16846250187)) (node (lf 3309885) (lf 101160438956088) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1044953867785797702) (lf 1006739467)) (node (lf 32439284441139) (lf 7600869285471334072336) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 6863008546213539004462) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 882780299124572168) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 13087014936) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 837768490630152216) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 981884780768084022) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468896988) (lf 7969876226739257507860) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 6107389979) (lf 1597560) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910847266882) (lf 7379508363183486566428) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990819) (lf 113257751511118) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 13154222148) (lf 3522833) (lf 3522833))) (node (node (lf 4362346521) (lf 13087014996) (lf 4362346521) (lf 4362346521)) (node (lf 14832722061) (lf 105565330604086) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 14093639762) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 990893079265853496) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3539273) (lf 1044936275599687736) (lf 90119)) (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 14765605004) (lf 12214599734) (lf 14765605004) (lf 14765605004)) (node (lf 16175194319) (lf 15570821224) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3228021) (lf 8117513259410799607882) (lf 2885902347)) (node (lf 100617462112403) (lf 819734303461523472) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076821) (lf 837765196256067630) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896983) (lf 1044909887320539144) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 10469269532) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 98962489376792) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003407855819) (lf 7379562422871689527354) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 1098959680724058132) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 12550627475) (lf 12550627475)) (node (lf 15369576645) (lf 9297969746852769595420) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 119853210615892) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 884806) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 5369282620) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1135039060579942512) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998050958) (lf 12885590080) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991568) (lf 945863680263340100) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1206980094170578948) (lf 3506557) (lf 8117540285406610391122) (lf 1206980094170578948)) (node (lf 64325524299827) (lf 927820693713305616) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415315) (lf 7379562419573154644020) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 7969741114352389636108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626131) (lf 89620667432988) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260109979) (lf 1135012667535654936) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767837) (lf 900825485033406528) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 9003001981259928535060) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933703852103) (lf 9298023790048298139676) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1135039055815114848) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 6789167522324991524902) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 972885277557702724) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 6862891436130552741904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 13825212494) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 990910671653404760) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1134986279257047056) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 981883680853753908) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 101165002326036) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 12482797626) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 117655797940248) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 7896134315027861192776) (lf 1827023) (lf 1827023)) (node (lf 141304157569216) (lf 118759201898546) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 270351) (lf 102265520914490) (lf 270351) (lf 270351)) (node (lf 128107668906181) (lf 85769960816668) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 76972189859852) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375413) (lf 7969876238833885413418) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9002956971651933814852) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 113259361976336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 14630715482) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434528969722038816768052) (lf 7231952413996934955016) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035172900632860393480) (lf 286744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 14362001432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376776) (lf 864791192066850870) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658419804) (lf 7969822183543728963604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054144109948558278664) (lf 14631067738) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 17248559289) (lf 117658213859356) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 1135017065582428232) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 655420) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 113262784577614) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 102266661453876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 778300) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 1098979471933276216) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 8117540271112959230008) (lf 1138821)) (node (lf 1335331) (lf 1135024766928781398) (lf 1335331) (lf 1335331)) (node (lf 44535523139655) (lf 105565599039546) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 16376127604) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3252619) (lf 9003002010946742485066) (lf 11476770955)) (node (lf 133603213631667) (lf 9297996761853464100880) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 981880382721572910) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1098953083654373384) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 837769590141796376) (lf 12886417590) (lf 12886417590)) (node (lf 8191345281055680184474) (lf 864793391090106426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 9002920916466635718676) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 981891932828155950) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 7084387479601361141788) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 131949449314388) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 14496235600) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 118753162035260) (lf 4630585349)) (node (lf 1035927981061849222) (lf 810727101253746704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 131954281152576) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 107759388057668) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3408255) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 79171280338960) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917878962176150) (lf 8855301945472603127860) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955257345633878072) (lf 76971183144972) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98966516703378) (lf 1135014318951071772) (lf 98966516703378) (lf 98966516703378)) (node (lf 1126004372998078618) (lf 109957605818392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353243) (lf 927847082797678656) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 11140726822) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 100066497658934) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 8855337961075482624028) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 9127583752) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 828753598149492774) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 909834882237677636) (lf 4765048839)) (node (lf 25841409253391) (lf 702640712344371216) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 14362001492) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 76974940848136) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 900805692213133336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 963869282746941492) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250203) (lf 118757188632596) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 12885450816) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 8053850136) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 963880277192114248) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 12348604472) (lf 3219847) (lf 3219847))) (node (node (lf 516123) (lf 102265521111098) (lf 516123) (lf 516123)) (node (lf 127557845983428) (lf 98967723868206) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449976939) (lf 12819005460) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 7231952437086679138354) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79174032212100) (lf 3195245) (lf 9003002007648207601732) (lf 79174032212100)) (node (lf 16174817455) (lf 9664462864) (lf 16174817455) (lf 16174817455)) (node (lf 51133264076883) (lf 16912449632) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664461493) (lf 8560117987306438590472) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035389081661512712200) (lf 107214061027352) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1515577) (lf 983064) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 8855337975369133785142) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 9002839851673342902292) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107194376) (lf 786499) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 10469965852) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1080977167783460942) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 15570108476) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 12080283700) (lf 15772377291) (lf 15772377291)) (node (lf 1639378441600868458) (lf 778310) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3547567) (lf 7969876246530466807864) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 8560280143281303289912) (lf 1138823)) (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 117660227125306) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 93465736896554) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3506553) (lf 1044953867785797712) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 864770299735310352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 7379517383576880857140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 7969660049559096819724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 100063611633688) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 1135009369000935482) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 81371108868116) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025421) (lf 98966985932852) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 8855274910680699322396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 117655798022230) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 16375513168) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 1098993765584617532) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 927820693310210064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750363153) (lf 13422461000) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 120952655151174) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 3539327) (lf 9731940485) (lf 9731940485)) (node (lf 134702591025331) (lf 9298122862643030704144) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 900818887158333492) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 7969903243938975268876) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 113255335444504) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944732) (lf 105559559405632) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 101166478721066) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 1135014320695902262) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 85768350105628) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 945830694914506760) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440943) (lf 828755793951522858) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 9002920942854914785348) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 702640714760290320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 16912449620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 9127297032) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 11677319192) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 1135006070466150452) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 13826023502) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564859) (lf 95667980976156) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1135017065582329928) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 118759604551736) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 963875884313002048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044953874296242312) (lf 11677630510) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7181262891) (lf 1044916484390510612) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 882806686598266936) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109960827576454) (lf 3342701) (lf 127550328799302) (lf 109960827576454)) (node (lf 16174817425) (lf 6715425569931664982032) (lf 16174817425) (lf 16174817425)) (node (lf 51132995625029) (lf 6715425586424339398702) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706416615604) (lf 74772159889416) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 720655664502898824) (lf 113262784528408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 95663954444312) (lf 35737953558553) (lf 35737953558553)) (node (lf 104575551798932480008470554) (lf 100062001266742) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975708) (lf 882786895523250196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 983075) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 783712103512260636) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9298122896727891165262) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 13153992772) (lf 3440913) (lf 3440913))) (node (node (lf 4362346525) (lf 119857706909780) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 12080578612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 1564752) (lf 7584211051) (lf 7584211051)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 1098979471933669432) (lf 1204363)) (node (lf 10847144907794593103878) (lf 138549404860512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130856783569098) (lf 12483231802) (lf 130856783569098) (lf 130856783569098)) (node (lf 13577380161132323242088) (lf 107758515421244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559947) (lf 3375485) (lf 1098999263142838352) (lf 15944059559947)) (node (lf 33538930286643) (lf 900799095949033488) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 9297978767246163886132) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 9395896332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 107212853379100) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 105558753935384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 102262635233338) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 9002956945263654748180) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 1080962877555081268) (lf 51131384569877) (lf 51131384569877)) (node (lf 44535120453701) (lf 864776895999770652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1080983764853325914) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 14496399448) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 1098997064119550012) (lf 13221601413)) (node (lf 15772016811) (lf 79172890460176) (lf 15772016811) (lf 15772016811)) (node (lf 12396644407632502259728) (lf 13422755912) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577896691) (lf 972892974609006674) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 107212047581200) (lf 10537246853) (lf 10537246853)) (node (lf 134152768102578) (lf 79172891050000) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287348809) (lf 927840484922605620) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255266875) (lf 8560262104693537964044) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838675991) (lf 12214362166) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 131948912214040) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 1080969471202164800) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 118758665027626) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084556) (lf 107214866645050) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333810761) (lf 963856088607408156) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388489) (lf 666609717040283660) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162419) (lf 7969822195638356869162) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 107759387934788) (lf 13745036271623)) (node (lf 11745419407) (lf 100065222246416) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 14362280022) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 118756383326216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 12885426200) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048137830297584173128) (lf 9297996782744185028662) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727329366109) (lf 828743699323617300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 14362001443) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 105563585773596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942115) (lf 981894676372734024) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 134152767569976) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 1135012670153392192) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 131953073193006) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 12348547128) (lf 16846250155) (lf 16846250155)) (node (lf 3326269) (lf 972878680487854136) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 118754504278086) (lf 1812045835)) (node (lf 63225878437907) (lf 810727103401459728) (lf 63225878437907) (lf 63225878437907)) (node (lf 46734814781461) (lf 819750796135940142) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 7969876220142187741192) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 131952334995480) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 864790088797028376) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 1080963973644025910) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 8117450179329202356244) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 16912449571) (lf 10537361555) (lf 10537361555)) (node (lf 11953868501719538221060) (lf 7600869292068403839004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8929278100447367282850) (lf 1135020364117311566) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 134153572876356) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 131954482479188) (lf 6509830169) (lf 6509830169)) (node (lf 14832672909) (lf 113261912113206) (lf 14832672909) (lf 14832672909)) (node (lf 7449927727) (lf 14497079384) (lf 7449927727) (lf 7449927727)) (node (lf 3211591) (lf 1044936275599605816) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3162443) (lf 7969939296925250109496) (lf 155659)) (node (lf 12953329821) (lf 117658683703382) (lf 12953329821) (lf 12953329821)) (node (lf 120959836651660) (lf 131953610063926) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 15570108511) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3277173) (lf 9002956974950468698186) (lf 5033517067)) (node (lf 133602945179827) (lf 819734305072136208) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610181) (lf 8043681231726390607918) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896951) (lf 972852292208951304) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1080962874132037656) (lf 105565532897460) (lf 105565532897460)) (node (lf 120410684874907) (lf 864793388674187322) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 909808493958610964) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 927848737299611694) (lf 14698111123) (lf 14698111123)) (node (lf 13490495621) (lf 6863008536317934354460) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 131948912312404) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 13556645962) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3391829) (lf 118753161953340) (lf 1089541)) (node (lf 819750800901554310) (lf 138551552344184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 117660629778496) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194345) (lf 972885278027612228) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206980094371930116) (lf 3539325) (lf 9002984000946279481426) (lf 1206980094371930116)) (node (lf 64324987412501) (lf 927820696129224720) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 7600923348458071916596) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 828739301277106188) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626117) (lf 107212853477404) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260044443) (lf 927851479636181016) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 8855337980866691924032) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 101166210285606) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 107214598209590) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874311) (lf 7600959364060951412764) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 138546787582048) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 828753594928267302) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 990899676335620164) (lf 2617319431)) (node (lf 1400973) (lf 7084252365015470014480) (lf 1400973) (lf 1400973)) (node (lf 63228026200147) (lf 131955220676686) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 1044953867785855064) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 10469212184) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 98962489638964) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 9932603412) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (node (lf 11658900734477227950108) (lf 1135024762163740696) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332555800657) (lf 927851480844189768) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 134152364916786) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 107214866743354) (lf 778273) (lf 778273)) (node (lf 119310502109321) (lf 1134992876326617116) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033582792) (lf 945832893937762316) (lf 131957033582792) (lf 131957033582792)) (node (lf 3359031) (lf 7969903260431649685546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 8117540277710028996676) (lf 9740205143286557491204)) (node (lf 1581231) (lf 9664364560) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 138553095848026) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676543674628493180980) (lf 828737102924939272) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035389073414974177288) (lf 1335320) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 14630469656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376776) (lf 9298023804341949300790) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658419772) (lf 8117396136133673811988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 14631329882) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1153027620231119008) (lf 119857237147676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 1080973869785677896) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 14093533244) (lf 3195149) (lf 3195149))) (node (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 105565196386356) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 13154902084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 882806686732550200) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 8560262128882793775160) (lf 1204357)) (node (lf 319523) (lf 119857706958938) (lf 319523) (lf 319523)) (node (lf 61028331806791) (lf 109963645616186) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 16375513183) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3375481) (lf 972892974139195472) (lf 13624254603)) (node (lf 133603213598867) (lf 7379562399781945344016) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 95665565466670) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 8560262102494514708488) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 12013756563) (lf 12013756563)) (node (lf 12886417588) (lf 864791188308672536) (lf 12886417588) (lf 12886417588)) (node (lf 9224371956933029675162) (lf 9298059835337991585850) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 945837291111841812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 107214061436974) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 7379535384781250838556) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 138546787582036) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 14764703824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 120952453726268) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 819734300642705424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412305) (lf 12885884992) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 111057050353734) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246859) (lf 3441023) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299797) (lf 1080943082922999824) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571222) (lf 864790092555223092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 972854491232043020) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 11678277678) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998013082) (lf 1080973869248479256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853149) (lf 8855365002464456196160) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 118758396592166) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 107214598307894) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259986953) (lf 9298059818845317169180) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 860288693024784392) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 7969876236634862157862) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 7748542345840383574084) (lf 9597689991)) (node (lf 61026049810471) (lf 8043483056850111528976) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 786516) (lf 63227757748243) (lf 63227757748243)) (node (lf 9224480056519836713138) (lf 81372987424776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 85768349646872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 981883681256456244) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846250171) (lf 120956211920916) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 13087801408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 138546787385368) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 981894675970031688) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 111063023042616) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 1135009371618508858) (lf 778267) (lf 778267)) (node (lf 118760746287240) (lf 100067235512366) (lf 118760746287240) (lf 118760746287240)) (node (lf 8255283307) (lf 9932890132) (lf 8255283307) (lf 8255283307)) (node (lf 3326265) (lf 9002839868166017318962) (lf 3326265) (lf 3326265)))) (node (node (node (lf 900799099506311300) (lf 3244397) (lf 945866977925742662) (lf 900799099506311300)) (node (lf 1581201) (lf 131951059927056) (lf 1581201) (lf 1581201)) (node (lf 48933972369477) (lf 16107110512) (lf 48933972369477) (lf 48933972369477)) (node (lf 138554908754148) (lf 828737105475076104) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956873) (lf 107214597963800) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 16912449560) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694859) (lf 900819989085880374) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719069) (lf 81369229656084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 138548935098396) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 113257751412814) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 884796) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1135020368882270286) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 119858847760436) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441399517284) (lf 13557555274) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178821) (lf 8117450199120411656248) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 990893080339775544) (lf 1204359)) (node (lf 1400995) (lf 131954482479200) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 119859250413626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 909832140437930040) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3539321) (lf 118754504278096) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 8855301925681393827856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632852) (lf 819754094670823476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393833) (lf 101164465455116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004497941) (lf 927831143905607708) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 864793387331960856) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 963872581281824826) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 1098959680724140052) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477269) (lf 107214463991860) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821732469624815622) (lf 837755300651417628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 1135024762163822678) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 118761349382226) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 990910671452045372) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 79170474541072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 117661166649416) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896947) (lf 127550328922182) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279629) (lf 1335363) (lf 10537279629) (lf 10537279629)) (node (lf 134702322573461) (lf 981863890047156240) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 900818887963639860) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255332443) (lf 972854491232206860) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910035) (lf 13087703092) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311931) (lf 113256140750872) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1080969471202066496) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 11408998442) (lf 8658034753) (lf 8658034753))) (node (node (lf 720662262378037388) (lf 864793393975787578) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745221) (lf 1080949679992766492) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 972852292678778888) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 7231952432688632627242) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 945863679390908484) (lf 11208417415)) (node (lf 11745452199) (lf 9297861653864642740240) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 119861129461846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 981891930814890000) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 12080021528) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287234073) (lf 7084387493895012302902) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727732084845) (lf 747678909252026388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759301641) (lf 688163) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 98966515908636) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 963880277863219272) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 120958627840056) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 105564055797824) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 12819152934) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 101159767867448) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109960827576452) (lf 3285391) (lf 134148203872326) (lf 109960827576452)) (node (lf 131954281660560) (lf 7084360451406527102992) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045651) (lf 7379508373079091216430) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980596) (lf 972852292208787464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 13086916632) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 95665565057048) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 100063611879478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946140) (lf 882786896194338836) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3959644179) (lf 1335416) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 6862999529118679597084) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 981897974907617358) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 118760409858116) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 119859854393428) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 138550545711156) (lf 14832722117) (lf 14832722117)) (node (lf 7584211047) (lf 778320) (lf 7584211047) (lf 7584211047)) (node (lf 3293509) (lf 101160439038008) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3342673) (lf 107756837699644) (lf 1335435)) (node (lf 10847144912192639614982) (lf 138551552344160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 122059683872910) (lf 138550948364346) (lf 122059683872910) (lf 122059683872910)) (node (lf 13577312605488510992464) (lf 115455096930364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559941) (lf 3391869) (lf 127550597431376) (lf 15944059559941)) (node (lf 31339638579221) (lf 900799096754339856) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 7379535397975390371892) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305946681) (lf 118756651761676) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83417800140907063963435012) (lf 963877533110681628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 105559559241752) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294557) (lf 1135009369001033786) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 8117540251321749930004) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 1135014320561684532) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166964805) (lf 864776896805077020) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 119854821277786) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 15570141288) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1099005860212703292) (lf 13221666949)) (node (lf 12550758539) (lf 1134986279256260624) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226540187664) (lf 138551887888456) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846332147) (lf 1044950569250971730) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155205) (lf 734172510832263184) (lf 1155205) (lf 1155205)) (node (lf 1098979476296319124) (lf 1134986279256850448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769431) (lf 927840485727911988) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 972854492574449676) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 13087719478) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 8053751832) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 105561170116672) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 101167015591986) (lf 17249050865) (lf 17249050865))) (node (node (lf 990878240020267148) (lf 963877535123947578) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852041) (lf 981870487116922908) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 12818939916) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 8117396148228301717546) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 1098986069003206724) (lf 13745036271621)) (node (lf 16040452263) (lf 102264245534736) (lf 16040452263) (lf 16040452263)) (node (lf 133605092909203) (lf 138552827412566) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 120955406614536) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 1080971122617221136) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 13422362648) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048106303450790821912) (lf 7379562420672666271798) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 68727329366077) (lf 7231952420594004721684) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945329673) (lf 14362632278) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 109961632350236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 9298140907827865796680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 13153894460) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 109962102308936) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 11677925422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 12819300408) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 990893079265771576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885787659) (lf 3506545) (lf 945866977925791818) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 810727104206766096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 819750797746552878) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 8560172030501967134728) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 131954482479128) (lf 5570224147) (lf 5570224147)) (node (lf 66524279119897) (lf 900818886352863256) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439131) (lf 100063611977782) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 9002893894868871446548) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 16912769148) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 8043591149838238384156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 1080977168320561230) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 655430) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 10939727956) (lf 4362346513) (lf 4362346513)) (node (lf 14765605060) (lf 12214501430) (lf 14765605060) (lf 14765605060)) (node (lf 7449731119) (lf 14967046232) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 7969903268128231079992) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p28990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11aa232c37708c9089e10a82268967150c25944b18a8612c2257c543095d0b8e1ab82e285cf0d5c173429984320a62149c21905250a5e10c8296848b085c122446986ee11a2255c543095512b62a184ac8a271504289450f8a82143a286c5410a1914462a08510a1df150c87751138432444a87bc35721ed17c610a85f0a37f059c8dec84f0f13224c3c451bb8c363d428dcc03307011ece09187b3070146de2c685c10ce315b4338483390aa20ca3e4c8930f9146d611c8328a36706040db51b18cca0e043fb8888a35f03ec8be40d181aa0344012438186d60e028d6c56f003608aa8d5c5390e7a15328d4c73d099a149408c918d225e468a8d3d1a708e2122c2438ef8a34b0cd48d251a7a34e11fc23d8efaa34f3c64249906088cf0ddc23351a58a4a45da8d1c1f5066a46860b981a4a33f062c06581eca33b1cd429e9199088a20ec41e88ab1142212c4178777038612828cdc1f710ae06943cac7ed0f2945de1019176a33305ec35f844509ed465e363832a8aa314e42a8438980720e228cac5a50b89464e26984cb09722d02300c6030c0215f28c8c5390e6a1ddc351918f909e22464498890a31b14e40fb85250a99462e8c58add05ee2b628c5c30105f22fea8c4cc25184e111461451878b4a17028c2c053230700dc03651819dfe41ac2399064a2ff3c94836847d215145f61b5803302421ecc1c044678c9a119a8b8d17115d945ee0bf80ad036d45e639f86f2a06b150c34784b0a0473bcc81a847d2045119e0898466a2ef14e439e854d223a0d7a8bac175088a13d28b9c3750bbe15f2196c355065945c661782f5181145be0848468a2db004c00d806ca2d700dc0959169802e01b28b3c053045945962d485a70e4d09fe109827ea2c70ddc0848466a2c31b1c19651158e7e44521b3c74106cd457e1bb8466a2bb21a43b0c8490ec1456e174814900e5412e8259055081a417a8acc2150b4a08a231bc0c504a916762ce863705961d662af821f0eb221828abc2050a66454a197c355065d45561aa86c7065d454e0c081bca2a31cac32c86e8995f183c305857c86fb0dac1be4c9b842201fc11b4c93992641a41d7904499270eec1d1907a961f136c6ab4b09898e13042628d6295f32c3c57c8b0919260c0464d4b0985ea0be46574af9961e2c2457c82f715f9453e39686e88eab0dbc2ea8755229b08440438236a29716241c147f790921fda3c0c8490f01217631486270e4d1ece3fc87838fbe1e0a3d7c11d03491dde265854c8d0f1d0437b413f8872080439c85390bf60d44062831110962144455887d0f2e1ecc454877710f6452412a80e901d6188431182310b36011c03f80290ba6160411b87b10f5e2124446875310ba1e94004855f043e04fc34381d50e1e05bc357832ea29317ec8a3c351018a094a8a2c73106b9450e29c87390872153a8a0c36b0b120dfa89fc07f221144f62c386df0bdd1ef644c87bca277033c07a4f7d9ef6161c7be505da27641742c590a2a277161c2c4905e859f0d3c1675139805a0dfc03191378eba1fc288dc34b223544d6016837ea26722ac3d941eb83ba07ac07a51318a72153c0d1912f909a44b6450878ea2571b0c360857ca253175c309422b842a08aa893c35306cd44962c685c0a2471b1429886f6a24305d427c44258a8a0364212511f8a72080c88d854f223b1fa4429c85510a5446e1018360a2331afc0bd831aa22f0d5436791158c021c9a889c64d02260a520e0c63d0ce906fe0df81d7038144162af91050bdd4446153849301f6048a887c59f009a0e5a886c0930ae215bc2b58245030a00923aec89b0eb9442e3638726a21300a407180a0a20f1d243f7510590d6226442c51038ba217aa880c5d30bd543fe36f85eca1fb0dfc2f790fb8fe621be446886ea1f31b7c33347518ea2221c33350f78d2605341734807900e22643f750f5836a04aa879c58b0066124c1c150f188fe03f409150ef8d26053425750ed83ee07542a687971156212a3bfc8770efd43ae40388990ec943a60cd80a6a1cf05ac35590e58f16215444a4133879601d2096c6c50a1d01de099800f025901d603b800b00e917c62d282d900ae08b22f6c5f10aa617b2871c7a1025143762e885eea17f0dcc1e283888f43041408181ec8df716e486e87a0884b184421246f98df21c4437d47a984320adc85f44218a8a10823acc7590f51200e42488028ff7226440347498e921fea870c107025d437e3fd90dd9132218a3d5c8990f5521963fe88088f9f1d643e748238ea2208a3a6c74d10c91ff63a687fca1b7091c79d50d986e60e223aac3e10eaa1ec286bc5ef21ab201c44c886aa1a71cb431147a391361e8a406c10702611d563aa880ca1a31ccc35350cf91321e82866c88d0f5d432e42890c990fa1dda863c14702960092862c149028a0092861c6c50306143a1afc34b06bd2c560488259048919e61598107052919ce33c85650ce52c3e58a90c305fe0bcc58750c3962a33941788b22962b0bf417782fb1629430626684cb096e2d1285fc1070c860a5285ec1d903be06f285dc1db03c206f285ac48d08ea402a859c3a107760edc74150b1a16242d485950b99ea23d9414e8f42a16b42d47b850b1a1620aac14e8f46a16f1c5c3888181065942d61508f40a1673d24858cf5d054a3cfa857cfe10c363f8a856c20306b9) (ReplayFast.packedGroup 6 0x149c3c7526d82ea13da935c1e10a2149a63a6855ea4cf05dc18d526580620dfc931c0a124c31dbc3fc525f846e011c3a987b0a4bb16e492dc74d0fe149560df90bb037a495407a5259899a465a92bc0c122a5495601b806902f9494e3678241065d48961aa9224a4a300dc8ba8024a49f45d403651e38d8a478a919c1f7099a0464919918ca49b1e84097524b8ac615cc33a52498b1a19d2923c1190345491641e884ca4870d7c0d392418f261fa291fc0c701d11d563aa84f8a47b11fc0b3523b905a212c2a85211847245520bfc173242105f60be817f0049484619e9210900b060c0de477b8ef6201291cc64122c548de10d82e8a46b1544919d1bd02d948c638987190ded48be3b78874a45b03048a981bd0dee05fc361922b848a0922914c68b0e4d489e2ff8416a44b1b2c19686478c8e1c9a911c5ff04a548863f488530aa1487e2ee8244a43b1b3c19744af8e3212ba90dc173066a069a8f4c34323d117f619e85fca433031407452178e3e099290ac5270e5e153a8ffc34323fd484e0b992118d6a0c72907c59121b1483603080eaa4171b140c191e2a3a3080c8e851c9a3921882904c551237a05aa903c74d10d948161eb8416a40743141745201819210628ffc1f50a4e47f2375c6d10a251a2608c8166815302cc05480248bfb1ad40b9834d0a4e1cbc0fb8539109621343e8912d110e0c7418d81a5034e1bac374911f00fe174c31a80fb0bd621ac3d587bd10b208d413f86890bfa216a8fec43923a1473e2fc91cea3f70d7c8ec80e8a3f31e5445351f7834e1e4407451f582f613e28f9c5a523e3014c11551ef8c0e18aa8f6c5a5045547ae09e816aa3d31cc41af51e7830614428f2c1e101e9478e1f38510a3ab07dc8ea51e187ce10928efc3e7031a1b44288470182320692312c4230e3e12c230fc6250e02187a8eec1f523b71cec1af51d98ef21fa28ebc73d06bd47568a1912f034d474e42987b8a3a31cf41af911d0a9d473e0638416a39b16342e251cb81761022440c7eb1101472643f8550a38f1e2c3f451c5888a13da8e1c54f10ff214c43f51c184de01d28dac5ff04a9459e2d291668f2343243c851b18d6613da8d5c8871099467e8a1919da19603aa8ccc40908060f9c29a519190b6212a8c0c757109545d6027805103d91e763a9879ca2e30754430515b8c0a108a8a5c58b23614516302862aa273031c07551358e5e149c2a651318fae215a890c00b002e04c288fc6e90b0e1baa09fc355027d43b629c90eca1fb0dac87e51158d024672888c4cb232143a61ab915a8b3b083c2ce50ad83ee44c245ac36b227122ce8d39180916314ec8ba47778e6a1dda457c02f21d122ae1a5911e91430d548da489f8a82467a44dc53b2331226636191148eab021c3aa463786a218da449d18b22e122361a5914490fb0dac8a5485586d644d2424c53b2241210e019911086c30d2c1b0425386a2094a11bc211046d08d6108823487cb0dbc1f2454f8a72153a1c8c36d07210e5e1b6839685a30d3c168421f841e087a10ec20f043909561a8825484a30d4412843e186de0f82166c34f05990a0610982808fdb0d2c856435d86960d721bfc36b06fd0dee1b5837a87070dac1c1445786e2115a1c9c36d07250e561b6839487330db41cc445386e2114a22ac37108a913d629d84f489f314ec27c44178a7e105a279c53b09e51e663f687988fd71fb43f547d78fda1f5a3e6c7ed0f991eee3f687ba8ef71fb43bd41d590aa07523c9c8550f25204e42a88128fbf2154421477990aa1de23c5c8550f1500263ef80088fbb1f7c3ee476f8fbe1dba3b1c7df0ec51f0e3ef87c28ea721243a9481d909220723b6c8490ed921ee43e887a902321f440847b790fa1eda414c893105120c64498830910f228444f483d914220f2413c8a1104d1f4e45087d290b722ac42d475791561d5a41dc8ab107520b6455882c901f22ac40747d191561f423e3c8ab0f8d21de43b8886908f21dc42347d990ee1f6240cc88d1031202e446880a8ed322343b44839913620e240bc89b102d216644c88588e8f22643a3482191322082387c8b10e1d22b645a870e915322b4387486191661c3a42fc8af0e1d216e454870e8abf216c2af485990b2157a3cfc8610abd1e7642f855e83ab1e740ea479b8f3607523ccc79f03a91e5e3cc81d48eaf1e5c0ea40098eae00223a9c75300111d3e3a780088e971d2c00447478e8e00223c7c1f70a72153c42688a10f1e05cc0d2889f0d6a1ba442588ab0fa20a9c18d431f869a0c7a18dc34d06350c761a6831c89ef14ec27b44a18a7a1282251c53d0945106629f841887bf0dbc1ef43e386de0f8a1eec36f07b911661b884588a9b14e42a645498a7215222a5c5390a95465e10191aaa2e70d548cb438986e60e22096c54102590d9e1a98366a2cf08548b3516f842e45ca8b0c35522c1455e05c9156a29b0ddc8b751438402450a88dc73d223544662ea914ca1e70dac879510f869a4462861c36d221d42fe2c790be8cf314c4861426586b20992285c5410a150fd61ba83f48a8b086433c441f8a8a107a20ec5450839108e2a2842285cb0d5c17242e986ae0ba2175c35705d5118e1bb846286630d54198432b86aa0caa194c355065108b610a822c84530854114422f842a08ba58ac21716290a4610c8290852b086414a446b86ee)) (q (ReplayFast.packedGroup 6 0xa6c041855b0aaa382497c8de28107378c14d80fb0f7e3764189803305021f0c04147bfa60a38242e5858925f1020e3fc887d1c11012e107808300960022098cdbf162204c46ed81eb058e0bb41aa835706a6378c5c382bb0f7e37e466d8ce508ea0cd470081b517152e1e14e81eb058e0d541ab8c910626091c6ec47bf9bb60aec66c82bc8263376c9868ddb03d60b1c176835506ae0d4c67b813106022be466b87bf19ce195c7068cd91bf2378c23a833d1c0206d45c447bf9c12376c36a8de3057a0c4c66c8dd91bf2381431d810110d61ef413f413199ee00ec6ed81eb058e0bb43df8e0d08f612346fc8e01021206d415e81308f7f382466c8df90c76040423a827f1c021efc0da886f1c86378c5c3831324fb37649828cdd8ac615cc3374b8786aa0d5c1a98cd719ba0d0c5c34e4386aa0d5c36a8de31c0a37641898b0c9c0b162498285cb0bdd3366704871d0e2e078c084864108d2336470085112602376437b835506ae378c371831319b93366320810908d238241aa87250e2e0d5c6f1852d1bea19bc2b1858d260a38143158dd90c360c4c66c4cf79bb607ac16382ed06aa0d5c6e6847d092637e470686411bc60aec64886750626158c670d3051bb12c466ed81eb058e0d5c1a98b1119c20c0467b4b1183d60b1c1ab8b1099474b7c99a8de71b7e37e4651829b24fa383415b8dcd1c8611f46e68de3048e376470485d325f300cc1aa835307061fe43f9878310de048c2f78343067a341a93ece0925be37e499a8dbf19460a6c6f3927d262e373499890f91bc549f67048573260a37642e992df1bf211ec319829b1bc6221636f8667110a21bc89e4ca3a5be0d541ab829124fa0a4c07b86431c1a37e46f38dcd1bc64be46518e08a5f31c7438b86f29947124c019835506a60abc36f90f9194632c4444833525f14cc69988888a66b379c2c48e08a66701346f553318fee43ca997c56d0aca1712996c7f707024cae1cd80749c8703dc72150f988fe18cc87c530586aa0d64982532586b20d4c13b52fb80924c920f5c1eb0e4a1c5c97d862b06b20d4c99153298b32186c1d385b6a64f01948ae85b6906b1e6441a92aca64b10341ca5323817609da990c08107c1481e2cc85b69baf16042cc83a70c3616dc90385ea90cb21941f041eb9bae4bec96187250e2e0d641a981eb0c5609da3b6c7b10eda4b6298fc35906a607ac13b531d8c82457a721c0fd06aa0d5c96f82990c86390a98dc49b22bd1d863b093108f2f1f243cb53198776215298bc35506ae4c560838298a62704f49529309a1ca059a434d30910d146be24991aea6230124033530f860e377a986c29d1bc54c2e0058017025d4c1e1aa835706b24c1c11353098fee0dfa983c017053215b41145305811a0912981c07f01414c061aa835925ff177c04b8244a4d349a42dc52fd8ba6216297dd2ed1bad4be63c08122a5ef0d5c1a98892a5eb17541f0480190462002979c53f01920752978c7fd0e954bbe51782f714614bb61ab835922b14bae92081a4872316641c852e98c3617aa973c0870baa0f8a972c08101494b8e1e285c6a5c3190433752df86aa0d5c96ec1130c9a0a6285fc03f217d17a643785e88f771eec45652db866a328a96cc07f01494b5e1898c9b8ba6326a5bbcb7916ee0cdc5c252d5875e16640248396a5a716441c452d18c76040422b52cf821204ba966c59125970f1c1c452c98a661bda963c3c90b1e0e22962c64122994abe86592ae860f0d5c1a98306a5870d5c1ac92c180a6089a95fc5fb0c414ab626392aca57b0d3435a885aa4ff076c0f0927ea3f71cec0ff91faa577117c25946478c96191a913c0c9244d105e10080c7082e154295cc0b9040a06f295bc6ab0b5a0f4295ac18d0da2143a8d5c72f235548d60fe8061086a48d2065c0cb019a00928ecd1d906c14ace0b986b506354ac639785190a9d48fe100842f247d4abe10084350aa14ab609e868109414a9e13c865105814a862938c549b3713642608d9a9a934314012828505cd2b065608433085a35225d6c433084e2eca59fc42d17590b4617c813b0d060b42587c4c709a6360a584cb09169a2cb42618b4096132c245878d9489934a8459f84c916612d165a292a69d2b06740cf8e94a55716cc6394b4589ae2d12954c14d096548260fe9208a54f4a9c6ad84d916554a9e25f84c116612d1626a84bd16894a9634086a6821b044408681eca547135c2668d52a54313542658b28a53f1acc28e914ea53b035c8ad529b83020cba94cc18307da1442698c42f1a6135fe29184cd22ed2b066b384271afd2a9e5538da3158210bc6bf4aa7954e10e42188d7a954f2af42168aa6a52f184406c8422a52b0a6c93e90b0a52700fc09747d38fa61f8a92ed25d06fd475e10191d6a3eb1afc8fa520b8a5a482a948d291157a35ec2158d62a5234a44553842715414a4621a842f1a914a3e0c09160a51b0bbc543528b8c8619d22e4c7e106c1171e2e385610b914a2686580e8a423060490851818a72130409e91810aa14a1e023821ea50b01840b55283822e07c40d25281828a0b8a20bc41710232044428527f818206da93ec107052149ee0a684b0a35715348d586e8a4f30ddc1ba850ca4ef0fbc0c58510a4eb0784210479181d61e440d251f9a3f2069a939c7890f2d49c6023859b0f3949be8fc86e88f1f) (ReplayFast.packedGroup 6 0x4de639586590d4d4dde006801500e54dd6341813b22e14dce029805105d54dc639a81fd09b215429b3cf4b26ce394a9b7d0fb10f9200e3d3880321854db61cf8f7e87734dac1dc8e57073e39621dcc3ad07723dca9b1c20326c54dae72e8f7707463e029b4c3a31efd4d9e1d18f4ca6cb00ac72b5089962242221c5c38b0945465e08382948cf3465c88e8678a6c71cf49108678a2bb4574032536182e643b231cc6bf2321029e26a86390aa1028e053800301454d7e15981b6a26f00b4032913710a94d760c0832ca6b7196417e8fe484c7098c3095357840a06da99ec5b706fd048e091800701494cce44786a6a4fb0dc493e5313898e4c4a8c0c1fd230143f62c490fca6531a2c9ab44b78a2e12da5d6c72b17591e062c3878099c300a467052e98b024ba291ac4d72469105e2178416a22b12fc88a478f86761e3a8c9c58906f536560fb8d94a183464c86052f384024cf295dc51b266548ee25f923a9a2b0d5468a52b38b024ca2951c35125e54a6626c92a2a43307fc90c51fd840247f2458c51f11611dde29c8776a42b1a2c95d51e9867a4aca8f1c52f253127760fa91e8939f07dc90a47ed8a5a478a33cc73d0fd915062a08678925727749ad89cf066a24aa9adc337068624424eec9b713ba0cf448a5359874e0ecc7b953198b0a4c6211ac07f0ba608d29abc57b0af24d5686384b0a4b3145c92c5255840a49529a9c3eb01a6107a93dc69324f54d462d085a30e4d4d3e32182b50ce933962d28ce4975b132c5d642cf8d060b3a9a6c2391b514d2e2a7881108314d260c1850ea6871b240c1845b0a5e143a766c5d707e93a1629784689d0334b42158d249cff3b341518f449cf7081406681ec9cf339e473d9343075e3a1273dce791d0239ec1d38e7e9cf339e49a193491d0939e67408e78a6934d0c1e09040a68f3e441d48f829d0b3a1482d5343876a4d0a9a2c3a107663dfa9a1c3bb074641d2742c3c107524122740ce851d120e847404e8587660e747425341856606ea14bc647052d4cfe0fd81669b2b146c2a64ca983ea07fc0fd8a28973b14e429e8d9496f32de45ce8ca9022e2c725cec11d02322bf25bccacb16f2046c5ce50c1a1822d3486084bb1b291826304857ca67b031421c9289228522ae39e88aaa677031c21885f908314ce6321866ea277081405c913aa66f081c893533382ea4cca25bc4b7113649142a5533583ee0692999c1f7034d486e0fa921aa663215c98bc7eb22354c3e31a827ea4771cd40fe923b25594c3628d8aaa989b313425f8c4ea6073104627842d18a135b601a9302955f35b46c3842f155d220e2c88882a60b11fc332530380a63732878c03921e11df63ae877c8bd317a43f952fd8566438297dc107007604ba6e6c0f100d92c0e5818dcd16092c0e25f84d916054be601e90d8a5bf218c2da52a98b324412945c74921854a1e108858125f949f6080863b069149863fc876f2605496e04d8248a4871034421522387064984052479183e61e42909c03722d204ba8f2c2030e7a0d8488e9196a21749841bf50f9897e16d2228c74708a2216287ac03721e3014c03950d7820e0a5a721c09b0801383604d84049c13190c08382b7052d38166ab842d1ab12c3e61282f517fd210e026859f072918e68c786aa85031364587404b8c6a1e0c2c5836b054e210c07d86670cca07c40ba8639050209fc29084f7067a04ec41f88450f921f5c3cc82d10096484a700c73521d91d463a887f4824304843fc4df9812e177c1fa4df58192488a6f7c1f71bd737642a7483990721fc26f1c0fd0c661e726edc7390872450c6ecc87f0c4537362638ccc9b7f04242324da98da2063419746398c721ad41404bad8a72148c32b8777174f463c3534b3f975a2cfc5d34d158e7e442a2dbd25b0b6d32460eb91e4843b013410e477f8b4a32423b5c1230efe1daa683c71f0c55137634d84dc99ef1b142854ce584ae08aa670c0e3014d336e04080a099af020466b4cd98b320ebc024839499af17441f04ca38b320ebc97d4781855e43e40cc88890f0243c2648c2d30459321636386f29903166c9434c7b8b320ebc2dc41218f0604825c8c7190e262e2e33686f29713025404b832e970f1a4c9544b118102174486b83e0910b08fc0c4832891070adc94547db89f645323d8c73d0a9d1e7e0fa92428e3b4bcc43041dd800e0a020c9c5d30bdd04c63f588968107328c6f38dbf02624c3c6f18ddf1bb60a6c0418dcd057238342c5863503ba064c6ec93051c12172c44241939bbe0ae470681dd0b1600ec14d8de30e3a0d5438b8313032603dc3cf812b036a1bd468a479f86aa0d4c3708e01036a2e441a18d0683270c4c31a82810f7a220c0c941dd807611ec2468df91c02042487a41938cce1b7c70440839bc6376c0ee81e3022a0b0404181bb03261b5493e803301f60dac0f5820f06260fec6f7808722321ec4999875286930a043e1879e832738240c985cb0ba633820cbc8030fb5064e2c48033032d020e32880331bc6020c23e84891bf219040c98dd9260a38242e585630b1219bc36a8197a1fa37d41ce8dea83270d541898b5b062607ac1aa835706b20d4c08c819703260d2463d8c81190a0b2c586c7370d4e225c3f58360869336a40f5835506ae093458681eb06920b240ea87e906aa0d4c6068c1d0f7f1cdc1b0408381f6))) (q (q (ReplayFast.packedGroup 6 0xd0c5c94d1f9a3e0cd45e3538d8176100a898d38d053105fe4e7913102fd2b065608da31af610a46b14d219a420cdc1a18b969a432f2c19a8d20974f1cd45d348ad948a2a6a3ebc7250e4617641229421012207b23e6c34d0d060bcc13d88ad0f9a1f5ca22c2cf03920c6a8d5c6570996148c8d54a7b94f6109c53c5443885e348aa20c1310d514b2626d92c8a87f2a6c1a28a76a87b013410f52c980c205a2544c71b0e2a4b22380c5290e0129165228a47067a2a22a1dd0350af950e633582c0974b0ce419d8ba4948b0cdc1a18a44a86f07ec0f88a4699cf32c41798ce6a86b04ac15d543384061542a18c8870dc94bbe9c68024a51b1c6c73c816d0c013266089846894eb29d464c8a9894eb4a3417e82f714e94a369468bf4a5331c6c38f8a8785064a641964a83950e4bbc18082f915052a1e54c8a3d05ea2a1aa17d42f06820d0c521542f94ae0cfc540542d8e361c54379542b884e2aa2740ce811529134626484d109b6134c6a853559cba0ea47c04e879d0e4d5480054299cd640041d48ff8a84f04940db53cb8e361c7c9e54b27a84e2c9c5965427886610a459b542586723412a11c28311094d7e0c0935f06594e36392872302164e32a10c09326b5507e2b885770c2534265cf8d09067a35029f0c10902550b3609d82cc96870cdc5c744c189824f845a18b4aa7c313642638d92968712fc5a150958c860a522bac3750aea342e067841e97072e0c6568d0b06722e8269ec7350e6e34f2066c0cd00b141ce8398e83a12a0f041d38e82a12b3a3c1d4907aa0e73a1c83983af212933e6340868319f1353610181f703fa2b2a598c4d3098e3532595cb29165612e4598535b8bb209129aac15d1e213f3e93d8b089f9703340a480589dbb0a8c7e74b459fca3b741538fca96132d145844e798cd645e26ccd3e126a92e66199833f06822e6268dcb1f03e22e7a677c2fd19dd32860ba81731a352e561a0935a97072e545c1833519412e5619f8333172915d62b785749acf022c04481ec94cb29b42138a649ab3436473c44bd9ab2366425e8d669ab3135425f8d58a83b2b3c08e8b04a8370a0c8b0929983be0b9a268d2991b1213446b15419803a04aa69ac4d909a634d2a07c2f9281d505e1809416a80f501c3c2541789a6223231cc5390c7236528a8c6590e6a4542a0ac51b02ea43b295ac377256a2852a09c2f918e94f9e09e868109a60bfc9f35309a6121aaaa07c72b281d504626993e6a81f07c426981190cae4eeaa06cb57281704645f6468983e21a22593c42d164d0a2e145935ca81314949fa47cb859e1f2c3e388530f16223c3bb816709221a9a307c14d170e182c307871f06ee4f74657821505d54e2617e9388a80f05d43ab4d018ada15cc309435d83e234041ae488d823207ec1a18529111a34063f287e90f121e4c68053bb82761a0c9dd540585f62fd2a01c2e705ca0524115540182764f5a2bac5750c2549f6109927c8f5f05cc19c87aea7ff46f42a64bad83fa2eb29fec18127f70a0c19653f9842a086417253f7a31e1aa29fac1f10a9a213c4268789225a34066808166a2a345442a653f3907a22a29f8c5a10b814fbe2d085be8c13183430453ed85160cb29f5c72b0cae1a9a2a5c5250232152c8de8164a7cb05349f28b86a7d31c9439187a102554396872933ea7cf046c32e93baa7cb193417553e3807604aa9f0c37709554f7e2d78858a7bb08641bb864d0af94f6e1bc8402a7b30a1c17353d7899a07f408c91bf23194f5635f817b09ed1ab632086748d531ab437f86a8a7a7195c37453d181b607b29e7c52d0a214f3632e865918a94546427884d1122221c353870522a14e7e258939f09550e8684a9059074241ca9e5c51303be12ca9e4c11b16c54ed60fe813b27692c0632b865916014f1e32f8bf4a78b196432b8beca787053444f53c1a00a3fdc1d08fe8a77f111484853bd830614bc28851e78a62479a9ddd3090d4d4ee639a8550a76f007400b80daa76b46fc2a553b3850643da9d8c14d05d5050e0a184a0976f4ec45db8b82a763045c08c8cc8976f046c5db519ba336153a9d7c13b027a30029d6c1fd03f229b29d5c73518dd4ea65e284cd1771200e401821ca74f1cbc291854ca74b0a0c16053a3888a12829d0c527068619e29cfc14708d14e769a28f74a41304ec904539b850645829ccc28322c2077c175475d82760b3a3a5c75d0e954e5e288850b030e457a251c68109454e5639c8550a72704ec0b34e7d8e721522649cc931cf94576024915d240d4e462148d2ca71f1a0c17c86aaa4e749cc0b3538d821e07b29c5c6e30dbe406236bc6d710b54e2619f8678a70f06340c28468a70b0534174421d8b3e08725c5c1f5068622320b6c71b0e2a2e2a0b4c16d038605a2680c1c903491e3e397878e8983368c5a884c11b31326654182f314ed28be64c8d01145a0bcc5174d0185f20bfc53a4c99950e2fd41788a3c96272c4c5fa8c9905f22c1a589cd0105fe0bcc5894d019a020bc45a8538394de29949c0c42d14d94dee02b822c9b1b2bac61682f5180d029e39a80a69a734dec5a88d8d099a368a591cb231a7e133469c4d2f9a5e109c69e537f808e44da9becd2f085e34f29b4ce5b26d23dd29bdd37b1696132c59e537b89b2134c6c34ba78cb22e9c2a850b38d062eb273ece8f216639f2264d2990991) (ReplayFast.packedGroup 6 0x509c09380caa5331c6c388862aa4c316ec2de912a96631ccc2198b30a4431cdc101911b09aa4882916c30f05cd48566fa922710261ee26f7c7391bdd480619b8b5a9a132d74618833d18192e4e5c98d08a3cf3184636852116d1478e29294849ab74f046ad8ff1073a3ff23c0c02f0f01445628b9114a18308fca555089836a51b2790c1f9286d34f63998d3c9cf31b0473c4e838d1a4f623aec2f90eb933b634993e499d317fc900428b8d960a2a626c6c523cd2e2634993849643051c90a45758d9a478a228c37108a10d26109834884c714cc91640b3816615d459084c904c64ddca4180f104d209249ad92991d0527fe38d87150b4227fc3794b218aea13a24ffc66d0b8917669c893948aeb02cca4182630daa1c6c38a871f0aea2e241b983c904d21bcc37b94ad0cd60ff41fb8d0b151214b49cf85d911264fe4a0d82e5251a0adca4f85f316423e344ff8c4d2922517c30d842d21123af2626d0390c365242590cebf1e4240ec0cc94868bb31c7c1318b890e361c54379866b0aea1bdc035816d0a5a4e7c54483f71a160ff428a837304d20f2405980690736520c36a80dd0e4a1c8c1398249283e03bc07985d927d215f415d8595221a4bbc0f6823f026a2c8458e8d39218233a459a90af189a33b2590d001164240425c4c16d0aea09cc9f883cc8aeb098c03480f328e203bc1e380b300d61c6c38a871f04e609a437985750cd62a249c684e327d24e145c482baa3131cd42a650758bce34de87d837a993349841bf40b384e602ca140c00f002e01ca059c71b0e2a1bcc15a826f0502098c38f9377061a4dcc039947101664e64134935b04910a0614086110aea098ca2080f11743085c124428184c601a41cd944f0a2a526c17686d501ba1c6c38a871f193209bc0b694710de651949f8830d026a077c9cc814d079a0ff4134824926ae14b42ec86130b2a41d41408ce9205a4624a2f428185022c864ff8f9b0c3617b4439886d103a1d3422085b523ca1cd469b8ba127ae2c8283ac71f0e361c543799465061a0534a4f8f9c9933098c034871b0e2a1c7c13786f328e2326282dca0b142611144fe43b7876e41041d5905a876f0edc1cf90749adf004400c807289830e7c1db83b120e90a0626090c105022cd62168d6f09b22cd2a58c5a10c2552be45991a7091211bc78e53e9806e4fa2a56c05328e544c604a8507031d2e2638d92ef171244c2945d28b0fdd52ae0c4832ea95300cc76554a78a4a529628f8c60a94751741d883bf1cc9526e38d871505721bca131c27304c552668f28b5c9a3b05d40b98c1699db33b419a8d1ca387169c1144d598e72470c3104c99856a526a131cc991ab213a42648262a477308461e830115bd098e05d82690492176410b826f0e3e511c2ba944104c60ba47414c9981761c6c38a86f30cd605b49f886f71ab21c7ca2383d309c612cc2968c989d07224c7aa4d5984de02ec38d871505da48ec0b686f30dee092415a851504d23a0ca4b85d927de02ec6489161048a00346ac4e838bb2085c38a871b0dee145437982b502da4fbc176826f0e3e15d4a2082632932526ca2d8e82a9430a0c8b9523b8e361c5491d85a1224a1bca91dc0bb0e361c543798249056a085c2ec82690aea510413183d304de1c7ca4d5189a3ca2b746178c27231248eaa4fd0c115c6314c26c8c4ea93b2e1c271549b861a4ec42715465856a5192a33d4671859098e2d382629f7317442e98fb8a93330cc61d8c39085a525e61088ab1871525615a82ea86bb04641ae5493986630e42168c3a910322048ed549198de30b41808aeaa91f10a42198c44a91b2c9c5974ce9963a430445582809103220467452f5810e4bd2a45c473090a42a2a44c48b090611c478d54638022518aa43cac716d22dac5b081fd085a4722a42c51716cd520e1048366a90301343ce5479a8f20c32a3fc04700923caa771cedf1dda11ec771517d81fa11f48be547d8586513415e547b858651e616982c0a8ef0ff437b54758b1216147cf54738b4e08aaa38c5a704be08aa805d471092611f480554719fea11fc7f5546f8966138aa36c03b27c151ae3198666a8d306348b0546798360cd45b5546585d60c32a31c0210432518609582c0a66b0cd499a545f98562da419a8c189bd71ce46f5545d9fd239a41dd9004a8b7516c26a84d715d9516e57484db18d5516661e8c35099630e24f8d0c113e127fe2c08f9a85030a046c449f193fe27e425f89f0a5df08649774c99a29a326415d54578066124c8a554558c661982a29c64d193151462c48f7c9a3f0cd44e34d1b9a3e346aa20c71b0e2a1bcc0b69440a89f1c6c38a86f6a88319ac30453918e72376299ac1730f3d356e9e083b3074e3f9a6a9c2f9277534d68578fda964707ec18093a8963b2c8c69a8b1c9a37353468d4d2f8e6e51041b04d27821a1192598d3950b663762595cb2b1662354c25d8d5a9a4705d428d9334899f133c6928d231a4d133e69784332721132626484d1165a2cec2678b4ca7531cec1b0428185022cea58ecb1d163d33b69d48ad299d31cec310487f99da10b4674461f90fe187a67eccfd05ea2d2aa26c1070255348e2168d22963b132c58e51c98e724722923c1f1248d512e101873d0aa244748eb544987ce107aa23c1d903ce03d2a10c373079d347e6a681fb03ea2b3a5c9cd1f066e)) (q (ReplayFast.packedGroup 6 0x1b3429c89f913f64f2c22d86088d9b14f429c8d828d931b24366857c8f071814210416582ca0f9c386c53f0a7231120e9c70d038e074c381930882cb14ec29c8d850a7614e46cf81651c1e195c37c8da088a7033c21143939c5637540bbc03f21b1059629d853d0a7205946c8853f0a7a14e41f38d7082cb0594091853f0a7a14e41fb83fb1c56370c274839b0796388c6d880e3009210f4703839282cb1e0c40a878707f6383c2c581230a7e14ec29e85391692059402d83b510aa32446ae87ef156e1d2402e839308a5059629d85390f062d2440a878703be12d40918e0f038e074c381817702223614234849302ca1e2c44a8d9f0cba208c9c78ccf05da3a0c67d48238e1a071c0e9870321cd206e38f84b2902b1e0c29f853b0a7235dc0ed84231c1e1c6c38a853b0a7236146cf86570de636823c3c78302ee514c28a84b50246383c29d81c703a614e46c284931692367c32b8da10a6645845df8d190f0e059c17682f921ee33ea3c3c70d0a761c0c29c87870f1644b444a91a30d5634ec176836688a738dc6e283cb01c636ca0bbc4530f0605dc1ba8123004e383c29f853b0a720fec40a847b1c7e371c5078d7707be0fac25990c7006e511c6da80e3156d205629d85391b09114e707858b07f6205423d845310461fd48798383006236f240ac7831c1e14ec29c8dd3092636123c1ce0f0f0613ec29f85390a5a0f9c6b58d7d08f6390436f8e1e8f07383c29f853907ee14b41f38e2d1c3a35f2010c011004204aa295c00d28311376a2384b287bf168c345857c82ef0fb429f853b0a720fa46bb41238246186c0bb852b1c1e14fc29c843b102a205c3a4886d07be0e4471a417789ba383c0918177004e1e0a295c4dd1c1e048c0bb80270a561e0e1d383c11c464b2c6d9452b9c1e048c0bb861b1c16206c091861b0a7e14e470144dd9c1e048c0bb861b0a7e14e426e8e0b0f0614ac701881b9c460fdc717478389ba186c29f85390876205440d8749108e0f7ca6484831c6514ae2c18e451bd238d226ec3a7077a38ca1c8c6dd0bd905de2c183b30f06205440b87490fe20f7c8a080311b8a0dec23d8dd11c61048e7078583024638b41d984dd091a38e41c8874902ee1fbc71d837f006237b226ec5831c5a0ecc1bd87ef0e920f7c71c41778a7e14ec0bb43df874e0e42091c1231c92009c9658dbb078213746e583f91c7638e41c887ff10160f7a26ec027024639249658dbb078214fc29c80e3087a379440a41239c1e0ef426e84831c960ff41fb8dcb1c76048c40487fd1b9d13761de8e0f106e13721efc3df0a55381e40c87fe9bdb0f5ca6843e5a9560dfa1efc53f0a76021c2ea83e4804f009c1ef858f1c0e0e9c6f64e0b8a7e14e4a63843b1b83205c40443df87be3702701c3910ffe206421d4dfb802e04aa6f8c3c700e920de6f2883689bb14f429c84dc87bf14fc29c8e0b0c3610ec1ef88149bd316641c8869b0e924b7a6f2c7491b9f0e4471c4dc1804e163c7034db990d643726d6c00d00d9009e0138de88f0714fc29c861b08750f7e3a483911bd905de3ff874910161fbc1ef800306fd048e29f853b2989009e70794cb004e05dc0918dad0fe2205c3f787fb0a7e14e470594c7087a038c6e083fb1be114ae1238e1482ef15fc42a8dac82471fd442381231b7636e424694c882471fbc3a4853f0a7a048c24681771c69048e3fa88470246532470141238a7614e4725852b0dc23882013ce0f2996382c2b2857f0a7e14f401380430f060dec3f787f50e921fec41088470726531c22994c91c6238bc71a87db02451e0e01380431c1614fc29e848d092611ec3c187ef0e92534a3c1d1411c06373c6fd803121123702013ce0b29aa1e0c3f79141004e01b23c1d4d52306048e70587fb298e37c46e7849321e600cc3fc87f50f061dbc42394c91c060fec6e08de503320abc09154c98a7614e4a6454d581ba14fc29e85391c1610f440a88170e921fc48a0800129a70e4c6f654d19c96372c1fd8e3a88a714ec29e863308a5532ea658de8a99f0a0409554cd811e009270ec6df1c39532e1ce8deca9931b742954dd1891a124c71a90891ba1531e29f853b0ba20f721c8c53f0a7a0e42a62c08107bd530e084802482ef01241c940858f56021411b81770e8d09fe31d827ea98314cc37c54bf8ba20f8aa5ec3f71a1552ee2fc8525085a37baa5cc7390a9d289e52d806115ad28062b585630b89267e3238292932f265c5018a270cba267a4cbd3c7140219644cb53c78cae4f1aa5bc6490c8a1c9aa5ac68b0e4e192425954b38b4a08b2a55c8190fe518f631f863d0e4d526e359851d0dc946d606491b4a50b0d840e887e50f124a12a43c5f9086218828ecc1ff23b1521634084c70d55520e25881e7084543ae66d90eb19ad47668ec80eaa8e31f9488d546d827a1a0439b83610fca1e244188891267e4ab423f86a6894704f426384a2a50b07e494251c7a38e4ea237fc6ff06c1154639c8550a8cb1ccc21c8551109e2144448887b0d46510638586228aa3080421c8550a86f0c0488d54278bda48bc051541f807a4f962c790d8a79b4f349f253e98ac60fd29f2cbf518a6197c63953d9842a099290bd21705d54f060ff835e8f7714fc1a885ff0f7609529ccc64108c54e4615d864305314e16038804f084547ee21891faa6b7076c0f080b726ae) (ReplayFast.packedGroup 6 0x479a282c7270a0a37b277fd4ab087d3bf69d08b5e9dc70a0c1874e4b885a30ca724d0592132124c7884e478a5a0fd2722c09507e9390e2138cd29c834e845204d679ace4f4271fc2ff17cd38f66178e3b983a0cdc6394e3997e2132c5f64e33899638ca583cbb715a204745834e3785720c3a71ac4fb0a6938ce57184d918a538c6623842f18d138be32084689c5b51d47bd85811ef12c9663782ff17e52c5e592833b162d31fe1788c7e9c572da45b684d9158d32163a08c849c533bfc2418efc9c4f00c41bf4e25a6720aea711c03306fd077618981dd046d38863fb837a8aa7154c1bf4e1f8066123c3d94b8d82ea2e3270ec1f70a36153a70ac5330811383e10093b89c1b1a4c9d84e0b89f6514a3b6c76d1935113e02483710e921d1c22792d49c070cb497f4deda96e11a26f4c5910ced37963208dd989f611a26eac29b27991e5e09d87970eb92e9619a91dc971b07dc28d94b9248a13da5bbcb7717322e945c64dd3818206f26e8c7e9102610c42fc80c7240a031c21887e90ef238340744dcf8a8648a2440c4311101372e12e822a9b934a3c19686cb0ced07160678625288e0f3c1fc8d0a81db00dca6140e781ce07140764dc78e661f943f3889110f651043554dc5869e04ec3cc4dc383be0cb2413c54d0932209c42645218e6205d4290879e9b7b031c8fd4dbb8d1a0ba41758287061d36de2a7924509f136d636593ec9b671b1c34346718ac219c230fc4390c3e450a13dc33b04f51bd632886f49b630c145c447238e361c8c38a9351224936b62fd8dab8e72154421c8dd89b43402c7714d91a78a2fda6c2d453170d360e159830e9af71114956427f820209fa6bbc71f295a0ba26abc1fb28d9351ea2992c50579345e1d98d169a7700c48a04d19873a3e0268bd10b01450f9601883e5088133ee2b585630b8115a62b885690b8116fe2b585630b7d313610b93d8977f0a141714bbd8e6e04f48729484968305f40db4ab386aa0d5c15982908f8303ec987932d0f8128760fd81ff1471205610794808f8b00546d6478b88723112158d26310a909ee179827b0d6a19643c587c505611e2e3e387d128891c362a8911d27511c2628b9259248a226a381c51f24d918fea038166831714b493b41878316061a29bc03529990046008870c87e72f0c21b8a5083a71cfc337401180221e2a0e3c1c709c50046008871508c1071e0e98422802314e40088c4e82cb045c663401187e6004429d853d0a72364450e8165038e2ef40e7866f0b220f9c1ff41cf8c7e19049a441c78a7a14e46cb85370a5236ac0e386050c7a20dc33741c78a7a14e429d8d910e12073c0e38d931b2e19441f391df102a345c320833d0cde1c0c2c88e4282cb0fcc29e8539143a365c29d8d910022194438481cf038e05942c8858d228a364c28a83e70a5e100c5de809b0e060cf468b88a7831a1bac23388a68e0747e48a74165802228741f9853d0a72365c29d8d910ca21c240e781c70e0619bc32083e70a5e1bac5de8d17067a05945a04a1d8a7614e429e83f31b220044296853b0a7214f46c886c507ce4e5c320881493bf0634453c6d10659211e45387eb06bd0fce1f9878a906f163431543f387e611861f3841c87e71c7c1f981e709661174008864106ee106c06b80d303c21fb41c9866f004a164405f840287e751243c543938ad215ec33741658a5249bc38041238b1a19ba013c7150e26520a008c70d1c1e05943c58011004e0e4c29e8539083a107c38f81e70962211c50e4027804e1c340b2853d0a72048a013c70d0f160594013853d0a720ddc1f940118e1a1e2c0b28027002211841b9853d0a720fce6c1845b13f20fca230c53d0a720594386801102472e746c14011802205940918e0f08c2277c1e4883688c305943c5870d07ce107420f871f03ce034c06b84b10e1a0dcc008878b004e14f429c8a070c1211841c3802493bf383c0b2878b0e1a0f9c29e8539102a0ff44ef8bbf08e22acc6da4bbf8e1a059429e85391b6e2acea5e80e3173a2aca4efcdc708e2372241bce4708e238fa0c3c18700490e4e1c98487090611c471484fb1c490e4e713847b091a38f427d8e4480230594013853f0a7200446a38bbf07120e4c1d283bf1b650e4e71983a91b6d00463c58165004e14e41c98377106e116c00889df07e7182420e842307e6079ca1d401187261e2c41b845b06ee05940138bbf21b20f9c008860908392efe5df8e27073a38ca5dfc3a50762388a41bc78b0a7a14e46ab83e70a7a14e441b43938f160f9c29e8539177e1e2c09180271c1e313428981e1084218146c193ef0725313638d841c977f05945cec4ad0956079c38f84228f0f00dc9f043939c7e11ec23f839282cb14e40b287868d9b107420f871f03a7079c259416582ca074c366841d083e1c6c0f085128d9b074c0b2841d02ca074c411852d0d99211e29688228d9b074c36680271c1e14f429c8847143b365c32b8b9c908f0ddc22d86091432195c50e4837883a342c3028ab3086e364a411c41d083e1c6c93548158a16143438d927483a71b34707853f0a72074c6be86571af51bae0c686ea83a71b340b281230a5a14e429f8c4d17621b1428881d70a7214fc25a8b37023235ec0e982ed06020d9c69646cd8a7614e43668d848f1714e43c3c53b18c11b3629f85391ad6059420e802702ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1af64798d9510ae07dc39a817b0a760d343418dc50c7217fc47a468991a2231446380c90bfe4dd445e44b792f623cc1ba8377144612dc4fe8a171426445428b8a0b170e26cc34486bd0a92213c448870324da26442ff86cd13d91c0e34188f305ee19e435383350ca2530449446bd86ea0ddc36689ed24d617fc46f8991265a49b447f91a912511a261bb911514162e1c4d986830d7e14e428b834d11e618e442d892910961ddc100932d11bd12de51186d5069a25ec4798369096e27dc45d8a111e2e14e434489e923f64f2c4c688d70bf6080421c85511b5a212c8e485af0b62216c35c86bd22091a2629c8f17069a23cc1bb85f9085a1a2442d86af0d721af4381892303ee05cc8c68857117249b44c680c911f246046e28a04917323cc8d24703885a17e445d86d50e0623cca19885110f6080c1b491c90c4616bca6547038a661a1c4a7468991e6212c8c6855112464cb446b44b794460d344bd83770a761afc25b930913f6510443087df0d1226bc5c38a09088a1c0a344c53b144651044bd930910b61e144fd88f309ee23ec17c813b0d111c0e38184f7a8760dcc1ba83fe828711140a144b7944625ec47984b709ee4f2c45c85f90bf627944c391150a2e49b44d2898b85ee479245cca2312f60ddc45c898b134f1a0434190e693170d344798639123a258e299910a9173288c25b84f7117210b435f853b069a25ec47991150a2e1524425885b0d06258a45cd3cb069a25ec47989e5222a26943418639265a246227bc6bf0a760d344bd837506ee234c88a88d5118e1a0c27b885b10964b6c21686cd11a113de2fc85fb11a247ec46244b782f61afc29d834d12f623cc10084390aa2212c27b8681096e22e227bc8f30aa2212c29d897b06ee13dc4f98b87134e1a0c45cc85b0bf217ec9b589e489ef23cc2a8884b107610e4100853b0daa145c6db84f7088e531c45c94cd0d06216c2fc85fb13ce47ec4c554cd91e61544428887b109610e41b494cd10b618846ed867f0ba2532e2d89104a98f23cc2a88857109608041bb94c7299a216c33d84b3026a1e6406280c7299553362fc85fb299726948fd9482a98f23cc2a8884b04021a0c42d85f90bf6531c93682f70e19531e1ba83770d9a261a998d1a5129d437e17b911a9e2f0ddc340868314093c3e86f8c7a9deb103477a4f0186e60ddc82b849321213bde78b847b1ded3bd61b98f0508f63bd2759c37506ee3c24787840d1e011e762498eb3036a3c22226c38d089a1e72922d33128651f1e2169244859f236c4f1853b29021f1c3ab94c7059e05ec13c928f138d532693a894e9b2b1cd46ca54c7924e520446d817513c61d5a8ded1bd231152161bb8681290951161ba837710b64af43599444a33b08048ce54c585060aeaa61c5fb16614c5e98b8896a97b1d0c99b530986ee1a04341930897170c045c549e3818e03144f151a1867a46824d2c377134a2e1c4f348c786ee231aa57c179236152ae1bb813d02764f62a42c68327b1520e1bb8985170e262a4b1c37712c62e1c49f526386ee1a0434192628e3b17fc38e543d91e60282a18d437129d45b606081be940b28145c389aa9a3f50c442648818bf222024f0c3430a4123ce25a943d06e623cc1e780bb22d9240668f892691e724044f088f2819f033c210483990720df2824c3bd209152061a5835124da263aa3ac2310491511650886eb138d51062fc85fb13c727ac8fd898e93c3278426c89e2a87b0dcc1ba84029437031c46949019202135c26d8a1a920323ec26a8900a87714cc493536ba3f62622975d2eb278149660fa81750349479e35987310dd1478e3e991e883cb0794393495586e60ddc4aa91e708f2123c8304f0b857204ba4aac37306ea0ddc77d8f0b1e323c7c276847512a941ee9368988900f0e742068e27100e335a5ccc18106512dde1d0839d076641ea050c0a10736254400d801300e525564fb925923c648a4501455384e2253a200cb7717310f8605d840081433e041ba8f891f1a10344aa936b01ba02ec74f8031010202843b2876f0ff61fe42a983e0a6d745b44a8495592a245b41b9837520a241149e58955081a41624a8c37326d62542a10c28305ca0b8c38c8dc292a350844a8508386e60dd41bb905108f6420aa0cc5890bd643ec42a54078b3e50f29f7c37306ee469c8358f239e4611f485353ed8e321bca9ecc9b5170e28329e8c34f06a226129e6c52d24b14f2e1ba8d0aa78b12d4a5753bb818a4ee610080e8a76302e4201528984024a242a7538f840210e46ac534186ea4772996c37306ea02e42998406845b0b6c116530f86ee04ec09e9309935e2e1c50448c7918e2e1c46a52df83ae449a96dd371117949e63e482d0944749e450d8739144549e63998735142d49d61038366a4df42ec132526d84ce253a935c42f087227b2931c90f170e247a92cc37506ee33da922c5f9239148a691485290a4e27ea914c91d0a46249a902c28305792cc626a8b30a3f718441ba80d9084106ee0ef81d9037547e6852906708f642aa8f3c37306ee4294833847d1e3d478e0c19278a3bf442c48e51dd8c0a107288ec741040e44728d1c377027604f4873511da6824cda885c0c106e60dd420050e7934e2e1c4f950e58cae134c9dd4b7786862dda5cccb7717324b6a7a3cf471daa0a947614f4785460abc7a3500ba3c6) (ReplayFast.packedGroup 6 0x214c39a86bd0a7e0dd41bb86eb00360d3c34193eb05ee49b40a088610d66259a0a0c5ff1261006e1bb83750dd623cc4bd83e112b6260c29188e3109a221c0a0873506e626ac35986e9003649b41a188b9121d006e2bc85670cde05044bd87351306256c47983e10a46238c426888729361acc425880f109e20a442988570d7a14fc00d83690ade0ddc9e8822f130a17fc064922719d221841ed83d90cf61a0433e867f135212cc477813503fa1e642788179092a125c7d88589006620520a0c97b0e6a1af429f895b07c209d4479837306ea0ddc32b865d0cb619544cb89d1290a1bac50a851711c6213c429883111be0f640a089b5069e050c506834908f613bc820841310c10d264ad83e10af2159c337897b1e021c0a0a0c37706ea27443758a1511e60da45c38283141a111483884a11fa60e340a083488d9b111425081c923611af64ad83e10af2159c337827511e60dcc1ba83770d7a417c848909908ea11f484e8ef70d9a26ec37588ed0a691b361ba83770d9a138a35ec95b07c209d44bd837506ee195c32d88df13a227bc50f86eb23f64f2c9a0841d142a264c4708a250be6145c97982011622356225bc34b06a241ea1f0c27512f60dcc1ba837700221af425b89bd14061bac39589f70d6627ec38e89e5085e1e74469853507c11c768fd871d06a226223cec37506e610bc9d888d28d7b1af446b847d106a22ec46a879d0af2159c33782750046004c1ba83770a6a1bac4e388cb137610340958f0491af20d445d88d50f3a15e42b3866f04ea0dd41bb9079081a23fa41ac8d512f6195c496837706ea09d44e886eb142a05d435e849308f6008c009883502563aca41ac92d00220dd447c89ef141a47ec685841f13262384061835103e6240ca5588349177235435e85790ace19bc011837300260ddc46b88f508ea22ea47ac02300260ddc854848f02563c7246bc02300260ddc246847b092604ac78d48d5a2161af44bd851511aa195c23d8493143e240ca4288f306ee07f4a558777109e1e24418816709420be49ec48d58f3a15e42b3866f12f623cc1ba837711aa429c83c840d09c6126c36688f491ab14bc35e879d0af2159c337897b08fa23dc46b844511a923de1b98375081a3c14476c1b508051af635e88f70a5e23dc3ce897b06e60ddc4808657142a287c4769043081a27bc9e5934111c210e451248ed8cae145423f88ec920315e42b3866f06e60ddc83283752096235c222897b11ab23549a088f491ab25ec46a88f593de26944f588bd11e923561ba837727961b3446a89011411235e1ba837713d24f2c9a086cd1422235c480c43920b523de88586bd8f3a15e42b3866f12f60dcc1ba837711ee240448689190cae24b495a851f20c6411c222840d0d7a283248cc37306ee41b483284ed124614a495a490d8af2159c337827512f60dcc4e889c30cae147483649018af2159c337827512f60dcc1ba83770dd6208c4e889bb0cae412a47bc5790ace19bc4bd802306e6004c1bb88f720ca195c496812b1206046477c48f78af2159c337827506e60dd41bb88f7209623fe29a86eb1376271c465d3cb2682232c21c89ca91f30dd41bb849b0d9a26944f78919281e23d247bc79d0af2159c337827512f6008c009837506ee195c23f89d10dd628542228a0d0d9a27bc0958ef48f3b15e42b3866f04ea25ec1b9837506ee1e7482790550cae11dc23f89d10dd62854476c445141a1c0e1bb8b87136a23cc50f89030e0607f4a5582f9237d1e762bc85670cde0dd43ce88f706ee421c23a88ed08fa3c340da8373080522f634188bc8f3b23dc2bc85670cde25ec479837506ee195c32d848d210611ec476906f0f3a0e7450f8e271206138c3f7849b170e1c0c3a489b5109e430c93c48f78046004c1ba837711ee11ec249812b1e1123de2bc85670cde008c009837506ee421c23e812b1e191e761ba837708f61e72476c37306ea0ddc829908508f64232471c7350a91237e1b9837506ee413423d907e91a31b1c8bc48c786ee26fc5c389a0918b420436f9028917704ac8bf4275917609d448548bd85f22eb245dc37306ea22e6060840291370cdc8bb471d91e647ec9e593411312234c4fe85510bf64642050c377170e23cc27180a08e071ddc0fe890284eb09d44c1819124521c0c47b8703096e25ec39586b502e60d340f891a31136262438e89e511724f2c06288d2917323cc87689fa8e3b14fc38e489ba34607c44bd91fb24da27945c5853f0fd207541348a1a8e9727949e588d28e070cf44bd81910af2159c13a866f00460dcc00983770cae04ac81146bd8d9a27ba13ad3cd04e91a263a580668c731a049f9889a8aa707ec9d4435d8e6e0c041ae44b792f60ddc4d3427592ce12dc4bd827502f60c441b9837507fe100c28a943b0a66026c2a9873712021e7a13ac97b11e60dcc1ba827512c624746ca851b109a44b4201809b2436154a13ac37306ea09d429983fe84eb145c4bd91150e6a4d0435f853b069a23cc1bb827524c6246448f8b87121e262c936890d0bfe216c425877703fa238a13ac8f304ea4694936427591e625ec88a9341287a4cc40fb897b0e6a05ec35f853b069a18e413a86888c7323cc4bd8d9510ae07dc0bd853b0c72261ca4180c71b8a23b231cc97b0e6a0d344798377018a505409a86bd134a17fc31c867b28dd)) (q (ReplayFast.packedGroup 6 0x934127853906a20c5c164873d0fda22e6138894a916f080c10081f7122a09bc45f47ed8e6a1ce4510479f916e1e7c4eb8925043208547068a070a7a07d410b81a122e627140b982cb0492026c05d88d9018a1fb43f493c10e6e28623f6c1a105960d4410c82150f2607540d3813511711e7e45b8219042e06848b9879f02de22ec124809b0176475c3f487791192244445f817b247e24843f68916919305bc10c8217034245cc0b981751192270491f87ed137122ee4db817312291e7e16588350f3e093410a8f288f3f22dc10c8217034245cc45d8911136e1cf4124809b041a1e7c39f88c6917722dc45d48c78342145437b86e98d8a1ba245dc94b0e7a3534483853903420b2c1a88219042a085c8eb87e90492075404d8135266a22e61758515246122de10c82151c1a085c0d0917305960d4413782711286241c4b5897112be239c46181730e72031421c91808043068410c8021057522ce28d8848906b20d4138883503420b2c483896b12e209bc39c88c3087245243dc88532286387428a896511031b143434835929620d44408335120d220610b8f36906b086410b81a122e6250a18ec7e90ef20b2c10b925b243108ce18d82330639205640592f48e0743542f64579899a47921c9c1830a5e4ae20d0c1a10ade241a198c0c1049106864bf833103410836165824b042e4c8c12441a1841a06444958943041a252c0fa8173032227743f487e10f261f448f488150a522e8404d81a107261c0c2bc8994902b1cc40b9821724b61e7a198c33112fd148688c87ab1b710cc610c82170652060410685210661201601892d88a43252c1a189068663083410c821706520604198894b12ca241c92d8520841b09bc10647cb818216761038804841b09c44b582cb042e230c4b8897f041a250c2ce8907040e1f2c92d92f28f97145428c89650306374a2cec217067a149c0b9925b23a9083621c88b7059608641068217173204fc4e78906846708cc2ce47038726518a305ce0d09c50c6610c82151c1a27c2165c92f059609a446142cb859624bc133894a859725ac10080dd125e172430582cb0e06475c18c895285970b2c4978335066e25fc4838215042e14cc54480c124dd182e135897085970b2c49743198a2a3742165c60b12850b2618c82c9059645c23d7c4cb274d1e7639f862a8ebb14944e9474b924a0cd44e2471d919a232419a88be8e0747f48e8842d119d1bd629391d08dd31bd450786e912491bd637a89210a2e246a37ac51b0a4a27d2374c51f13f11af607892cb080518fe0ff93a88c17086410b83290656078438d8c4c8bff07fc44045c981b21844626459f886a48822bcc2a71ee115be0608ba0804349d40104331831a0cc22b3c219042e45ca29fc60b04c913de26c915089e30c1499b44ef8e321c4c96f832c896f1a0c09d87890f9222440b3875d0d4e125608a92a688e3181c6bb446da34e22cc9e28f2280e300e403843e18b3e20521bbc02d21f90dd6243847120c50dce241848108da41921b4cead205e066c77743318432085c36883308693313c5b18c2527423152167c4e924f509d664881b6845f07ec8e3933e84133d347a7840d1ea106ee2c5838082f33ba430d8eea82871cf492241418a4a1eba050c1d9224d008e10280b922a5006e397854c802725ec475801306020502009c1431216050c00d80130a66477a009c17900364a3c13c86c706ee0dd437588eb014207f44bd88f30376004c9fe820913561fa428b88530eed004e47985790046159c00983770cea04bc14a949d27dd08260bc818100364a3c05088eb12f614cc88e9430837707f439a868302761f2a0bcc14311d602840fe897b0e6a006c13a88f306ee26f44898179279a14cc4e185170eee213c3c488910412059c08a895509c6126c0dd88c709661a0c38987190dea1a9a104c8eb003625ec17683012991050e4bd80a10e6a23ac00d827511e6050c4de918d279a213c4e1883102f24f5c17c8d7b118d05e64758275027604f4463414386ee0dd4375897b11d605e4180814312f623ac18080a111e627dc28d91e482f30ddc1ba86eb12f6028439a88eb11e649b40a08143096e27dc8d18989282a0314064874a828725ec050873511d623cc1b98377231a213c44893d7246604d402d895109d2138c259867b256d050693688eb04ea25ec17682f905fe24fc8d68140814323ac00d827512f623cc4fd89c729024c3c9e68a110286236c0fc89e302f2253c3a0820901420bb417c82ff224e26bc4cd81d72735082627b801a82f3050c46d89e311d607e400d93cd142209d44e386c7261e25ec984948113f623cc39b83012822266c050892727fa26bc16785c8814314ec050414380364f34508853b11d64c3ca408275138e27ec4bd88f32796455c4f5892703e204640ba8143060249cc0648269131d050e00d93cd142209d44e39157124e05d447589fb023207c49e589eb0a764c3ca4088f324da253c4c787410412032489382ed24e5028608c863e8037006c50f895b12f6195c395801b0d7a14fc1f085790ace19bc47983750142520498489af11f60be49f5888f210241dc209944481430ddc5c3895b12f6195c00d83e10af2159c337827506ea271c50486eb277e284200dc0a1003505064a39421126d006e13a894711e625ec1f0895b1306148c471884f1122) (ReplayFast.packedGroup 6 0x279e45f84ac93cb45bc20249e394f629fa3b5c0fd033200bc3b580a293b7191c14a49d9841e3cb24ebc429084e36924eac429176126f64de89d50852390a4eac9bd198210cc65f49d38bb60fd2284c50903c5274637185ec939b3e4c7c786e31ec9272e531842f18652726a218a8e938f271c6be842b157d271e21a942a938b091c20249c38d921442193c327048911ae065802508d602ac4e0c18707de02624dfce971eae066c76249bd997232cc2168cb6831306244ddc18500490ede532842b086a31121d0c3b7074126e606580f4920324049b849b79b52514a47ec8fd1d8d26d62299384936726cc4da8a631872114c72549b5886610a45368453188926ce61d8c6914de109c2298c4693630f7c6cc49af899a046c17d873d067e5022050c283014126b68b7840292d714a44b549ab81a2099202bc05700aa07b24d4cce50491269e2168a3888af18cc22b49a580920ebc0ae802b00cd268e5c484669343162c8dc499f803a04ba4c5c0371315267604981ec9337081c8d945438a86493a48ac5431229241e2a189069333150c4cf49978a86359a282c5430a0926562a18dec9327150c92649918a86349a4c7c54329690a5e2a18296931b150ca5b463d8a8618f24c5c54321c526262a18e7a930f150c9a8485d8a8621724c2c5431a29191e2a18646821b150c08648c98a8623224c1c543244925fe2a191749133150c44c497b8a8645924b8c543222d1e862a187a08e4f150c39341ed8a8607b24b5c72b27a5259e01a8dcc92cb458433746458ada19148f882ea9247186c88045439246150a4b1d10706f5257e6c984291ae1256e1398a78916b038c45a495584ae09224a9c5650b8124de2c5893692a32984615894f885e308a4a5d18705d5251e1e785c6928747b41359186927f09c42e3493b8ada19d23bfc0530efd150e2a184e31bfd11ce23983ab100124de15391ae84ff1ef413f4801893a24b440092d092632b7c17d8c20825300dc09445c38b4a170a497c19b1c3d24b624e90c29257127494549298cce156c89e49278b662db2451c8a3175d048687980330241249613582289247150ca4f4917922e35aa490c517149d247e0228688923b214486493b892372aac2918aba923310c46b548a396862e6a388c8a50fbe228c41886cc89df0cdc33c40a1860a13bc54382e70e22028248bc42f0862361a48ac035249d244e4898e3318a61334576491395d231ac2698c4e9223041c15b812e921f3c3c96a445781fa11f422b48eb91d6051c256490d8eca4b62485c0c511dd06360c686d127f523fe292852316ca23fc62f4907919206e2481c17d03710c5e9fe828311860c5a47fc53311fe45b2480c8570fd650da47fd4c118b231741318ae5293e38dc1318c2704061cf408a86511aa6300418088ff0d521a9c2d6867b12021e240b3813505ce38248ab8a690e1a316c544879c9203098ca388c2691ff098c98b8c2684c7081c3a0826704c523f67b882a71e8123ee06b802482d707440b548f9840246aa47bc241172215f247ac0bd015a22fa479c641270e4582478c17503ee36da477c4390402467a476c431270123ae255927b0d160a52473c26b25fd15c62b885a500b20092470c6c50de5237e05580f481db00fc9674013802603b229bc0130a6d1b2600986c887bf004c1ef41878026061a46ec013168105f6009817c91b7004c9ad48d98026480a46bc01324c1235600992ee91a7004c946460980261822467c01324a9032e00980ca919b004c6a448cb802632ba464c01324a102a600980a88c03004c30048c7802644aa461c013218922fe00990c6804b004c012457d802615f245dcb0317e922e689f922f0bd522de9a38e60906b149c6ed4315862a100a1bece0d06190796018837c83c7078c0f2480789c60f4a2a5c4cd0a9505060fb814086eb120c1ba47ed8b12201a3cfc0371e1510061ad84008e471c94391470d84061c323cbc73d28651d7636293ce8e97080c50e471d828a2efa380c107156500460088e18859700446fb40d18026092c16580d0809714ec02546e9869e4dd22b7c1f72335152e0f8854a8a6307c438044b7a6b24e7218ec48b29150c6606b8058862f1c641754315881214bc1fa42c98b12179a010c56f0041093e29892b8841b09c418641a189b24dc417c84b7109d00864b58317116e14e4164826f041a008412788350432085c0d0917305960d444e488dd062a0c4c0628a210f2e23f218bc2c904de085c165824901360c5c97988c2862f0b240d085150dd21a1a164c2c9049e245410c8217034245cc4eb820d13b20b2c124809b01761c743ae92f28593085c1248219042e06848b9824f0e9608340108907066a272405d871d08720c7486f89cc841b093c10c8217034245cc45c82c9120d008610c8217034245cc1658351042a0c5c010820d04e21cfc13989a3122a22ec4668e0d018a2754463831911e2276c09e8e0080430c5c1278219042e06848b989c5124a26b44eb833900422662106c317049e086410b81a122e6241c10689c91362276419c899d00430c14010420d841a093c41a8219042e06848b9826f1276086410a8e0d11861ce41658351018a10e44a1895f11ce0c548c04317920e085c0d0824f043245cc164c3351285093e3cf893b0432085c0d0917312860854794883512d622dc10c8f410596))) (q (q (ReplayFast.packedGroup 6 0x19163268644977b0c045de47c383ee44d23e0c431239d0c96325832483d7086c0f542a7854e1f02025c7c300953ebe0f992ea856300b41584efb85f243926e4c5d3283115760c08dc8889f1574227408584220212714c4b928d90d76269835c9a2f161468b4bbd898e2ef2467c021119d23369fc88cc851f00844694185830a0a3a600c48118012ace77d8ab31c513bee833906b09223bea7b9cf731f5e16241bd87f310de44048818fc69f5f3ecc845907d212e021c7e44f739f8a41447d79045010e416279ed2dd04824f726f6cf3d1bda3e32694c0211a5130062438c0093e327c47a84dcf9b9e3e3279bd3731cf52f1e0b99282973f2f1c5cf834106862e02797cc2b17e20bec5744f2585ce4fe44614af795ee08541714f2386022d7278ec46d1973314c612830115c50e8e1d18cb89e3730ac635830115d124c64988be8973f32ac1a28b9e978f2f1c6a0833f19a933be17182e904322a1a46cd3f911b1288e51182ef19dd0a3e010828f065d2c3e08781ec874b2c3c571439f874a3fa41cf8ff6819700840654f0f96be30fc1a18c209a1334247874bf9981a2fe417b8c1c989b31345774f179cee2232684cd0906860cd460f4f0f96de48045ae488d98da2ba46278c2b111a2da273fce7f1ed13c365f88c6d068a2da2147c241051e0cb2687c3351a1d34a63008d289e17024c1224cbb96f632941a18cba880310046844f09917e0162782c10d13293c063978d1f0a9d2f2e5e587269dff1cfc37b4efd8c0e470a77cc05704553bde2de857c9d1b1b7c7464ef58c7a4922777c6c50e4d3bae39f92990ded3ba60928127004902e610280b901e9345e0188d1699e71c646794df79dd237dc1df83a9204d3ba673a902d075a409269bc3a91ee525ee2c48d370bd50ec601b94ce874b0ec41d28fe683d707ac4bd4ecd8c56451476643af875e396a773c021037a06fc01b817c9dc72a1c7214eb3830e1432756d2a116c53a46233846c864b0c9408782989cf70d5c461802503da043c1754a4f949e07b23ddc0c90f7506e664881b890d3161443485b49cef2ba461582f5180939ce3d0812a942725fc5094d578a4a148c5b74c5f8e6e4cd25bbcc7315de30c462a8c5f0602355a260c63d0cdd0e861d084c116ee41141d39068898313041d290489ce300cc7484e658d1625c2347c68f0b5527865638aef15ba27845734e618e7e18ac38d94768e2f1c5c392862a9c97517472583c1076a3fc2683c7131a0d392e73283b31cd9390e1748ee305d50b3e16784e69c670b641864e2791860c3270fcae118920c046114e198ac215b43374095812a061c1fa4e0787823962700c3a7075239826e8cdd11efe3e341d68e5a9bff3bfc8a04df79ce60e9473b4ded9e5e3e040438f88942f490c2068a16810f17540434dd38b12123436e9074810f021c2068865248537469aa83bf074a3962674cce9074a0ec47b94dcfa6da3dd26e6c0210049370693d949e9b6f0d5c2be8a870c8e500a1f0c36d07c1365631a8f949b1f3e2474f8f8119af103466b8dc1087d362661081431871361e04980249af731b4a258c309ae32b5c56e82fd15d935ae19182bc9acf0534349828305d51a562d186949a9318f432382c098ff0be452e4af7950e0b9a579ca8705d50486249812093f727ec57982ff18fd2bce5798af69a5317842be4d27930e449268ccc190d6a31b2355c7330d5534562c594511f4530065598f2492e30d543938971180107a639081e9096133ce2f083de99cb1c646724ce99a323dda579c2f315e533962f08a8699c7100c20483ed0a692ede2d5857c949f00545274b3d931a457a1f5c3eb084113de0fe84f6960f2edc5838b3c99bf015c11341b9840a06e2660ca870e4d32e65848c21187e3bf461c4caf929e2982626c2f51815311e25a8fce91d7444c4754c018d9615f25e5cdcf0d1e15f25dfcb0505f2325a4fcc9f91a7d2e9e34182f3174d246e48d85170a322ac25dcc1fd14612a96552842d15592eb6851869d213d2e8627d8df8973304348af4b8b9c6a100a5a1cb43091e12447fa4b439fde124c80c4b41891a3b9a588cd891b1e149c5dc4b039796148c5e24abb892612448334ab38912122c242906c955739a480283af1fed2a1e348868d0af929f636481870a21176e2ed872694f7373c8b74a658e661cd46b04a4f803a053a51bc4d3023605a2516c6470a8912a6254814e944b192c36943a387462894739839d1ce128961d483b5203d288e66f82f31a51288604880da8d432884350903f0d3e40e2350c69d0d4240f2000c001072d28867f28fe10d363f7250fc0210e7e287646b86f2845b16a411641b39d02109c54841ad836606b40f649f193e23b2a50dd479061d28661d7915c942f381c21f4a159ec6283c9904a13829e07b2147c28f0af90e8e8128e7507464082508cdbb0619283e7b1840d1ec128362c2933c8b6f16142db8e269417011c2cd9326941310d46554a07855a3dc2502c1070049280e5018a05145a04745144a058232046c5214a03946e29f408b8a4c93fb1b244e949fb97ea504c57849f985e6338a4fbc1870a1d27be21989ee93eb09042f049f38d92142a4f8c2ad1f2927be2138cf293db1b8c37090a293d71714187830d0b4652524f4c86f0ffd115624e84ed08a911662ad85cb08b213ac1fa44558ff62084a5f800708a9) (ReplayFast.packedGroup 6 0x1d49d2826901e2183e12492ff2719176e61f8c21066e303a13fc341067e2eba132c5170a46357a111c26504e6088c186830f056a09fc2ed860f258e00e4683937300d9183e12383cd0b7616f431486270c7a26b22edc30f056a0c34135827302664a642718b871c1a19048f881eb0ac2074a13fc22304ca0c3c15a830d04e61f140108249006a35b40368e2726e636ec38987190e3e341c41b8ce507f61bdc091426584460994186830f0c1e03bc07880f300d21e7c15a806b0c8a182c07880ef004209a43f68591258e01ac03480f301ba0e6c6e0827f0cd602cc80f9021080a1bb437787270d2223dc7cd85db28ce408c81645db9f3a186c7c6427f8e8a19bc346827f0bb51fb601083cd12a6163480f90212719191607980ef05b638cc46e81ec8c1f41a4132427fa6a639ea132c22300421f147e28277252e0c3418782b504fe0994307823d04b2095c32292c7007216447588e271b75191618683cd12a638c43f6840907ea14b4091460f80421f147e28277061e0ad4124827f861a00d46b682471c4e361a132c22304ee0c3c15a830d0492095c3054223861e09fc132830d24f61a4c0a68b8702660f1c11192990b263ec47e2802104d6191423486010c1e35b412385ab119715f41f68d288c1f36fc2014223861a49ec09983c70b261a4c7d88b871f8a008413b88cb04461d14832824928f609647584223829a1a4c30782eb04be088c829460f8d260b4c143860f20a9246601a8d6d13551e062498f9484cb09fc3e28021061a09943c083c9079616ec2de8919006a35b44618dbb0afa2544826916a92a318a430a839b048e0b0416b8e910bae527c7b9491984fe09943c0891923e616f42dd83cb07920c344a8830d1b06092434689ac92a3527c6df87ec8f030994186827f0f8a008448c8781006a35b44618dbb1d4a091c1fc8d6d2532341c01083850c0216ac6944781861a0bb47528d07007201b402987c50042230c7218249048a172c7d88dbf26e64a741e3929922f2527c20284670a2a25448168781212d25464a88eb5207240ec6eb90269d6b47945d58b769b7f0924160828311cd24661358265861a09fc7e287c500420bb413b8eb507920f2c67d8953123200d46b682471196230c0688dbf242e0994748816d0182527c1a4491984ee4a5c48c47ed8fda3e3248ccfc50f8a0c54204916b22be1454236949f12323e32465cd6d11953ade23382c0919709dc7e287c5004200d412388c301a236ec46582649d6b09fc13b830d1f8a1f140108ea500720e1403688c301a2014c6dd8eb19196099411e8a87176d3a9627183cc9b7f3f143e28021006e461415988c31b0f034490b47ed9eee3e247ce8f810fda3a7a561c8d30c551e0675b8f1121321e048474aa995862aa455f84311af92aa621684391551285e01b81b10356150a13fc27f061d23760ef82eb04ae44348f8427fa0d20084035806901e603bc0788f47004a024c0f68d8711ba0acc18682c5029a0b6404b829b04fe138ca4f8f8c84ff03c4035806901e623740c880dd07360e4c201949f1b7e4b1c1e38a1701461d947cb827f1e89285e75f8ebd142e3ad26cacd951e85285e7588a171d49361e07980ef20d201ac0348d86a0d303c412450679f1611ec7ca4d8780420c341878d871e8e51823cfc06b11ba1e843cf4f798c363de27a3c7a102160b0247ecf4711f92e8e6908ba2a0cb0a1ca1c4d8785aa042c6c381ec9b870a0c6e18e429d9b3b34201506382ea13d20dbc1df036d36264738248986730e461d8c33085a362250bc61b142d417e0c385128a1f1b24287505b9cee36342168bfc97c72fd45f182f915ad36966c284e295872b0c6d2842f1b011ece01987b2a0b3042c0124b0f917e12ca085c10b161d41563479053932a1b24393505187fe413e2118e44a09b00d40d481af0a85412e30185aa9e0b142478242f185e2302265ac6c70a692ca65948cb5022e2ea2777c7411ddd176e680863c8baf175c2ed504994b62fcc21c8bf09673313c628843914cd2c9ea468b271672109c5a550478c12114a27dc4fb08c938fe10291b29ae30a947a1416982d207f49ff4cc997e22fac2168bf2997b32f4663842d199128d66b88a350602501251ace3f185d04a60848128934f28ec4d38a348faf107c20e929703b6079c3eb5005a00a30b2822c1e9179533061ab8cc09d7340bc75c81991e25410e1419468a0834e7ca4f4ebb9d76066478f481b9036138a626cc4d186140fe1aa8d08a07b15ac2b185731359382e27190f71c162e1a815c6e3033e509a814c953024539c60188e70a04b06047855021a0424bfa811d03b204e3abc66b902a8c9f1c7c38d864f0c1140864ef8df89743100c5d0840892a715b44a94e31896a370223ac475214d2ff65708bfd05ea308a5d5c33718312cfe56d833715dd275659f8bab13aa2f0a682c3431a0924665578a9308722462549ca9323ca2ab2493c92716d52ece5d98a53085e2f0a3c5d3831c624e0c476878aa03f18242114c998062326257bc28315ed40162d98c2e9fef0a0c1968fcf8e32390a7e4c30115c13f1e54388d89f8b003c8b44fb39b820c327d8d1851b071f1401b806d11b2360c9b941b783b206da491c581124522d61da88b491e3146c47847118a3a1c4277dc72b1df5237601088dc9c5307ec7144abb89162aea51bc2ff146d)) (q (ReplayFast.packedGroup 6 0x324a752c1991da1292e2168a4a961b1a0c5864e9f84de0c3a73dcd711ec939e6133830e9cd706c40d581ec933f00344cf4099813222fa0cbc197068d39a61b5837120ad192e325929a9ba3230c1754d2b9d32038c7b24d0f931a458a1bad2ab18e10dce1b983749997343c695494b950e252a23acccb0a3233121b9c37308ea12346e8447586e611d48354cd18a2e148c6684e3b9d5a313a6a7c5191a9d2c2e3898e3a95fb43bca4f4afb95f62c2c19b8afc975731b45d58c2a88df36a4a298e6886eb47e41ba906d08de42a2734c32b065219249c34e65980a2ba46348c2b027608ba305c60b06190c9698383249cb3313c0a18c249c830f442744e3b8e321c7c5e543258452337c19281ea9c6304448984e1b80623a726b8cd711f292ec65d98a5108622ec2390c7190e3e1c845e54de7860a088a6ead1c10445374623b9060936f26dc96e4d919ed63b1c0cd8e989b0f18343474d439eca3e541578eca943b05343498e31170d17ae50e85ea99ff2f945ab833517cd144e364851299cf37546c88bf4992f339c6a149f98a522da24f2c575268615f24c1c9f917ea32ac17b8c968543260c15682a11db5260e779829f1fa10ed64c189e50769231e46386f293f327e417782fd19fd2e7e9b785ec948f2e7c21a8a46992b14948f24a23944632524cec0911339325664a8bf49a6f42c445d4c95992a0bdc65243b59306361a1cec39d1a6e395a1cec39d076a39626e4c107052d34963a692b28593123436e82c890730a1c41c4d21894a1412504ca0914ed347e615834118d932ee9c5901d0dc2405a551cd4b154610bc6b24b538e5e347c00d4b4f94e6298419b8a5e8da70c8c3694b4382960c6243ec06115b90b26164887c89df29b45308a7309de297a5a0ca6126c629b2561ca6114da39045394a47a85e50fc523427f84fe32ea371cb431dbe2d047764083810609c456188931712139c3714ac381062d3c4e4c4e91ea91f0e4e48d24876f0edc3e14a7ba8962cfc1808e3a943b43ec1bf408381060f424c7c0210e7e2b0a4b8cb8909c523fe15282af1db1175e38c85aa8107020c06085bb0b7a189c314826b0dc6138c201824900424bfc732916e810709c437184e31712224c5a78dc900ee16f42dd86290c4e0e6c30a80830812100c47f8a7b1a423bd48bc8b5281071b8c2de85bb0c52189c010809b016202fc04188bf1dea263c2be8a1d0136020c138834912e236841ff84a50bad372613886e309c62e2444985bd0b7618a43138dc90492102420188ff14f74c0453d4dc984e216f42dd86290c4e008412380bf28fa3d246e488d71cf21bdc1fd8d289b9340fc2604ce383e628e2447c20103ee28a2351c88f0d450b2687d82c896a716f401088ff19c62f2a4fec5df012e27f45e540879e9a3cd47a88f27010e3d3a5a7c4b50dc52d1e5a38b4f097e2d4a144d0c106560a2419780251b6f077c0f080588dc71b8c1ea8db707aa09c46dfc893247649ec5848c929b6f3d54a5194589b1f00844639178995f2cfc56e4be3a2de09225dec63d02452796120857c91730af498a82c285e30bc45f145e98b1217a41c046e393ca22e4138861509921b8c6e8923a8dc750a437149e5917209c42648f55077248ea47fc5bb0b7a008446b86c90a6922e62dd85bd0c4e18a4138826b0b5a09cc01083cf11723c6c449927b1b6e527c6c789e50ae60fa41f68cb908c632bc849908f11fe145c23c8ae718ca2ef46144caf9b2e32bc2178fc91891363e1fb83fd1f1a0e6c30a8e5d1f3a363c6c1c0e31d3d279613586290c4e16ec01085bd04e2224c6db8573146a16ec2de8021070e27942028d290182235c6df48b9879e0e6c30a89130dc739ac80890011ff2360c80686e307f23aa4071902b1fb91c0e2e988b88dc740348009011080a3ffc123840d1fba3ef4371870325e9360e1fe83f71d52360c7ff49e5848e2792582cbf50996134c582497184e2091c06083fb12e234247a4497180420d544b887191a52191c1954daf81b61e82690cde71c26386c6e48dae8f3f34843cf4d5f802e357a71cce6902be3b82369c5dd0da538de3a191449c67132c61249cb8b224b823e1c9cb187117f62fe87c29c633c140f64dfb8846035c8f64c3398663b7c2458ff49baf261c2be4dc1950e0ba26dfc66f28f9365e5158a71060229826c3d21d0af9360e0718cd69abf00540c780569a1b002c6fd4839950e0b9226fc83909bd33962c28589203530ce24384891dd92b664d192dc8cd300fc9f246639b4e131c6cb45558cd2155433142f185e22bb41798ad885e30bfc1784c019c722fd2067c609019d2ebe02b91ec974743bc25584ad0b524dea4dad32f249126b693d82270452052c81a49518bf6472246ec609083920de635843914e11fb69d483611a7a368a3cfcba31a1a0cf46a1427f84fe34ac1a28b9a8447088c322c357061914066008ab287131024201850113a5088e1c4822325a60c3c1c482b51c6e0c34111807504d203c46b782490c8a19b40598409271a1bbc37685df19811916204938d25fe40841f38e3f0a690e26187830d044601d407980ef26ee35bc1768645006e0acc87a8f371c1a1c7c4da93771ade00dc03a82730b8e09a407883b109ca2c2418b879f07120e823cfc07504e630ca322c30f061a088c9d2807504d203c49bb864507130e242b1922a8c8b) (ReplayFast.packedGroup 6 0xf7c2c686ed0dde4fc466043df81e24b1c079846d10fe03741b38cb91fba401c7728a450ed63aa21cfc10b0d2a0e7c29a43a58aee007c1fa435784e60d5a0f2c723021609cc4a98cfb07ea007423481e4846f174c11b41e58e46042c1398cfb1c8a15a493d91671bf21a541cf81e9060e4b1c07884ab0e261c7c1ef858d08da14d41378223074a0b0c8aa899903c90fbe4f3949e821707a407980ef0d2a4b1c07884030a0625fc1f683ef004209cc40089df0216009403585c6900303c4134922a8d2b4b1c0788408873f09bc18380f104460e7c1398e95236e183e1578a3518023d521cfc223060e03c474a82c30576163499c4307860e0e7c0f4cdfd03d2527a1cfc2730b7d07961cf8aa51eaa3d3474b8f271ea624ac0f2439f9fda3f347d48fe71fd60e7c400430784de09cc18385bf8796171a1abd3770b7e0fd2183c30706ae03c413491f304464b1ca10860e86af0d5c07980ef0f42284c1ab8021044600dc13985c712a6224c34a80691eaa061c8204357804203c401b8723258e09245d08403012e279a183d2c701e603bc0788021133e23541a98357060e2be46ef48d58f42262c46481ab08111c9681082488e4703bc139842326a63c2443f8723252e47cc07784230e3e01ac46c80f300d223541e5872504e615a46cc80250f420afca4f82f11ea921fe13782228853478c4ee42f584e62c9c26782f5085227bc43f442984e62c9c17a8cfd085233aa71dce771cc927e64fc8e3a9d77432c07349b78cae4fdc9d349a3934626da74ac533037d3a3e02780da85b70b6c11441a18e6a0682702cc2d23ca31a26b9c4e91d1d35167028d44819708140de8125024e032a61dcc3b1d2a3aea61dcef11d5e066c81b40a78e16029a5cdc61b1da52e661fe86f894171b746aa4275840a09d2213c4271ae51b4e30d8a0a894f129c5cc46478c8e1b4c39343299bf20ca210fc59b043d175ea1685d6971f254c92440cb819639aa4d3cf9b0c363e72355cc3b17360cfc5c74327934e2db20f1d18f0d55024e04981e30bba0c9a493c081297d03d64938b5e815302a407a4d859b0a43da68acd151ef93d1e1e2941e9cb34c0c72c4b838c362e0a785c59102ed3c2613985c69277158449d4ef58d8a4e5a6e3c591269d368e39084b29b27190c77a4b9ba84a2e6a3a8c58b0ea133c66788f9f0b0e3e82678c5830b023e8a214c42919e12a5e2d98dc6898735846c984c31b451b5e30b86d6952b1d2c54b48c78e96231c0fc8a94911f223c9d68ae899c707c46714eefa3e60f3a58fc8d72531231e3a58a97163d175e37985d7118d35d6301868e91d749ec4754b378b0a0dea548ca9126fa10e459b4ab5956a10bc6ba4bb98e0a3b6a54bc2011771276e54b89da9953296c5f5842f17e1253e8f2894e8113022406d4acb99522b2a75ac7191e492c0e3908eb5208927e658189f918d9061600e818504893b6e39586e49a3f347c5f849bb865222144dd4e3f861a020a527c2451e160244527412f825e4b3c7a3426184c22882712c22307a136be71282c2813302642564cd18a5636bc095447588ea334466a851d199d38a601f947c89ef0bfc27b439d873a4da26e7d295055d140625a8500849f060c1274cf3860238a206bc0d7083d33a602a8eda940b0d4c77740b7816e38fa226c21914090dc61b8844c84671c1411942a789160a9a025c03300952abe0058f0893d716344f54aa783e647da47bc71f19e5159e2b388f6954b33a46e7447588ea331a4d3cc650a3631aa48bcaa7134e2abc48b8aa48c2318447494f7390ee155275cc2af232e42c25d9c0c127c52ec644791888133077c0f3809894972ecc5d884391766292c5d849178872245a1b4c3691d713d1e08184b29e8b42d47fa4f37a1ee138a020c0bf00813c166358c0505f22ba20b1c16102c6394277ac2950526043c8aa4a078ada1a34a0142af855e0aac5038ec685570aac1548ed4855f3d247ae82af1d891c8638987209de73d447ca82ab1ec92d1656a8bdf06022f4a546c23921ad0a861508b448d4342c444284010d422fd2522d0131fba0abc772481b9036108a447d3ad111d22b64568a45151a0cd452b4d57936e0b02306c60d0839291e11183d280e3014c038427f948e09fa58dc42516350da66ab83689dbf29b4535911514bd11fe78f90ab08fe429276dc261044d2afe29188269237246c55f4ed98212279a75ed093213211dc8474eb58c9212aa749c8fb08452a5e1aa829087d7009447d83ea95232a4454b419f9eca067c74e453791f614dc20f4e4fa01638ea6d3c2831f9e0caa13dca5d14be09ec5394105820a06fa6acc3231b91269e26584d3134d1f5e97f87d695232a4454a4d57833a067c7494b118e0e3562581cd571c752afe5568abf0a3a2ada48ecb11160614942948da6834307f40d04549923a1522353c7350d4d35a615989de820b04bc08281bc9a9f00b40198e4e9a97353c6aa4d0598da30c4639890115dd332e2338d0f0581327e7358d0c817b02b405e80249877327c652833516f50cce1998b5a9637107c20e80d728e5228e4518ccb1a0a0c4419e88a2962f2c5c199834116352a462168439152130e66b48d65085a352a531ca63187610e461c4d2d886a10cc5374b37886234b24d3c9a7166e10c45a54eb18bf6218247dc0d311f52e3e1998b8e9d5b461c1e84c93a8b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46008827301ba000c03c808100fa01ec03f8e131f763f047d28e111e723edc7e185850b360dfc68b861b074a1fc41f28dff0b96173c2e680210e9a07dc2058095004a16d40f692810e6a04d445f8cf922e10e366729264843341a4064806900d60e6c0858f591ea203bc079821901e2037418d421984324c0404b905882fb41a4079826923e24b0496180ef00d201ac88681ed05be0e3415d817d1ce50e3607980f104d24b0410a806b01de4b0c03491f1221a07b44618097080603cc13492c1042a01ac07792c300d247c488681ed11860b7c137810b078e0e34338885f0d410e3646a80f304d24b0410a806b01de4b0c03491f1221a07b44618097047e05342b0826f0192042c13986bd293e3f74800900f170640420bcc1791dc10c6e7ad8e971e9a3d3c143c61b19ad06260c493c916ad062608b940a819309bc064417d84ae23548f88e1905790326035806901de03cc0c48021146a09cca48889325ee0bb40648add050e2b9434990f7029a233413c81ed113e05bc0be8ae7158e1afc19a8ba50fa60c6a143c26901922bb4340853d04e652443998add00d601a407780f3071a062410d8021146a224c1768287168a47c42b085a9203e23345708839236a1d2c8998ac70fc22e92064c06b00d203bc079838d03120d3410d8021146a09cca48889325ee0bb41c98c2f0e6609a41438b4523e215842d4901f119a308c06491b50f6a20c42148c27098e1a0409e92ad0f76110c35a86bf186230a43a58187025a2d7478d851526c110a69e18d84872701ac03480ef01e60e340c4834d004209cca48889305da0c0439d839302de077c0c3817d18ca2db429d86bf066a2e943f087d1063609e4173867b0d22216c8f885f9252e31221c9c1fb060203bc07992f703da04d413994910e7601ac03480ef01e60e340c4821b004228d444982ed04d20a1c5a291f10ac2407c62491b50f7244cc95187e102e60d7c5b6833711aa31ca0c4c189183a30341808ada8313008451a889325ee06240f6942311850e364498a3500d60bb438e806900420094a1185ab071a31cc60e8269185e09cca48872d15da07ec19b835f0fc21f4417688931712317429e8b450bf64af433d82e504f210a48878b6d072631921c6c06b05da224c51a871d00d2008401285ab171209cca4880f101e603bc3998a1315ba309c618853d0d0209a4a118b45181a0d442fd86b5257a218443c889d10664ab4251838d0dce1874684869d1dce145476d438d8bf60d4429e870f0f6e25344a48893058a17942f1935318461eec6fa838d280e08c43d189c10abe112c61446e78d6a1ccc95e8879113a187434e86e6942709cca48873300d60bb44498a350e3a01a401080250b562e241808ae50a7a1a0441ccaef146a09cca48889304d2508c5a28caf15b617ec95e87e123ae3c6a2d5c021146a224c17685ab0ae6159441c45ab8b5641a231cc34d0c7116ae03582ed112628d438e8069004a02cc085874b0486284c2d5857d0cda51f2509cb91150d0a1e1438a0685b71c6438981eb05b5276e38982d713b527be319930491bf07640f388de8c731afc29d863893432c2c25549998b224be24c5cf730fe90ab624989a082430ab4090497f8c4e3a4a158d137000a0ac2099c10b02651b4e07186d2814b01fc866876910de326c052833d032524ae495834506862f9a495cb5706822d7247fc057296523d63ec834691ab03043608e14919f23fc76e8eec90bf267c8bd482f8e9649d451a4805a3a645223a5c5330e95200601088f5036d11f67628f4b08fa3d4a3a5d16d018214cc37c82b704924a3c336866b0d821d2c134876ba5fe101a3a5c249289e48c493a84a700421d2c13b8257047a2eda3a5d44f094e1e7239bc8fb083d1b0606086c11d291c8e6d184e28d8353042c884a7007e03042998a89246242ec488928f080a092497f8257039f108c2d58df9039e45ba2dfc74b06c1150638993ec894f0304253858d298113769928a16894f129c74a84dd264a150436085bf142e1be2360c4a70b8e15041e58e95006e137412485c10b46461c67d802124ea09dc11d88d913621a564498571a93e3d522a0c4a709ba4c941248e950a8249d413b8259047653049f885c119f600845c786f1024e049485e85708a83129c992869489bb129c2e085a30b8e254c74a8541049e042c8a683cf0216137427146a58dde1bb44c385c08a83163c060854102ee3a522a0c0c10d4a49d425383c504921b0413b823d04764a5c2a08e948de31bbc376863d1bad15062c780c1004200fc29994c1080a26c46fc92390a811b0629988ce8d4b030412484a7258e091c98f8695a98216fe5c782b9037e1bbc3768d268aef1cdc35244a7818214cc54490bb24622614124826b25fe108437c9231289e26148b680c11c120924810840488db09c4187446b80ea020a222c4a703d90f7e962914d0d821bc20d3d22f100903860e580e1034d0ece8af8372874b186c1d985ea873f05d48e2435784e601d2183c1f900c2136c39b8301250a47620e6c6810d661114956882f106220f442f81cd236107a60f48739275507a6634873318d5079626c81fd237a059a0a7c389080644a4393410b84e616fc96380f108061c8c0858df906ae0794139895300d60e940348cfb07ea007423581e901e603bc72281ed029e1a54183839f293e) (ReplayFast.packedGroup 6 0xd4c4c8429786a60a5a4c3c353131918f61a9863c92bf0d4c4c4495b86a6261a42ec35310b904361a9810c91330d4c44c47a186a61e82393c3530e4d07b61a981ec84bf097ca5649378872512a3e1c3a7155511161a98444836724dc0d987c2926f1f0c21a8e80901b0adc406492b8a6a0fec82f48c7891e231a494c3531a022632491c353133a091235fc1f924191166531845914da10dc6344545806e20320b1c1631d0d106e7e38892864303cc5fb40db86a64c2c06d899285ab401461041f183e24e4a12dc3530566041c35f85530a8a0b54123892304b624a44a98cfb21ae0c8c190872703da4fc4a58858f0836100a494c3530c4e356442e492385663a7c314836512a62a3413b4545856615141b283088aa70d8c187425b86a608e412d8dc88a8b15142a9862712a5029e59885b30866029a466c66b0cda15f2464c48709123b521dac6290c4e00844bf91dd084600d40f08249076a239a365c605252e37ea0c2c0210afa09143658184918f123476a48b784be47b214ec29d05523b0a456c03f0076102241cc3511d6103be2cd80ee9057008412380bf13751e563ca882a8c8b2b8c563811d15ad0d4e1a98645107107ce0f98f211595069e2c481a72201227e2c2925c90734bdc6ef482fa5da2eba411c6ed0dde07aa10ac2150c02181c5038efc903b05e41d847ed80a643d400191828fa709cc575415b82b605448b847cb897e4622031c0330926018a3ded42d0f39002604e805d00110dd61ba8c3e88f311e475747bb9b5a2b223c2c1f903fa29422a4c4390e7215223b1ca8b1a22344c6d68c8288f33b0436f8ebe885309c467d431d88520c742488479214d1d460fa87be8a432acc55d8501091e42aa0eec6df0b0e24a20ddc4c7126d01b6001806c80c71d440dd400581c600a43b1876f00c6001488441938dbe161c2e9819310d61eac3de81dc86270c4c29041dd8c6a077216cc2d919bd1d2e8f683d08e2f3b2c0158e5a8e1f08c46d447018bf6095237fc021163e45e237dc599075616e2373c6df0aa9167600a859c8aa71c04516451f8b12440a1cfc51f073d006600c8552838b000c0e2401b8a46006a35fc71f13b51af602a8dca8d730bb441746a18b7635d234aca95118d19c60fb8ce284c3015413040b9800602e2333c10b00e90e3e53d814286e30e3c1b8428980420a2230ec1e120a117aea4f8b76854f162c153404b8926012a10bc21713f9173688d87ec8b9712d48204537806a14da2dacd21167916ae2c485ea876b00841da459d80322aba2a9c00b1d2514f629787ca8a77212c899885706a21e6412a8135246d13761f489f4898b32dc65989bd085e256a00dc1fd099a006a0f9c1f103e607d451843af916e0ebc7008e06875f0ebc7bf43a7874e3ff41d48e6c874f0e9c1e08e66894724ac6188bf7067e2dba213d40d15ad0e2e2518c3885eb000c6ea826f04e60e2ca49842705ea000c6b79377021609cc06e89b31ab61c7c01c84e91b31109e0018dd507162e24001827301ba09a4a5689b287170e2c001826f04e62c9c267830115810e2e0018273084e2c9c02d826f099e07ec26e84c523d61e243f2911b00b609cc0018b27084e09bc26784dd03f613148f587890fca154c02d827300062c9c213826f099e13740fd84c523d61e243f28785105a04f46bc86ff07151376001827304de133c02d8b2703f6109c26e91eb0f121f942a9911b1ac1109e2138d4489bb2c9c59584c5084f257c21984268947275c6c084331af901be01c83c700dd0efe5968a3308722cba1dec3bf077a39b223ecf910b0a3dd223dc8ad172610d44514473886a4abc9dc44599a5a298a215c3e7104510a618e847e85630eec2c282b0872709c4111438d80924bc496a4359962e2bea1aac0e326fd0c6e4f1842b086a32fa17bc8bf1b4509f613e8f45203109f613e900908f63fba13ed0b508ee3faa10ccf2316d9073e5778c0b05f231ca0bed16b02f30cc4123817d02f210220bec179004206ac0d8817d09ba000c140937711920924980938c82fb09cc3e28a1706b20d5446a824919ba09120bcc037258e3c2c001806d00a2013c0bc8e6b0e2e4c920bcc0371e16000c0368051230a244417187c5259a4b1c0bc94bd0042341c6cc869482f300dc785800300da013c0288fc5230a16449639325080a05e413b88d50492096c0e78713098105e6010933724ea081c2ce87150cde07b474985731c8903ce65d8fe51fbe1b747f140ef8df63202064c6b904fa499a04acbf5193a0bdc658407b8062488a035c4eb28a501a62c58666800721fc0648f5b00060f1c10c817d019203c407980ef00d201ac085839b1e7e3d4406e8f4d012a3c9c7ac861b0b02248c03d8f54812b3c9c06e8f591bbe3d5479a831b042e025c01287a1021a3b142398f5280f7166c435887310da1d2440e874d218643e42204003819203c40018e96802346ec7ac4003819208640be80f301de01a4035810b01ba0e6c008821700f6000c03c8081004a0254672837f0ff21dbc051838d0f420e4c69a819902f10e4e07980ef0216004410b807b00f20094040838d021a1e84001800719ca0dfc3f9886f0fde208406e8f4f1eb23d447ad847d1ea64ba46ff840b08b10e369808e16812b03247a5407b81ba0e347a5401181ba00441c68fe91fe63f347db8ff1124621ac3d592d71fa9)) (q (ReplayFast.packedGroup 6 0x90460e40e18e7e31ac1398a7123a2475c8bb842f0fd231248a280e102ab129c5b640e18f2609cc5388c6b069608040ba925901c207540aa8aec8e6305d439e827314e208041a1873122ee3ebc2458c5288c331ac1398a71176e31cc1a191d1085e31243028460976f14b43628efe8f2b1e5424b4baf84e230ba513cc6f18e630bc5b6834318d624748ff8a7122ee474425a84c9293e10b40e28c4893bb289c5f4444b93ba0d0c920853086e3112c1b848a183020a0c4504a31807e28c2244cf5509123b125d0cdd908052e6e09f91429707487c12443778ba20dda5bdc38507992de62dd8ef696ef30cc7aa4b3d84820caa59dc62715292cc670d8f7493ef4d2468689f69417120c505473780421cda272c4e51cae00a474d4b2f8b22190c300402f9d3600bc7644b2d8b32227a595d1ed28e618aa594cb0909ce3d52494c92908d1211e9db810c8ca7194c42c47318e62211c8f34b278ada15941158af2918f470c211424d849a0752327c87f1be1109e20e8737020e193a1d8cdaf0ce50c2601c806c85eb014c036428184e20c22011c023078e244c7b4407387d22372011c0231d8e4b4c0398dd5055e0b0c213407380ea00e4011828101e200840df83f70e6e0bd47b240238762030401c8073002a014402789db00ea4ae40118183118e1f5c1244a07940e01b214fcec71e920a7c7a04b17878a13a2585c8231c311e6e3cd87b704a501b6036807282c73a1c0b18e3895f7099c9154af9941e3d92260c4c1165129f627484c91ea927ce03b8b791d891ffe33993c71da90a5e38987190e3e4a6c14b43dd87ba1ffa369c0290b020f0436946538cfa1ac4329872b10b64cca48ac03326c9192e08382b32525142e0788914852b0fe428542918522192c14a48659cf64bf4779457586ca1d12057c9f30b1e0fe4010941f078a00f493d80af0aea023447b84ab0a56355a2bac021007a163c1238864815f02bc4d889e70ae615d4a29914d058127ce060858f07fa0fe4010941f079200f456689f314f92b369f08eb694fb2e641fe941f078a29d6727949f1f3127ce4f9850d1d6616946db49f394fa27cc6868eb690cb23dc6cc47d7a52e1f5a40cd031102b1b7481746f586861bd22f3c86519b10f762e88819101621bc21d83dd0a32179a206cca3081a20543ff4a138cbe3b524dbc4cb136d1396018802d1c99130657c8afb159911ae2178bfc876b426c36f909c82930bb43149337112605245c483b50266020c1e284e4876b18a41768b0b266e052423588930e3a2e2413984c10cce16ec1da949f1f1a3c6c53a8d9689830bb43149337112605245c4949f05da18a499b82731b2e030472e8d831f1911ae13985bd0b1e11aa0a4c62905da4cdc2d2826b23e62c5c0a4923b0b8a163c1dc41498c520bb45859337162e3c6c135889324f6169411581490d961af41398d970c4e1ae42de8b2713b6284c2608cb9293e29d475e4b2785da2c9c1614a75885e29d2593c6b909812c5e31482ed16164cdc44985a504d608ac0a480170d7a189c35c8b170b7a2c9c26082ed05852c9e01089db0a12527258bc5a50456005450091cd240a09141984b0b84e228d2581c13d27452bfe37686ef0e4d2bf65f391e517e11f1e10087c695f7046408e8afe95f3046408d8b7a94eb31046118c4915c233cc6214a23807e190c40682b70a6637a2503c04f00a2281a4e1cebb1c1d19165f48c3f068230820c4c1890c8911ce39a847287d700841f545b58ae62c0a284c5b5137a26344e184a50a11260e5118a75086a260a262c03b0182513218dc31b098923cea2988f295cf099c5e6433399fe0ccc5ae833918190cce19f833295cb09bc15a830e95970fc420241eb83d608aa564c4b515f920e686585508c03008430042cb859620e229dc2cb0a75056e165815a839b0b2c0e646d785961b5a560c2cb22e12aee165927295670b2c6e247cd85961f32374c2cb0dd12abe16592bc8f370b2c3cd41d5859607523abc2cb0ead1e66165879891530b2c45448618596218242dc2cb10b51826335866d0c112aae2268f24918f43649f484048a43400c80b861b202914062808ab30a42231c78f4a958b1a18f42be4a8d99ba26824ffc9bb22d513fe27f84448edb261c509914d094a13f4393412394024cbc01081230b1a49244ff86f08a7317ec06285e30bca14e497988ef228600a442591330fa24524380876d25b2011c95e8765010a08ca545c2410491100645c8400951328146c24a7b878a1b2c1e5808282cb2cec0b28bb4804b009422e89f680b3088402c4a6386722f1a23fc0210c4e28042e286f1080a168c4c28d88863b11fc18e94891da911fe18e847f1daa11dc78c4a4f822e3b1a522cc2f028631aa2a1c1df0a8528ce5cd8ed086a73a847528f6c85b30d4c16c4a3186a639ca378c3530de1053e1a9814e8d4b0d4c35249a186a6268247fc35311fd032e1a980ca8c8f0d4c3234a2d86a63be250ec35319a1285e1a98a4e94270d4c6874a0786a6327a4fec3531439278e1a98cca93b70d4c73545b586a616d24ebc3531a4d27061a98bbc835b0d4c0d6421786a6085a4dec353167926ee1a98a16933b0d4c6af499786a62f2a260c353098126561a98d4893270d4c66f405786a6015a2a1c3530a8524561a98914920f0d4c483499186a6265a282c3530a0926361a989949313) (ReplayFast.packedGroup 6 0x1dc5758c5116d6046405b8b2502ce3b123e9cc710e82449c05b816785da31c42bc8b6b18a231a42928d3915d604641278a6f03f225cc4b787350eee07949198167027604dc02f80e3180e0024182887500ee17b478a457984c634e463486b918a2093c6168e050286145c3c5920b18c5093e127826f1859093e6288c69049e0d6ca48424f8af2148c2928517049d15e62bc87d291df05cc22547b1818a2f72127cc7116d6093c63141f583ea146c3d842218016005411088d8882f17e439c841687430e6c27483a091bf16343529028851b15cc146824491b7236c21a84371695236e51d843314710a4e45c829291a70a846004635955a4c3452642a5820e4a4a034c635054a1b7c034454d83fa15348978a6283e30be40f845e98ba617a2294cbbf17e90aae292852919a90a8615582a0908f211c49448cb85fe02da183c30715d121a61b282228e1309cc13787090a2a34e4a488e048e1309bc28a8739086610b4434852d0e12232c610945924764792465c0bb04de000c64888cb096a071462088cf899a2b82465cd1b04e6153442b87eb119e232c5b048cf88a602cc74f8a3506c227ca465cc4118462b848d289af23ca30445f5939b20b51c2639c826f1a36527c2a6884f1096215c418883b0fd609bc38488cb1033309456e8c291032309a465d1e5174a055460b8c151826206456d470996ba2d9c5638b6316ca1c248f2815516b521a6137853510d2312c5b08c4118462b841a18d7e90d30f9c68548378c6e497c129454b8872152c0e888ee90330e7c38284ba8f2b0e14825857c89431e540d141c390661de425081d1038603a23e5c7b728ea45223bdc893061a3d52398cfc711be370237bc00307a51bc667d894a8daf206481946d3803a3b621f6c0210b761b245bc85c907da271225fc4bf254a463c3e542ef86da160c9544095812a325c17782fd1a05064e15281928d7f3e9c7f08e631fc61b4c7ed440d9fb6398c7ec8fb51fc210347eb43c380c21afc3bd83c28653391419446cf8d3a3e52356c6cf13e912ee25d8b0287d718141f5454383b2150a348c43927750b660ef82d885570aac46744618ac21182017ce71005d1a363678b3c8c3316443564019802e0062308c2b900ee19cc271830f06161d0489192c5170d175e2a0942d0df21db4a3745cd979229545e29143109620ec5cb91f51781172601088ca8acf00842eb45399a1a287226ec0a11b4d13460508ff6854f00cc153438d86da0e320e6c51d03990e962c283a48987186436b44bd8b1a1bc2065c0cb26ad11ae25e84c288c315b480f438f85363ae219fc5c90c210c9e541846b1ced0b3651a889305060b8a126c3e7163505fe7af88691ed903be0088f5a816f31ac05b80e1123a31cc5b680ef183a09341668c6f02fe09bc538417f82e60cf48ea8439013651d40bf42cd84e2093607080b7185e289c05b80e1123a31cc1268b6c81df02dc070891d18e62db40778c2f144e0936398846118c903be0778bdf016e038448e897912ea09bc5388b9b04e231ba077c0e1016e099c1358a2681c302dc5b680e118de03bc1268837059a30bc1c7934d04720c9c45591d1067e2fd4a508892871f0b34070824d04ed0b361268a7101de1b1c0708c6f12f225d41338bdf027e450c28a8686849b09bc6178aed016e2db41268bf5135e314a126c26f185e038405b8b6d03ee03bc0aa85cd0fc244cc1348bdf071e09a45ef87e50f921fa40aa826f185e0d2c576823122aa45cca50816f04f23024166813b04990e3e0598df508a631220aac26f05da28d444980ffa8365284348868d0acd03be05b8b6d18a6149460e80e118de03fc538914310ae1fac0778c2f066a475a077c0b716da07dc6298525183a038463780ff14e2450c428887b2192212c8998857106e05cc0f48aed1226099c5ef80c51b5a1c0495f88ef0d7e2acc2c080ee81ff314c60e80b716da09bc57691a9185d0386139873f016e2db44bb8aed04e230bc6298913235226bc60e8bf511a21b1c469866d0172224ca508241198102e639e918d10ae1fac2df4059829a016205bc19112f225d446a8c730e5e05540708c6f016e09bc1338a7117be08041a880c50bf614f4632851925624bcc4778deb271e212c09f80290b0214e4899883b183a4524380817b27aa01fc05280470eae03fc3a740b782aa23546398c2f016e2fd41a091d10a46314a05bc0e1016e09dc5388c2f18de055446a8c7318a6148c8fe88ab1c7a228444940b7985e055446a8977040a2bb437b82ed146a224c46d80b909a20e3c05b81812842508c02b8ee882ab23546398a45106e31bc1388c2f18a6148c0aa84dc948b09cc6378433085a30f4624800322751bde4898a4481c309c461780c118a6038428a852308121b0463940e181c2055426e8c7281c303845d74167909e21343c4912d02ce07240d144dd98a631ac6bf8aec82ab0384639835b18d60d041a18e3d17ea2db40aa81271226479417688930506508c75a93fc82ab0d6c48991e505da531444940e198d61cf41a5827314e208045db8c6501c21bdc2a788ab10a2215c86481551892031c89c86b916da05d43cc815715d9055639f914502aa1cfc8a2860512ee0cd460e86c711a2256c26e8a948def1cfc1398a7112ee10d42178c3d18922c7c30291450dee45e44ad8533152a2db41f483350bc2))) (q (q (ReplayFast.packedGroup 6 0x19ec28a83c9015619442d680e111261dec7298b1d024631ac62988ab0e7a13345698b19147a038c99a40e18cf614543288693293e03847aa42e185ca09ac01086290c4e18f45bc858d07de456417088990cdd0fbe2c682e50152008431486270c7a2de4055847f0a2a0ff499c82491516090c56c85011eaa0e1c1f7450185ca09c413984a703e6008431486270c7a2de444c867b0ca216b4070ccb91e364444070447f8b1a0b9431486270c7a0084214c12d0cdd0b9605480ab0b1a199c2e291950b4609c42148b8905ca209c59482832476052423f8d091bed10a6264877a84db2b546d68a2a828b28a43dd8ad08263507408c811b170104b646b8efe824715dc09887be815300842c6812304e6042c572918704de0c343788fcb03b2079c0a280a8824716b42c680ab05da1404091826d0a920ad409685bb004214ec2b482710d1a0c3493d8f691a36145432884290a5a2062214c79f08522e4a2b4c57311de19ba214c6a9231e2ec2096c549056a09b4010850105da163432885ad230e254c2148d1b061a383437881df028a12848af86a5025a2062214c58d0b8238641b289d70a920c142c685c10b4633ec9f889530a02133c05586a5140a1b1c9cf8267142e0924214850b258e1872214c58d01564fc41368123079e054c3c58f8c86fb4b84546426d86fa15a42c691870af60c14136915886fb15a415a842906fa527a214c4290b9917862b980728b9b15ec2b485cb80421634250949f119a19ac39085a1140a172a2bdc0ab1f6515a6924864115920c2a091c5c7127e15a44da82b50b1a465401089eb04d615ec1249021024610122bdc0bf0162389a2b4c5c70b1a17142b69195004209c480f81e713d515262c68b8f127619d4925857b0a75140601084a70943163470c8cdd0a761702222c5f90a01107648a8ec881572c5c055844511be1072222c4e90b76008422285730a7511162748b17015600845bc8247207910761238408815702ac01084b50b1a19442d6856911be44949f88953230e33ec8148b8f0b460ffc20483d7011e129c05f84a1088a0bb49a780b922e637442a48687140a099c57184e30d5e0fd43b18b6305ee407c0b98443018602dc5ea85fb083a178439986e90c6a519467a44458ad2237c0559029081216341ff91250b46023c05f84a727e22e3c67d9187096a19442d6844509424d3c8b98549140a02dc05c85cd0a4a519449045cda94a2da22a4c2ed015612d432885ad04ee4a5c05b86a9112a225c42987eb0a9202e47b2945f1a9a4e522a4ca4b0ea22a42250c02109c60bdc9f084a0888b15a446f80ab004240a4204858d07fe44942d1808f017e129c04d83d7171e4fc467d918712a616b427182f727c211bc718844505da12864d182ba888b110c25a86511eae4d3c267860b088a1a1c50280c30d5e17842e68ca10ce2128408c8b51169a152451e45e18d52225442987df176213cc630456989d2189c31489c1004216ec29d88990d86178491880b587f60922055c27302161634971856911be44944a9918719f620cc82383ff016a02ac1fa8e19123a1b1427180cd0049247627188bf804222fa419c27325c6237c2044819816e1aa4697889516ba20cc3ef881891df48c444c45018e66188a1d9c10917650dce1d983730212140245dc8bb1ea923261cd84e908ff231c23f839b283e0ee2463c39b06ad209e51a8b2888ff0e6c413858d08fd209e39f839b0de623444138d890805209e9f2800d04d62e0a3ffc077160e3b1226bc1fd09ae17623e9c6fd0e0e188a3d8c1191d8d1e161098f428eef2324724467999ce062476a465f9dc60c32323ca870c8e2bca2feca4114da149c53945b38b6602da267c36304150e2e26789d506860e2a2bcc6d50ffd14ee3148b3a89e30d14527441d8ce21e1219bc07714063b12087c1e103ae1e8408782c0863f10c489c42e7986a299c0308ae284f3089c02a88c6849f00845bc41a7877221520b3c4fd10b9054e1fc841c81cb04ec55d40b9817231440728bf30cbe2bac08d824f14de07e46348d3900361cbc4278abf0f12224405b8b2526f228dc35492350cfe017c50640e581722bac62880e5180e02dc45e8c6881cb054c05c8c5118d234e429180e5185a524433c40e58142039460d415382ce2dac05c824f02a630b419b8c1b034e228413b41a782a602dc6c68c070172093c5378aeb03f215e462841538172093c5378aeb03f2314405b84d30bfa306c1a6877701ca301c09d82f90d064fac44a82670f620752072c77701721ad41a68aeb18a2059c5b580b709a6195c395824f14de07e427883050e26099c6348bdd0036148c5a980c5109e212c428853b11221f443ab90c90e1604d49f582e702a6055c13c882701ca069c18f477782ce2dac0bd853d18c517f65758c51016e02e41278a6f03f2028460382f90af342cc634416781723144575829b12e625bc0b38c691a7217f460d80a1180e112ea0780b682cf2bac62880b9049e30b40b38c1b089605d4631934d04ed059e05c8aeb18a223bc61640b982ce30b45758c5118e215e45b5824f016e524426980b918d1059e5758c5118e215e45b58119049e29bc0fc8c691a7214943e981d7123a02dc0f4877702ce213c3c481f1180e4e6c60d834d02e6099c5ee80c521da04f462d869324f643dc29d85f3140a369248ecc710af2) (ReplayFast.packedGroup 6 0x9bc0858adf02ba525a085c0f100b60eba07ac3791f2203c402d80bb00ca064c0dc827306d203d2078ce5b01e23dd40328193007209bc6ea8f51146a483c16140f19cb6042c1bc806501e237540fa8b3107670de41d08f951f223d447bf869d165907d672d80651baa207407883791662042c23e80dd1eca3a74765819901461dbc3fc83a106fd019605d83b3000607d438b80dd1d3a3b2c032875f0ed2336c4578f8707ee3e3a032c0031cb60e6c06e806500923dfa1d9c00303ea1c5c1cd80dd1eea0ecc1bf87f90ede3a74765841b014507d6251829b0942000c0fa83b316623dd41348c91073603741bf8f930ff21fd43f98e9d1f2a1dbc43b886f1932336c0518f3b1f0e4bfc7b2819f1b6a07747c787db20cd128e00181f507663dd413494471922128c3a580030736037472d937f1e59128e4af91208943000c0fa801f07a107d60018269288e32441248f6503ea1644441849f01960ae4686852b094236d44b244a1800609a41379447048a15ac11580b71ea20b8c8c5449f8b2201dc925899f0aba09120fac3790042000401f826f05de07d45fb84a31ae2081408389b883eb0de41778001007e09bca238c9101963424a2694471922032c5b78273017209bc618873b15de07ec15e89df05da319c1b087e910a607d4636449d86f241742c48585003e427a23bc657253d113e5888f00889313047634429946a22ea0b2cb2909ce324c498413180ee3b140988164882b2d1c6cd8662882713fc23443b39a2a007c71643759de62fda177c2ef1ee90db6a3e807685df0bbc3608541007e0d1e09593e1020651ba177c9131f1907e625a83d2800300044e6408b876a205481940019f263dd40c981f9011616b4000805b07a500060008429000627fa000c08b0b5a0e6c1fe8a2307ee3dfc1e9802300060bbc1a38f870f0a00047a14347807e04243208e8527c10bbe14d921280033a742e8859906da16047c68f8b093a18ec93e88590abe0cf43b287fd00024b92045cf9305de022c2148023258e1b7c850408b8daa022c7c842ef80b60f4c36a808b05dd082636f8f6483f33dd40c983c51f223dfc7ba8193078e396c7ba83f71f0e3dd41fe8e9d1eea3e4c2e8834707ee1b5404085e71be607e410482b90ce507e61a38f751446064c7c985810ba20dd47b284b50a2a0e6c08a81f886eb16641b6869918f6243c431849b093e1a1491c8fd3042621621a3cf9305df0bbc7b241f98ba202042f38415082600a436d86d90dbe216c4548825107a12640fc89570ba216641b68581068e21620fcc02900921d6c3b2931100ca4b940fc8157032a2b021a3c04906da1fec3a3844f295e52fa0c9cf751e163d940c98f9305df1b7c7ca41939eea3d9423f8f0b007e21940bb85650afe42fc1a383fd07ee3e547c98e9d1f223e1c1b785d1010244f443588710ff621dc1f184eb229a3e2c319945528d61a742248f510c96193c3c28e5b05de00a493881931e550d1e7c9847f007e0ecc7858f6510ca05dc2b2857f217e3e547c78f91033e0dd418883470fb21f74438888b0bde07742ad84770cc23e2c34e80ed229a35a47a8437588fe3c2c37c83b3217e3e44202824911ce0dd21d9cf93007e3c2c43281770afe3e541fc8f871f1e4374438887707663e2c23b946a876b27b41da447f89923e32230c58f0b890e562c08f92832f192442e41939f261b7c7a1878503263cec12b83af1efe01242cc82ef0ba2091c7c392ff07ee40841888f8f0816067c0cb839481c3038407644299d163a3473a441b83323d921f7c2d706190f2600693e486fb163c8ca432585a60d8c1b2832485eb00e417a406d806e01b2172ca6110fa3082170c7c11022450a0f9d49103173c6c219923a8237046c5094145806e343403640e1a472119c15e409993120c72047c26706c62642046c0770cf1007e05580a9011e007c7aa808b01c216341b385c103b240d4a4f401f811a0e6c045808f0e8202ac00f858d01c2461c054802104ce0d9c9f885c119f607640ed84bd0b46256c6e084611b66281490f82f113a6172c6f6408f8042051400f808f0b1a038467d85c7015202ac1c389b1013215c20a2c08b01c2163496393f119f612f4204824701c216349f8808f02163f1448c827681330384054858d19f6461c20d408f81c202ac4a3408b8042128200fc01f0942026404580b11596023a04cc0e10dda1bbc4eb408b81c202643a0808b0dda275a045c09901161b0c343408b803a06b40558099031638bc04586b90a5602a41379353003e03842c685ad1342527c05882671876292c0b18145159d026600f84a0811f022c0d6801f003a003407080a90b1a4fc48c388930e6209dc11d89aa811b03842e3408b815202ac7aa8099293e023c045808d003e0074055858d06fa23dc3ae8e2f0955026605580a91eaa007c00e800d0b1a527c1be818b1c5e26841f882430131062e362818a835b0054006806c81c318a431380210c7a0b945bc80e10b1a02ac2dd83cf024606b42ef8248835b02ac31486270c7a0b94070802116f216342dd83cf02460fec214412384e63f143e280210c4e0ffc201896700a2013c0d6824704e21ab4694820b0d92063c28540e18c52189c31e858d0cde18a407082e50042189c31e88ef16f1038617082e5015209cc01086290c4e18f45bc84a10d1a09c425381f31132)) (q (ReplayFast.packedGroup 6 0x69a109cf6101023db40c58f6b00fa3da40118e55075a05fc7858f710df2282a0cdce991ec202047b6818b1ed601f47b480231caa0eb40bf8115090a066c0df8ba8834f1b74599418b80fa3da40118e55075a0fdc7b183fd1d323d94695828682ff01f4011808107a505e632886dd0df22eea040c0811ed60ff47b280231caa3a6469583f700523d8c50790ea81033d9403e8f690a8e020428a865109061b7437c8d8a8103007c7b8407d8046395403e8e991eca0ff41fc8f6f1ed605e41e2808082f301f474c81791e8e3db20bcc07d1d320ff47b581791d8e26647b884911ede1b745cc8f65004639541e08d5482f301f474c83fd1ed63dbc1fc8f650046395485f80819eda186c2c083c11ec63d8450783dd194501f67b780811eda026c011807d1ca902060558f71217e0f1404d80231caa3dbc04083f71a563dac0df8d910df21b747848a56810302ac7b88f6f0b0e42fc763858f078a008c72a802901363d8c0bc836f010217447b385c506fa1654794947f041e378a0bccf6f1ec6174474c8179142a3d920bcc17f1d323d8c04080291012202c3fe817901f63d04233849b1ec24b547b683c527ca002c4d48f2921860ea47b2417f80923d820bccf6306de1d3c10985591e82119c7b0849b15f20e6203ece991eca34ac7b0861b0b0200a450c40318a2a00c41bc8f6d26321fe41dd8f610b3205fc3f7874919b24b54340849b009237843b7858101363d941e88d2b074a442445a840f08223384532846b07ca173c03e815b27e9058e299916c81e7058c079827304e2235490986730c1d058e1ab80f304e6008425a83cb1a0e09c446a8fc50f8a058c302929d0846477429b8e93146a07840ed8037120e145433981c71c16444c1508afc82c709cc1ab87c5078e03040fa8248829334cc54d842f1a8104b66728e2281e703cc13987ed04d635b43e282bb23e24b04124856b05060912079d4bd04e600841ab80f31f8a1f14096803702f23ba415e80510292008493d90352652279c14c846f04823cf45bc8b7a829309cc3e2949f1eaa1dec0a48d0711b104b646a82c3025a16441d8412d858603cc00f83cd06ad03ce1ab84e3171209cc01083c707961a8494c8d070f8a03cc28a8163025a00dc0bc8b0f25ba0af20b1c02105164a6c0c0824704820cb40df857d0f52164a079cb89093652f4139835707360f2c94c8d0711263f140798801025a12cc145929b048e3a140df40f384e618544dd81791f56405c7fd80f30bda27a4861412d900212cc96e82ba812b128c05c807504de01c627484c903163d52016c0950756008409682c900e209ac13886270c5200b405782c1132a09241f7885d0646177490f8b79079100b6138807105da0b2404a8d43005a2f9c4558bf080e304b41d58163078a12d41648379012a01c4139826b1a860b0c52d8be9179a03141e18ad682c70b241d592c7012a058c6a182c315ad04b67c983ab003e3dd404a8615025a3e547b286df29522e7a096cf75012a1e047654095805a0eac30a80951d3a14ec00f819f0c4e18a40968f751f1e3e4c7b28f950dbe2e7c83384870eda3e32096c0951d3a14ec0cf83ab003e18541bc90bf03260004177839b016e31547c98f8d1cb63dfc2f684d30ec221ca04acf93025a0eac0d380ab20ba04cc7ba809510e61fdc72d839d10a9025630a851f0bda02541fd88c4834f3e4c0968f750b120c440da83fb0c2a3e1c28f88730fee05147ba81a71cb50c460168f8e825b00b407ac3fd1f1d00b61d580210a2a03d40168311032604b406089f886230eac188801f01ea00b47ba83ab0a2a025437c80af06e90c460168f7501ea14541d580a91a86025437c80af17ed0b2600f83aa805b03d412386151f263d944e888730fee0de41d58f3b003e174c7ca802d1ba604cc55240f59d3a14ec0cf83ab003e03d47ca419f8052396a07ac5150756007c04a8615033e03d43b7887507223e4a07ac0f504923a7497283af06223d9447a82c8875f239c7c342c98c2a21c487f8f9281eb09241d5801f0a823bca016cf930b120de41d586151cb600b442a82c901ea0ee21d5c0711f2102561da86d6811706bc0d4850a80e301c474e853b1cb600a47c98615011616b4038853b075e3dd41ca86150a0213fa045c3bb0b56155c2db40719f2616b4683827304e215241cd93451eea064c01e8e61075e0eac0388223259a0ff47a890e90586022c04a45499f26091c79d83950c2a4404280c86d0e9a0e5430a85008a7709cc995853a8a83350c12d8e7a8a7714ec9638f75003e185474e8f931f2a34ec3f9886f21fe3d921d5cf8d07563dfa29dc8c71d3a185429d80311f223e4c2d58557141914ee30a8f751f223e4c2c084ff10da1d34280d2071efd13fe7c985ed22063e1c1fb89cc846b08d479d421984322b1a273c82323e1130601b880c897b007c1e644a380ca01d20e0c037140d04be2c8803f0572070409784e281270b6404981ec89431ad44b5441b86a21e6a1dfc09b0f95036e4cf80da86d3313c620842f14cd0c5646d83be8563138c2b842a3a1ee139a14fc9c715450a7614f829d1d8a0a8c79f41f5a07a0c520dcd29704f1059e1bc8192821704dc09c875281eb02ac7ca40f1937a2634252816680cb09cc03285c701ea03c405d80dd1f223dd41588e9c81eb01941bc81931d9603d428a80f100ca) (ReplayFast.packedGroup 6 0x16fa2acc0031d1d155e00186948a93000c33844ef800613ba29cc0030a71098600182608a8f000c5d845418006223a13dc00304f514ee001891a87e7000c1f9453780063b7a290c0211d2509fe001827e8a3f008447d445980061162289c0031441142e0018ac28a0300844f244ff80062822268c00316810ede00183b688e30084289446b80062d3a229c02111b911360018d968893000c554442d80062ce2208c02113cd103e001904887df008447b43e580063f121eec00315250f2601089968787008471343bd8042240a1ddc00318fd0ed6001878a862f008418b43af800623b2009c02100250a9e00182a6875b008436441878042061a1d5c00315050ea60108d98874b000c9d6439d800628ba1ccc00324250e4601088c284ef000c13b420b8006082a1c5c00311810dd60018a8086df000c53b435d800629e21abc00314fd0d560018a68869f000c52c43238006296a188c00314b90b6e0018a40859b000c53042c98006297a163c0210af90aee0018a3e8557000c55e42a180062a7214cc003151d0a1e0018a9e84eb000c533427380062ac2137c00314d909a60018a2a84cb000c542424180062a8210fc003155908760018a428427000c539420580062b120fac00314a507ce0018a50838b000c52441a780062a620bbc003157102ee0018a6a80232adc001c0bb000609bc008830e82bf23ac469406580760db2001c065000609cc13781770736057c2e383bd1391057e13781770736057a0bbc0bb0492069c51a8177038a07be03b819b83123b120bbc177034e28d403282730ce607cc0f7807713e604c43ff82af085a066c65e8b7d055647920f9c67300ca09cc8588cc883df000c102827510be0a940fa41c5800644ea0bbc177034e28d20bbc8d502ee069c4f982b111aa09cc3ff813103de12d40e2819a83df235400180bb0262511c8f2851523961be491886190965069e05d80108337019421688cf166905de91d8a7c82ab2ddc3718da1021a104a072c59125c233743914075800601d2026c2c7009a087a06ec2490127095c16d8277060a0d8c1b28ce92386024a066c693151102ce06682710165033600f80cc816703344648a1f013602cc28a88d511a20372066ce61019a00d439f9145016609cc016898f0f3a32a41238271285a09cc4ff8543044611c46c9829c819b0f4406640dd96be02dc6108c5f181d033e17e80b6819b00b439f8273228a0eda065c98f061d02ce37c801f1dd50206387825280e302046ae8d510a3a3592018c077089100761a780e48023000ca238c91019609a400e8011049201c405980310ac2158c35e822904560b4c00a8245065a1c6c21183888063000c17682730042411c756824904e609bc03285c30062100c81e84090716025c723403180ca000c1398f6d1caa3dbc74c861b081200c47af40b3802209a40388249003a09bc066830d0006324416d9447019609cc16991870166286c0bb803f27c252741e940b3800632444b2866f25fe02cc57f8404819b01c4008800304d209bca238c91019615842c8822b1a1a286a038c01100e20924001826904de511c64880cb00ca09cc18684d125fe033405c81a704260192066c26904924bfc13985c10b1e4e32038c011003a01c40668249000609a4137944700ca09cc05c80cf291e1bdca4940cf8ad6158401080cf0cbe4bfa066c56b0ac20924176800304d209bca238c910196008432f84b50ad61584032827300424bfc12280cf080a3964295870915d22da4a2f87b080e30044124826904de01c497f85a108a6000ca238c9101960872038c003288e15ac2b0826f0042197a008c01d00e2007c00885610ad6008400194470b4a370445c85a108a6033415e82c304de09cc1248d6b047e256c226803f115a4e341fa852d0e8901c6008801d01ba000c2b0856b0042511c6e0826f1922032c0aa8273017201c4032415580420554059868f293e138c3bd41558ac2000c1e99047096a066a06ec2490022158400e8003288e3244065806504e603742d389b307a20f4c1c3947d02aa19ba0cdc9f904e602e4032905b1e2e1c2429041558ca212d40019447192209a42b0856b033607bc2d4826f0196208c05b8347080a4bfca0d8155137e2d745868b588337248c57b8992802300740018269288e3244065802103e6494c2be8011045208ac68694c4802309bc0019447059a15fc00194471922032c13980b9048200442c88e2905850046008819a848315fc032800304e6163c2e3839b1d2e394c79383551e9507ce124800304d209bca238c9101964bfc1208563162a091400a822b04ca07cc174871f08420872132c00304d209242b18245001a511c64880cb003e51f2120c00304d2092497f801d04de511c64880cb0042033c10ec06504e602dc2028709260614545b4945f15d20d7461542139eda186c7b741f380ca09cc44980b9215e069e202870928bd00760018c911b6a15cc2b6826904de511c00e8249048a00541158a10803b09240018269192236d42b9944701960914006801d286a190ca3e419b8006392c7f9800301ba39bc9bf8fac83171afc753417fa42a087204ac5e30ca5000e001887f04e602520afc06504e607ca040c2651a9501f67b7817f04263b1c0cd803d241e3d840408f6d00fa3da40118e5504263b1c0af818b1ed60eb40bf8f710df2)))) (q (q (q (ReplayFast.packedGroup 6 0x20c10a8f55135a0f3c5844055810609c4135824700aa08ac0608d0c80ab392c7a48083016618542b5856d0b4e16a421f801500aa0894060840108de36a421183f508ce09f41f98f5a88cf02cc29a443f8076089c0588aaa885f3d746d78ce688231b8c06e43f39f7225ec7a540dd81ba18547ad8f5d26ce3d2c79a8f490dbe17a21f8c44d1e3610bc70f43ef9e3610d422643ed94fa004c15841a79a7e34c40d343a9856e3cda198c27704ae0cc2184c61102f908de81e824880a34d3413b404f9e9600e672982371ea23d541848051009e00e4a4f86250b9500e69638d07007206b41d4949e846f0f1c03a41cd8e561a0425d81cd0e22526c41686170d4503262fd80c506a208049ca818512a236b40fa884b10ae017402f9133229218dc2e9807f0216021604280c91219042e55987571902042c3d340c9818a05cc0b8883680cf174c03f802900ce1a243ad875f0f56216405280c9046d078e6d593950e16078a1b7ccab07da3294016836f085e10e4653800519590fb627f802c87d7055c87643bd827e153a1c1c735097d0d2619e84a08653277c194405981aa0162193c02d04ed0b662b185c4854f076416c400980be002213cc3ad0b91093e2b98584848713542394217800a13a20e6c72b039905561f9843302a907d621c8839277106ee1368ae8832f2fac19187c717e1061621c919d0aa1058623391630581057e85681cb2511055621a81f4829701f47af4041870e01020a3cdb524a60b1a091d47b22b1048694b83b481a7007c6a192c71eea034c099877720ba52a41c187ef0e923e547658f8d154a3dfc09181210936430c7964123a58e3dd406981330eee4174a5483830fea21dc3f787491f2a3b2c7c68aa51efe0484796892d21863e2c2338f951b2a3d0c0dd866482434b1c7ba877f22ce3d0c16282a681a704cc9638f750eee3d44a5489f11f2a3b2c7c681610242034c34f80f701fa452c26f8f8b0c5a4c6a069c39b094502d67c886cf1ea101ce73d92fb1a8501be1a880c50f3101b6489802d000a2e24138802793f2142c4a78f1680330064009800507a20f3412f8145035a12d43158743041609ac8f885590ada38640aa83488033004c07983d0802716ec00983c50796020c49285bd0b76361434985dc802749ec002802d002609c419340138026009c7aa85bd00324b84161815e803309ac4d680830b7a157425684ab0296051c1c380191b99009e2de85bb035a4b1c07986290c4e15fc1278027082212ac01a8719081240f42e48534804f18a42de86270afe093c00292c707ca16ec0138123042e02d2013c5bd07da11a2009c5bd0b76004c03680f31a19004e13589ad010600fc009855d082212ac00cc24307e20fba009c26b135a020c01f93e10a0245343458196800b181400c80050026009c18483d2804f004c01386050032061407989670c0a1e748cc4027800a004c71b8a468027004c138830d22b61b2c0f38dbb0949004e13880050b7a1814009949f173a009c4c380728027001400985bd0c0a00647aa877b146a034c03789670811034e00c838712861c74290401380260fdc8ee40138c0a006400285bd00de477400f862907ca004c13c827101a509e65ce857f1bb1034ea4f89bd1e3a3d52037c94301050016002846d14f500163028e371a0e1e7425a80130032102c01686150736034c037915b23ba4a5c27181c703b60fdc1f383e9070e054ca2983eb077a2c84727859104f243dc1768ecf1cbe14244f080e3000a207c21f45098692223408c949881a738dc68386050f3a00640e38e4123ba088c07989671c6a1022009c605003201b40698013004e527c3a187130c0a0064284803f07d6040c08383d30ef61b2c175450981a6004c31483d48027034c3898605003208540e3810926a61484009803f1c8106163028019010609ac3a540d381a6181431580190b7a250c138821500da0f3c01f850881a709ac13886050c56007c2de85bb061e16ac2f080af22b647742af824901a6177c0c245e18c0a18ac10a801900da0f3a2d5c6050c56085400c806d007e0f3a284d15b0abe079c08385ab05c6527c3bd44a58b7a01ce039824e88db02ac2de85bb042a142423684e3094a0b04a2985dd875a2172284d49d0419085627485bb0b7a09c410a830d0c52189c284949c842b18a427485bb0b7a04cc85f8083042a138c28485dc842b0854300450982121db428445dd970e249210acefd0c0e085416f8e83261608aa20ec73f23de2caa072cecf1eae0aa47b540dd9a9e1072018c6ab0061008601080e48007000c06e40938006024a0bec00302f905260018148862b000c18a45cd80062ad214fc003053d0da6001836881b7000c06d45cb8006245a172c00305c9143e010850e811f000c04745c580421782136c00304d9170e00189dc8b7f008432344cf8006133a2dbc0030bf90cde0018336864f000c19345b58006236a2d5c0210da5165600188468b2300843ca458d804227da2c3c0032521109e010842680e70084039458580422c9a2bfc0210b69142601085088113000c04440bd804202f218dc003063515f60018982804b008401245438006150a2bdc0210c110b9e00182e68aef0084495456980423ba20d9c003036511ee001847a80df000c03742f780420bda2b2c0211ba1157e010897e8abb00844d0455b8006) (ReplayFast.packedGroup 6 0x154016800504e20fc402788d50042021c7ae80e3001600b40028369016e195c10940218016015401b838506f2004c016800504e20fc402780970c561e740e98673051601c425a8021011242f2038c27100e202ba04bc27100e2025c057c9130ef5025e0058d07006e0e1430086410026138c25981d903be12d4597929900aa0de4016800504e223549ae83f1009e06f4044c515010e038c277407180164a6402a802d000a01c413883f124f615c2038c055001600dc1c2838709c62e245c38d850a5e140493b845d044a373202ac27100e200dc1118055061e263c4e5830d293a022202ac30f0016015403892990026001418684e327fa52740a6824911ce10149de94530582182c13089da80ab01c411180970ef6397494c93fd29820bb4009802d0492239c202851524f613bc02a85ea812f002c038822303f102261e9800a80e3002c01b83c504e20c3493d949f01520c3ca608557258e16ec2d682ed070a064401680050736185431486271cba278c03880e301461d9c40b84410112025c1ee91e5136e069a04bc5150a76060c2874089801600b400285cd029208141398cf3057501c6a4f801308f217aa02ac0e308f100de005801308060014204852f001b37e4124400b801a002c53e400d84e248ec1f7802c801708340058013001a100c135803701520ad494c898f049202cc7018cdd204a466201bc013001a100c204800b049240f44738097050606344688329274a14d40938317216e1b2c8a2400d805a0edc006800b1bce00dc04480711c1a0fdc17384e907ce015499780a90cd2118c18e4055811209ac006800b1bce01c4683929905d6077c701805480e30fdc27484c900160df44c780b3049a41cc0388f98811300b48ee83b6801b002c0168013050a0a0c124826b11ce0224006824505b20eda044c02d01ba0eda01bc00b1bce13242748e5c8063132405b82e502860c1c137400b815e00c400580b1228a1d0c1878b89104d002e01880af002600b4683803700161ef40448409080a02cc8a28743018603cc13f90bd245903ce8788f6d1caa0f045f440c38062004c20280b3228a1d0c18790b08167004c0594089801600dc016808907ee2c6c18d90b111fa154c01f826b01b502260098403011202ce1358724811300c405791450e860c3c85882a321ee10a2005c0310ce64a64009873f083a3bfc00580150a5a483c7664037806200b401b83b70c0a1e743394037811200c4016831b228a1d0c1b7872916360fa430287bd015e0b7c10d8013252e108c06181db049200dc49191b30462346c13f835f0fc244cc1288bcc811300c43de80af05a600b41578271006e161c0d98b95053d00de0098249006209ac08380af05a6181412693530a420a3401b803f229a05942748088806302cc23085a30c06007c079827111922614a60803081e700b431480b308c2180c2c7837d265e280405783b70026114c21183e703ce16fc12440b3815e02cc03a82cf077102ce138923b061e29f2057c075005a02bc0dc83b6815f02bc016828100260edc30291450f3a1d0c2be83a70c8a062a057c02d05024cbc00f838f04e215f403a85c31ca502268778ba31c7d021e0098e968107122402740558492004e02a8075000a01540598083010e0f2c0168013003e09c41f88f55082a3d247ae86df1eb5021e02a808301e600141cd8d6d04e2091c01683f1010e0514762408780aa016c0278615025a021c3f983fb10de3d5c7a489d11eb5020e1c9805584e201540418089015e11b41e740af8106015405480af061d0226274808301121b2c058c3b7005902261388055061e0c3404180a90112508c14182c10076091c1e184dc8113020c02a80a9061e02bc186802d016602243148627140202a416b82850566217451284c9016243bc28284fd07fd02c674882e71cb90226054830f015e0c341768e0d018211ec1d1408384e2030494c8055021a091c04182d3016202241ea8c93065602cc4518c471ed1043605980b101120f546498055010609c494c8d07061e370c26485db1ed102c604483d1005a085c1db4089818202c41388083007a091c94c83fd07f201540598089002e04340918511052a07849f1830f1396286c2ce8acc8247005c06e84cf07224a64683802d133a412c5088d29070a0eda086c03d010602c41c88271048e4a64683805506560b4c72140dd8a3e1e0a044c0890c0a054a044c083007a02c46e68055099e09ac0168089021a2e1c40383b68107083402ac0dd07f202c40418d07005a00f402a8271013603c491d83b70c0a108458d80c311b202dc73b8243075503c600283f081bb020c02a827101ba0f4491d40dd8742020e02a827104d6007c06e8083024648ec07883b882473bbc078c215024628d206ec01f00aa09c40578a3480ab02cc02a803d01ba03c400f8f4727ca02bc7aa801321c234da078c0dd04d603c468380c11a1a10fa078c055048e1f0c1fc808681bb015406e8271048e02cc1fe87c301820fe42068f0f070a0ec46d782af0641037601e80b31e8e4f947aa8013293d015613582470106015411486270c52007c8f6841101ba005c6d080f116ed08a602a80b30452164c21742298106392c7a4805504e209ac0598e190ce608a4a6283d10bb50156041826b016600ec13e80551c3219cc114822b056e00546838f2484fb)) (q (ReplayFast.packedGroup 6 0x2a9471040f59f1e0a6c0708f8d011e01cc1bc8f950d3e03d437c8aa5187e1b847b240f59f1e0e6c7c986dd1316464a070c0e11f1603043c340e19f2a18cc7c980e102663e42070cf7f011e01cc1bc836b096e166459b87ef250e436a047c0731f2a123483390891f1d01ce7ca8f75000200f49638cf11f1a3e447bf869b0df6219c43b80730aaa120c07a4073853601ca03ec0231a861b9a015c08f023e00f400f8f91072a3e4c1fc8f870ba23dfc9668e5b07fa3e3c7658999073601f44e6819d00563d446e3806b9e860c4c86d402b82ba0aa44d2802b0eb6001c07d80fd0ff60f8c7a1806b1f15023e01e92cd023e007c1bc83f907fa04bc0008f931f0e396c7c88f7f072a36e47c787490ff64b5424d80e11f1613b497390da807b047c7ca8145007a0fe41bc811f03260e140098f6505de03041b6864b00ee04ac686882b021e040c0478d08828b047c1fe8f931d963e3c24883fd00fa06740608178825b1094010411f8162022401e83f9070a1cdc2298b2109c500ae015811f0efa4c4206ac0d50041048e11e853e8217092c01040f7877e4862022c4390e723874428887b2192212c3e8913310ae05d428d820106a217ec062806f0e024524348890b257e376c022859b00fe027c2c0810b00cd01b60fd83610fca1e240b591d8807302e45b4843905b500de5f380990dea2d5a013c5b30171003637686ef002219b400f8027001a0fa42bd83c909c22c2405c89a71f1900361fd852d0019009e00f83f707a20fec008866b0cda2f8c00f83f70a5a15ac41183cd09c6361c0d683f48023007c0a383f7074214cc1fd852d07ae1bb428a8e2d049208c46fc87d7252e23cc2738011004e00dc1e6807709c62e1c1858145053900de02d8651006e0714150824109964e248e08298806f02e48a184391216212c7ba8b311cd227646438b7317aa322c41d837f20c622cc26594650fde111c35d93de804f016c1d0802701720d744858c76804f2fd41e684b50a8e474c25a805b09c62e1c1858027006e0e7419b403797ea1cd48a4843915e227ec9048c74804f01b40914011849237e494b823107420f5c328801117ea32dc6638027199e2e0463c8357079a452425a87b50f7222443ef88b1109233343828b870a524342008c2491bf24a5c118805b00222ed45ba8bc5007207cc8a487b50f1228dc56740118a9209246fc92970462016c00880b917aa087c06291490f721de405480ea802309246fc92970462016c07b8d9f191a00dc00891490f6a1e2451b8b4881ef4a5c124823100b60e8407b80b91ac60a1c64480c522921ed43dc87890ef228dc09680ea81ef4a5c20582491c5a0e841eb83cd01ee380c0ef81e1103503de25a8175023a0924118805b0daa19442a2949d005e425407b814909ea212422386fd0e0e1aec0a78153228e323c63e8d5315e9054e3da87b910521e4c24c81a321fa027478183e11dad053e15582651aa609a20a4c83f10821e2441490c90f6e12641bf87f1102e05240a7843d1d95053e0629149087603aa0a4cc8f146e2bd20a3c3f707a200662748018828b0f9484a4005800a0cc2028c00500a104860028120800700140014093800a024a096c0050629048e00287fe8173001405c410d800a16d2079c0050b2903c6002857481c700140a740dd800a07a2065c00505a9030e00281548167001471d40b1800a1162057c005089102a6002842c813300142074097800a254a044c0050769021e0028cfa80e3001469e406d800a2c4a02bc0050b81015600285c6808300143094039800a2f0a01bc0051b3900b60028b4a804f00146694025800a05da010c00504ed0066002845908fd0056002949080271cdc08484268017001405c835508723162002c0050026005413880ca800b002c138802d000a0fc400a80130f3a0a3c01081ee802709c40058013002a38940098021001600dc158801900d9004e48980130a2a002c010802d000a0fc4446894f0a15004e009800b080a00941c29339000a02ca012c00b070e005494c8021005a0014012802704160fc429c93e1146200e42c682591c9e005401680130c2a4054755901720323efc2c18702804f0094010820b00160e1c00a8d0700420014186852b0a725134518825d0ac90096005802d000a0fc401284e30016009c00a83d2804f0de402d8223009d0096013800b004a0f1c93d4025801600541e980270026002c2028385070e005468380210416009418780410c16412c6b38ced1b4a239c13c404180160e1c01380210416286c012cb87029a004c20280152532341c1748d8524ee141c02b8024804f002c010802d000a0c3402084b5004d01064898f54802f02dc29b8354802b09c400585bb0b7a0154054830f1b1e11b4186801300e200540f086bd028e28446c4800b0b7616f46c780210026101429a847124f6058200ac055001616ec2de80a9061e363c03880210416001400981ed002a0acc51880b30805005602a800b0b7616f4054830f1b1e088c186802100824e940438015002e063c1d6885d05ae0b02043c00b08da0c3401081870a6a49ec53a40718042082c00580a9044611b418685bb0b7a00b400281e705ba053442e83cf075a28c41b485350131015601b800b07da007c37f4037801603c40164021801600b40028055004209c425383f107d90086005803706f2) (ReplayFast.packedGroup 6 0x81c92b916d020a00fc133876b049100460088bf10a2a148c28b803500a6013201acb0517e2145c2918033002202e45f38035043a2dc45bf8937269a0cca01acbf1017202645f3879710ae1fac101804f06ea11d4060803507ae0f9c20b8cc2809f2f9c5fa86b90f7d00ce0088bf10066145428b810b009e014e34386c504c62dfa027c10b17e200cc2918011009b2e1429e8474806702e404c8bf517e2132c73e884b22660c8c8a48211126a032456b401197ea0c8c5f880b90132149401b84cb006600442d8865b28c900de2d785f71bdd00ce5f881f70172026429294b9126a24cc426888703220d2401b8be504ce04fc5e6401197e207dc05c80990a4a52e401989351266013c265885110f64324425883b101e44cc5fb805328ca16b403180110bde21ac43a87490ff61f3c0268beb252e0c9c5e6835b01920c0a026c1f7082e4cec18f923f124e4b54026839e80232fc405c80992972214443d873912a218840cb8bcd0be603645d684210022426a031cbf101721ce404c85f50c42174c2e785d12292105c4788bcd17d647845f740538a4a195434e861f1bde17d48824033864602e45f884cb03ee02640f185b10b5e014c01986d5014e1494a5c885110f6213c4488739126624d4031865121a21c2c33e8621220a2b5c2e880c9082e2f3494b8bea80c724d4499874117e202e44708bef008a2b9a019cbf70ce60644019405397e2132c5f38c9517e1013e162819100ee0bc4185819a809b173c35986b7220900d62978183006a06fa025c52d085500d628680ed080d00a631b804700fe00a404240079ca6001c03a40338daa0232017c5fb1069001e02d804f006a3b14019802f0736008c7ad858907021fbc3a483791eaa0f940038e971ada3c9c7a683cd125a430c7a9849b012e457a003c05b009e00d400382af003e0de401183cc800f008c02d804f06f2026c01a802f07363d6c003840900b6013c1f28f551d8a162401983810fde20843fa88771eba01ac7a987fb0ff2014c0258dd9009a11a2025cf531eba3774762862d0c9a116ca2b8063057e3cfc662804b1601014e0298f5280d745f44f784c708ad001e02d804f07ca00d47628033005e0e6c7ad858907021fbc3fd800700d63d4c07e87b303323d22035cde5009a38ba003c09b1d8a3d6c2c48f57137e24bc003807a80a7119427d804d89d6249c7a74035805e008c7aa805b009e0e6c7ad85890fda3c9c7a6837b0fde1fd43f9874910ee21bc49690c3006a3d4c24d92391eba07747a4403585360e62017c05b009e008c7aa8083090e120401781c1203100be02d802302fa020a011c3c7006a3dd424e802f07960e6c0298f930046102474e8b311a760ecc02687ef16161eac8f8824b04ae08d2029c0b9005e0f2c077403581124a5c01783e50042014c01a80c1048e2ecc2a185210a3e1cdc38a871b1aee51241fd80a90072449ca5381d701ca0cbc04c93910585014e94b8021005e0f1c20484030382014c21181db24fe0d9c8cc40538e2a4cdc8cc800d285900be1e383cb073600bc0d6886904460f1c6b687ed00a608b412f84030e4e0e2494b8423037247c41248325054e000c97f927f049e15843638677011900be71680b907ca00bc011807300d6388c5d98a3280d702e43f787f10e921d34035808b0c3601f47c2408b81723e0c03ec3af108501ae7958f3325663cc2017ce2d0172102420181c107ae00bc034807306fe01ac3f88f2b1e66349479840739ef23dea035c37f0fde1d24035861b1d463e147698f6f108606642188d1680d71fe43b787ef0e923e0c7508353108610c405140699eea3d947968f931efe3a741bf87ef0fe61d2486780a502fe210a026c3b31efe0134796404385fe434201ed297064d008e04d805b007a194403a839b004612d401580ab1eea11f47c88f7f06d616640348ecb29523e4c021837f0fde01ac2478f8f017201f44b4826f07f6039c7c387750ba22244039407d804600ac7ba8075007a01a4765809b00b612d40558f91008601ac24788e3109e22447c7847d29520e6c1bf87ef1f263dfc2cc836b0ca202e44e1838b07f63e1c2e8807390b219f4868804d1ada3cb2035c2751386313a026c0ab1f22166444f837f0fde1d2486790c3009a501c24d8f43058a0bcc17c87a91d9645f47c581132639008e7c6802301a63b2c03a83cd07fa3e3c2428f65139a067462a86c116c5008e7c9803d018201cc7ba8001258e0fe40118f9109823e1c1ca806a80e701d41bc83cd003e00f2034c3090979010e0218f75022a52a42d683a1165a3dfa021c03d00560ff47c983951f1a3e3c24283f925a63e3c7c38f8d07363dfc37d88630e9211547c586410086126c9cc8ef51395010e86182f51e5900f603480d31f223e540218f75007a3e3434d8ecb09163e4c2c18f7f0df6219c43b807c808701a40698f9106f212dc03980691d963e5415687f510ee1fbc3a4849306f20dac0698f910b0602e46f9809b0d3602d439985af0d3a1a5c6b68f930b263cb430b820f012a350c031946b12ce21a431880430ace3dfc43083970386084a039c0691d963e5415687f510ee124c7c98d4304121552034c96700e60de40708aa500d23e2c7c6808f1f2a162c0298f2d1efe258c4964069811603840478f9500e6162c1bc8129211203d47a882b31f263d0c7b280691112))) (q (q (ReplayFast.packedGroup 6 0x37e4159849b024e100c1bc838505ee01e401180af13b23a740cf8f911cb63e2c7a1807b1efd008e0448000801f070400990bf00460acc0078127036a100c27180310c16099c12492ff110a40842b488bf0631003e0118d0d0a56133c043809700260acc85f84e3004e182c01d8055001e1e841a382f70e322e442bb803e80ab42fc011809700260acc27180270c160d9401d8e0d1a1a14ac2678bb300aa168c2d0895b038e0e2202ac40309c6021c02b803f00aa12a402c826701c50166211816d2331015625981ed0e3e140c827403f83c2079c2598719065a2bea01dc10921122e82013cd0d099e025c2f8822d0b4a12cc35e81090825008e01180270062007c85f84e300ca3434a5988b7170e03345c540318b4a1af40d881ab13b6138c0a688fe804f008c010801f00e613144aa40238046007c039809712e20a4a011c01f217e004c011803b024e092411c8021190a466401340238026007c03981070382008c123823f1b9a009c5a184e2804f42fc274801f1a2a0e6c0e0840309ca0f5c0448068804709246d48289036a32d2009c077004e39e401380c10c2213a40108207004600fc06d810507ee0e140094023804e0c2c0608021133e0d94124930b09c605345c380231c1a093c0f5914d0da2487a011c027018213a4124802304b60f42013c05509d2009c03b8023002200c401082070ce642c41e8809721ae0e3c0c0882f12e100c601386730022009c03b8055096a099c01b812100b204542c990b1020e01c41248955047a08e46e78cef026a01d417d8359006101d605c8143045e2ba2038c247017a0a4414b822080b3007c7794055802200ac152824900e642e4090849e806300dc7978121289500b63e08c44804f235403b402587360154013807500b2009401680b7004e0e6c05c82670a8213240dd806104de530c1a74025873600b405b80270042009478d8031073601c2012c03709aa0094480922128960bb451a889304320d0c19a8d0501fe2b6a012c0370736030c1f783b7086610d48f091e50a360092045c26717c100b601680270736099c03880b9016213240dd806104de0d3c2fd84d680e3015403a8059899235ca016c0b7073600dc03880150ab60164134810d0b3e00b42648a9680b30e6c02a8027002a01d401884db1ae500c6058803080a302e401b936309a24cec622401580b20144274801500a248ec226843702ce014402a80751b7d014601b80cf0022224c02c8125024e01440d480ad035e02f41c880d503d901460458037019e004402c81271972224c02882ed011a42f485d8e83004225541718123122233bc1c28372811b00dc067801100b2224c0108127024a03444ed839104760922045c037019e004402884e280b3030401b80cf002206fc28a88930042228400a844d0d723c6c21c91fd016e240459f4051802a224c226927b096a008c78d84390aa22144864889305da43dc1428b89089a005401b80f7010602f402c8b44809717e486940498cae073201bcc2b006e012461885231849012601b809b009500de02880b9059a10e401b83d705c2023201bcc31006e2d7406080b715ba136402480b9059a08043998c250cae4f6c55f404980922b72028c037009723545ae4049806e2d7405b84d9022a02e4060816322da06dc618852f184a30a432b81cd117a309c5fd86931b0a12c46d280050c1500de05c82cd2286213c4148051016e06440248d09006e30a4025852d184a308c37c84cb05c219441eb8cf708862b7408c8496806f012460680b9059a450c425883b23ea0f5c9ea8051067a214443d8439011e0e6c05b87331292253401b804517a610946128c232976111ca4383d92995012605c82cd087202dc04c80371b5230a48a1885110f625244a680490e0e1acc35b86bb0fa6532c9c7404981720b3421c80b7013200dc6d48c29129a25245cd8bd32286214443d90c9109e1f24100808f07361ccc4788b8d07ae110c2128c23018e17e49a58445247e44e41ed83d9009216c404f845106e21d6c613880326222e1c1688bfa80a302e416680210116303411c80511852028c8a1884d225a029c5ae925b2575029e05c82cd0146450c4268887011630340288c29004202dc9088c3108ee3092051c08b181a014461480210a3614645ae92111861022e0518b5d013602e405b8733059a028c5ae8173069a008421c8201011e0e6c4a4894d228615bc8ea884b10a2027c04e90c9014e0c7c04540a781be1d5c0a880f9123d028e05188d51861028e05b82cd0d6a23e4612409b8a4a309204cc231016e0b3405c823917a638cc042408f859a02e461084370196015417280751d11023601e8c2281174a5c6114085900a1542041c955004101fe0088077023a15e203ed35305b22d0c6c383d1070a0e1c16382f708be373203dc101071901ce15e90b1002101ae465801080c71a0425c86cc80a7273c4268887225a212c3e885270d6a0cf43c791e92342453c24a8010809f0bf4386400d853619cc08e819100ee15e47888f131e2a13a4011800d073639441bb8f06809b031c2fc873b03fe0d2c3f487e10fce1de4409887b063e1064a43805d0b3217942f192690b721ac4431885b0e921a141cb401180222fb2019c3510aa236b4427884b09862244868401197e200cc5f38011013228d4455403384ce00cc5e640358182) (ReplayFast.packedGroup 6 0x340c8800f002a244c6bd803d09a202e401b873b00da017c030944b12d225b40fd91db0fce21ec3f488130696014462280170bfe36f402585f925ca17940268599007d005e05c802d04dd004e11882392292000a007c8d5002e00dc00982ed001e003405c80b7061a00745b482db1c561c3200ec03705da02e400e84d90081007601b80b916461fa46278793023233cc62c801d208614b4a2f86f905723b1a00ec119006e3184a53925928be359c141809322e5005e00982ed001e00341d28021060a244c05b8017006209bc6308c4f180a05d408c801d018a019a018c0dd060a0bb405c8031087202a4a008310806302dc18282ed01724dc40d0884f127a24e46018bff06221e2408c92c90075005e5b4803903422d62009c00d0172004c05b84d9002e0b6c2a888570fd62c8c0348036802f004c00680b709b2005c7aa80450e8200841b384e30062076408c8ec500020f7c91884b2808b003405b84d9017200dc020c70d192a09d200bc013001a02dc26c8301006e005c018403b808a019a018c0b912ae256413a80a90192019a00bc00f001a02dc18080370042004c133800d016e0c0401b84d901721ce40018351004a02846c28d1d0062005a012c00d016e0be426c80b90776015400fc93d12720322009c00f001a02e45b480dd016e313c08c80131e363c14010826701423184a538003183217ec31c8d8518b1004e48980b701ba00341d282b11eaa3b1400086f90ca20adc6a990f71809003e00788d5006e003405b830f0026240426c803b0071004e0068011001e00dc17d830f11aa04c2007c263001a003c5b4806b016e03740088117074a02e413380030bf6007c6d986f90d0e306432886af06724c4c76387cd18b2004c011d27b1809007e0078b69001a01ac05b80dd0022045c1d2852d189e01dc098865d27ce3b1c1858ed518b20ce460c88f3170d003e3a0800d074a013c6d98c850d8e009405b806b0a2a14b4299865109b2151c1c1818911e6213c015889106161a9c33d8727001e13a48778c36801f194405b800d09b201ac28a8547109e2244353870b031207940e880b90e7205a402d884b22660e946a9802b00ee3b1c925893b0706007c13380030082003c380825300fa008c1aa404f84c6013c01280b7001a01ac26c944f00ae0c2c9188a0500c60194034c05900cf099c0014065a89e48c450286f90ca202e439c8011074a045c98982670172000c93d8c5706aa25844ae804480c7003426c80110172004c0c48ec704ce000c02c8339059225144a08045182d016605c82db1212241401c80c880af003405b84d900d60624015404f8a2a062403b80b90e72004400680b700d6244c0f2854702d2074409d884b1d8e44cc13380030bf61c0412980230592153416d40238bf64bcc6ed805f271e16c464080a50f4900360068057016e00dc57482690172244c571804f0e1a008c00882ed002a224c5778ac701fe0cd456d4057806e02e41348ae90872244ca25400d84ce00340128ade80ab02e421c8f04808f27e41de404393f2450a006c39b000609a406280b915d2239447485fb001a10e405b891304da15440c281f5010a47242c085af109644cc3e88701008e019a01fc0950ec900ee008811705fe00aa018c551109a44b429292470a96037c1f5402b9eaa004c76240278cb22ee40214023869610e4100872f0996195c3d78523028624dc227946510961a6436c861710b500862968880801f0c941b28363002239fc47e893b0ce60c2c2718a2d0d7a2e1c08889fd0c82104ca27400d840207f4134400397b600845ea8ad5069e02e421c82010e72003c5aa85250a9e2134896884f105204642668003002201dc0a08bd109e22f846428651001a1262001c34f001e2d5429280b90e7210e408c815f0a96037c100854f099a212c0118bcf060a02845e8834d00a605cc5f087570e8204d40ab8f5500063b12011c34f001e2d5429280b90e7210e408c82010a9e213c3c484cd03e202da007cbd5001e098c5f0400f95aa006c291884f109620c441d80b7117a2f3c29e8bd9001e018c1828d8517ad003e05b88bd179e1b541a7820101721ce4008867327ce046c5eb801324f500060e080010056003c720400380260ea42eb400189d2138c05b80011a1a000c00781c10a2a004c25a8115049208c4013826700624ecc113802300fa02247a840318006000408a84b50a2a138c05b802704ce09241188d0d0a5602e40078afb0ad608ac5c480ef004702e4782802304d2021456a4027804200dc4aa8b890166462c8f24023816e02e478283bb05f202145e740038002008c1b280130a560ae40018c850de61b0c57d40038026000401184e31a1a14ac267800f09d2070429a8d6904ce000c124824500fa144c51882368047004c15980830c1500060098125024e000401080d113b604d419f84b5006e14cc28a81150492022411c823b00ea0e440598bf911363132000c013024a049c0d88023224e1c5429080890026138c011852f1a8e2e1c2998515096a045400081cf006100060098127000206c40119127024a1c54290852f049237e4201400186f20002011c013060a099c00982ed09c6003c27481c1000601f401382370a66145425a811506f2008c057803198162bbc9da8c6c804f14bc29980f10362003c0e084e90026000c03e80f30492)) (q (ReplayFast.packedGroup 5 0x2dc05c8213087225f44c084d90192022a004c00f032227e4007800918da084c05c914310ae004c60f8173087225f44c0800d074a001404580c900de05644854013801e002410980b918da10e439c897d1302064400683a5000a099c023800280130034004800f032216dc13780b90e5a0e940028275099a463408c884d225a46841648013068a0044050844b0621004e05c800d0012001413a8119001e06442db83a504de1334396918d109a44b48d082c904ce000c2fd884b226614c469181cb010202ea004c019000a003c05c8009011210e41338003002a03140094015832205bc0ba817318c230641f386d1065a494c30688a70dd6107c06b832f08ba4f740488dcd070a02fc8cc4013801e064405c800913f210e462783af001a0e9400283510bf6004c298878d22661d5c12a813b027a086c602800b1b6201fa009c0b90bf606441d2833d1e1a30640508013180a318409d8ab30d66106c4228754801302e43968191001a0e9400c8005001e00544b68017000617ec062801b001200bc63086b3003a30640108f0d0142301437480b6804302e41d2896d0d66007406285fb06a225a4396839b154e027404f802d00421e3443c889d034a188c95f914f223e056c2cb85e30d2e18bc9344021818a17ec1a8913310761d5c8a484f9026e175441b401d818a17ec1a8872d067a007407587710ee644cc3e88aaf0eae221c12a8139004100be062896d074a02e40098c191a320cf400e802d8f220464627401d867a03142fd83510e5a017400e87b90faa229416582550043447c119401d8f2607540a891a08027031405c85fb03220e946d482310026106c3dc813b0f26301462780a11e1a14c2004c0c512d225b400683a500320e6c05c817502e205cc6308c191b52004c3dc91330ef221e407480eb257e065400487f91a76052a00dc19113f1005e1338004802b0e6c05c805300ce273c428887b2192212c89985270e5a17ec017890b0d2203148a492bf04aa16042cd8c9b0f5a1e8c3a68c810b720be434184d9006500160068037001e001400a8c6d16d202dca0b8c4e802b00dc00a8301016d005601b81fb01724ea43f488530086084c00d8274800b00dc00780b9002a005c1378d1f17560304002863f0fc244cc0098248800b0bb40028e76802f00dc0068017120202da00bc015006e003c00680b9087202a4109846b0a4613341a091e500220bb41d58005800a508200ac037001e003405c8017002a10e41098d7f04e900564898017189e022400a800f18da02e401b800d03f6476c3f188870fd21f7c3f28789025a02e41eb83e718c21acc94f851d09f213cc0e4923c802f) (ReplayFast.packedGroup 4 0x2e40068005074a004c3968015000e02dc26c8009002e000c2fd853d00020284182801d0562003c00593710bb2212c34c8aae801702e421c80a90a6e002a007c0b9059210e400740018172000c05b84d9002201ac32c80350a2a462427b8383109e213419d8891110e1aa4013861b001e000493d835512ba25845cd400f81720b244a289410191002600a800d000a002405b84d900d1001e00c8015002600341d28005001e02e405b84d900360044035830b04f6099c003802b08721544001815112a22e9c42583510bf6031404287570bc624f449c9133005207d200dc015001a02dc009800500ce02e400d8439015222f4188401b89b202e40d0801f0621006600a8009001a00141338003016e009426c8059040e030429e92570002266c28a8f55022a0c2c0f2828b26be04d49d7914d095d0056002800916d2004c007800d189e02dc00a8c191a32099c32b84d312d225b413780b90e5a0e9400185fb018a14f4630851d009205ec62c86e9180a1a4c0a680190bc6179400d914f0676004400ec3051b09006e062834d114a22740ea9133155e04e431b867f0cfa1d6200cc0b90e5a1b9445287df27aa110c2594015816e134c1d280b9018214f4000899b18c204540248efb00463162000c2070182495c000899a8027003c636800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28990 : (runProg 6 (evenMask 217) (s28990,get4 s28990 0) p28990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7668 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R (R Z4668 u106 106) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5241 u20 20) u84 84),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6218 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R Z7802 u104 104),(R u1 Z201 1)⟩,⟨Z1260,Z4825,Z1260,Z1260⟩,⟨Z2147,Z5443,Z2147,Z2147⟩,⟨(R u63 Z3024 63),(R (R Z6849 u99 99) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4116 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,(R (R Z4972 u76 76) u106 106),Z1413,Z1413⟩,⟨Z2329,(R Z5650 u124 124),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7139 u99 99),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4251 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1736,(R Z5111 u112 112),Z1736,Z1736⟩,⟨(R u49 Z2542 49),Z5836,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R (R Z7260 u18 18) u82 82) u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R (R Z7690 u94 94) u104 104),(R u65 Z31 65)⟩,⟨Z960,(R Z4722 u124 124),Z960,Z960⟩,⟨(R Z2027 u104 104),(R (R Z5258 u20 20) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2883 u24 24),(R (R Z6527 u94 94) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3875,(R Z7831 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1292,(R Z4866 u124 124),Z1292,Z1292⟩,⟨Z2212,Z5529,Z2212,Z2212⟩,⟨Z3091,(R (R Z6914 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z483,Z4170,Z483,Z483⟩,⟨Z1490,(R Z5009 u76 76),Z1490,Z1490⟩,⟨Z2358,(R Z5707 u124 124),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z7165 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,Z4424,Z692,Z692⟩,⟨Z1821,Z5145,Z1821,Z1821⟩,⟨(R u113 Z2621 113),(R Z5865 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R (R Z7291 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3738,(R (R Z7734 u99 99) u104 104),(R Z87 u82 82)⟩,⟨(R u86 Z1058 86),(R (R Z4751 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2056 u38 38),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6667 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z3981 u20 20) u84 84),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4901 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2249,Z5563,Z2249,Z2249⟩,⟨(R u127 Z3151 127),Z7030,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4205 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1513,(R (R Z5043 u76 76) u112 112),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5749 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4494,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1837,(R Z5185 u124 124),Z1837,Z1837⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6035 u18 18) u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3560,Z7431,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z159,Z3774,Z7754,Z159⟩,⟨Z1167,(R (R Z4773 u20 20) u84 84),Z1167,Z1167⟩,⟨Z2128,(R (R (R Z5303 u20 20) u84 84) u112 112),Z2128,Z2128⟩,⟨Z2987,(R (R Z6761 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨Z357,Z4048,Z357,Z357⟩,⟨Z1382,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1382,Z1382⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5601 u106 106),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3196,(R Z7111 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z581,(R (R Z4231 u20 20) u84 84),Z581,Z581⟩,⟨(R Z1631 u24 24),(R (R Z5065 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),(R Z5783 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R (R (R (R Z7239 u18 18) u82 82) u94 94) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4576 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R (R Z5221 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2750 u118 118),(R (R (R Z6189 u18 18) u82 82) u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3614,(R Z7640 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7674,(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4680 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R Z5245 u20 20) u84 84) u124 124),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,Z7809,(R u65 Z221 65)⟩,⟨Z1267,Z4838,Z1267,Z1267⟩,⟨Z2151,(R Z5469 u112 112),Z2151,Z2151⟩,⟨(R u63 Z3036 63),(R Z6866 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4123 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z4977 u76 76) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2340,(R Z5659 u112 112),Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z7146,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4344 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z5116,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),(R (R (R Z5848 u106 106) u112 112) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z7267 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R (R Z7705 u94 94) u104 104),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4733 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2036,(R (R Z5263 u20 20) u84 84),Z2036,Z2036⟩,⟨(R u88 Z2903 88),Z6555,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z276 86),Z3880,Z7839,(R u86 Z276 86)⟩,⟨Z1300,Z4882,Z1300,Z1300⟩,⟨Z2225,(R Z5535 u106 106),Z2225,Z2225⟩,⟨Z3095,Z6977,Z3095,Z3095⟩⟩,⟨⟨(R Z506 u76 76),Z4180,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1494 u94 94),(R (R Z5014 u76 76) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2367,(R Z5715 u124 124),Z2367,Z2367⟩,⟨Z3264,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z702,Z4448,Z702,Z702⟩,⟨Z1825,(R Z5150 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2635 113),(R (R Z5887 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z7333,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7738 u99 99),(R u1 Z92 1)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),Z4758,(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2090,(R (R (R Z5290 u20 20) u84 84) u124 124),Z2090,Z2090⟩,⟨(R u113 Z2955 113),(R Z6683 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z4906 u76 76),Z1355,Z1355⟩,⟨Z2253,(R Z5569 u106 106),Z2253,Z2253⟩,⟨(R u127 Z3162 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4209 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R (R Z5047 u76 76) u112 112),Z1553,Z1553⟩,⟨Z2475,(R Z5766 u124 124),Z2475,Z2475⟩,⟨Z3318,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R Z5190 u124 124),Z1860,Z1860⟩,⟨(R (R Z2699 u84 84) u124 124),Z6083,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3575,(R Z7481 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z174,Z3799,Z7760,Z174⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4778 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2134 u106 106),(R (R (R Z5307 u20 20) u84 84) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2991,(R Z6822 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1392,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z1392,Z1392⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z5609,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨Z3200,Z7115,Z3200,Z3200⟩⟩,⟨⟨Z589,(R (R (R Z4237 u20 20) u84 84) u112 112),Z589,Z589⟩,⟨Z1659,(R (R (R Z5069 u20 20) u84 84) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2529 113),Z5787,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R (R (R Z7243 u18 18) u82 82) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),Z4632,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),(R (R Z5225 u20 20) u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2775 u22 22),(R (R Z6195 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3618,(R Z7645 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7680 u118 118),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1984,(R (R Z5250 u20 20) u84 84),Z1984,Z1984⟩,⟨(R u127 Z2852 127),Z6301,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7822 u104 104),(R u65 Z232 65)⟩,⟨Z1282,Z4851,Z1282,Z1282⟩,⟨Z2155,Z5509,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z4984 u76 76) u106 106),Z1447,Z1447⟩,⟨Z2345,(R (R Z5689 u106 106) u112 112),Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7153 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4360,Z671,Z671⟩,⟨Z1786,(R Z5131 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2575 113),(R Z5853 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u1 Z42 1)⟩,⟨Z1023,(R Z4740 u76 76),Z1023,Z1023⟩,⟨Z2040,(R (R Z5267 u20 20) u84 84),Z2040,Z2040⟩,⟨(R u49 Z2917 49),(R Z6579 u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3884,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1310 u18 18),(R Z4888 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2240 u99 99),Z5541,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 Z3125 63),(R Z7004 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4196 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1499,(R (R Z5019 u76 76) u124 124),Z1499,Z1499⟩,⟨Z2384,(R Z5730 u124 124),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,Z4458,Z710,Z710⟩,⟨Z1829,(R Z5168 u112 112),Z1829,Z1829⟩,⟨Z2658,Z5991,Z2658,Z2658⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7743,(R u65 Z116 65)⟩,⟨(R Z1150 u24 24),(R Z4764 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2102,(R (R (R Z5295 u20 20) u84 84) u106 106),Z2102,Z2102⟩,⟨Z2965,(R Z6741 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4020,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z4918 u76 76),Z1366,Z1366⟩,⟨Z2257,Z5580,Z2257,Z2257⟩,⟨(R u127 Z3166 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,(R (R Z4216 u20 20) u84 84),Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5054 u76 76) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,(R (R Z5770 u106 106) u112 112),Z2479,Z2479⟩,⟨Z3324,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),Z4512,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5210 u20 20) u84 84),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u49 Z2706 49),(R Z6135 u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7587 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3814,(R (R Z7776 u99 99) u104 104),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2139,(R (R Z5311 u20 20) u84 84),Z2139,Z2139⟩,⟨(R Z3013 u124 124),(R Z6829 u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4078 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1397,(R Z4952 u76 76),Z1397,Z1397⟩,⟨Z2313,(R Z5628 u112 112),Z2313,Z2313⟩,⟨(R Z3224 u118 118),(R Z7123 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4242 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z5824 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R Z4650 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1907 102),(R (R (R Z5231 u20 20) u84 84) u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6203 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3633,Z7649,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7684,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4714 u112 112) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R (R (R Z5254 u20 20) u84 84) u112 112),Z2002,Z2002⟩,⟨Z2870,(R Z6467 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z244,Z3866,(R Z7826 u104 104),Z244⟩,⟨Z1287,(R Z4857 u124 124),Z1287,Z1287⟩,⟨Z2162,Z5518,Z2162,Z2162⟩,⟨Z3080,(R (R (R Z6906 u18 18) u82 82) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,⟨Z1465,(R (R Z5000 u76 76) u124 124),Z1465,Z1465⟩,⟨Z2351,(R Z5698 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z7158,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R Z4406 u112 112),Z688,Z688⟩,⟨Z1791,Z5137,Z1791,Z1791⟩,⟨(R u49 Z2597 49),(R Z5860 u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R (R Z7283 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R Z7724 u94 94),(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),(R (R Z4747 u76 76) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,(R (R (R Z5273 u20 20) u84 84) u112 112),Z2050,Z2050⟩,⟨(R u49 Z2930 49),(R (R Z6595 u99 99) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3950,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1330,Z4895,Z1330,Z1330⟩,⟨Z2245,Z5548,Z2245,Z2245⟩,⟨(R u63 Z3137 63),(R Z7018 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4201 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1506,(R Z5033 u76 76),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5736 u106 106) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7194 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z719,Z4482,Z719,Z719⟩,⟨Z1833,(R (R Z5176 u106 106) u124 124),Z1833,Z1833⟩,⟨(R Z2671 u20 20),Z6015,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3542,Z7426,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3765,(R Z7749 u104 104),(R Z139 u99 99)⟩,⟨(R u88 Z1158 88),(R (R Z4769 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R (R (R Z5299 u20 20) u84 84) u112 112),Z2108,Z2108⟩,⟨Z2978,(R (R (R Z6755 u18 18) u82 82) u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),(R Z4034 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1375,Z1375⟩,⟨Z2261,Z5595,Z2261,Z2261⟩,⟨Z3186,Z7095,Z3186,Z3186⟩⟩,⟨⟨Z574,(R (R (R Z4227 u20 20) u84 84) u106 106),Z574,Z574⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5060 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),Z5776,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3328,(R (R Z7235 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4542,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,(R (R Z5217 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R (R Z6174 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,(R Z7635 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z194,Z3826,(R Z7786 u99 99),Z194⟩,⟨Z1235,Z4816,Z1235,Z1235⟩,⟨Z2143,(R Z5427 u112 112),Z2143,Z2143⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6839 u99 99),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4104 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z4966 u76 76),Z1404,Z1404⟩,⟨Z2319,Z5640,Z2319,Z2319⟩,⟨(R (R Z3228 u94 94) u118 118),Z7131,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,Z5104,Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R Z5832 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R (R Z7254 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4658 u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1957 102),(R (R Z5235 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),(R (R Z6210 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R Z7655 u99 99),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7669 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R Z4672 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5242 u20 20) u84 84),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R (R Z6219 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,Z7803,(R u1 Z206 1)⟩,⟨Z1262,Z4827,Z1262,Z1262⟩,⟨Z2148,(R Z5447 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3025 63),(R Z6851 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4120 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1415 u20 20),(R Z4973 u76 76),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2330,(R Z5652 u124 124),Z2330,Z2330⟩,⟨(R u63 Z3235 63),(R (R Z7143 u99 99) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4252 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),Z5112,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R (R Z7262 u18 18) u82 82) u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7696 u94 94),(R u65 Z32 65)⟩,⟨Z961,(R Z4724 u124 124),Z961,Z961⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R Z5260 u20 20) u84 84),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R Z2884 u24 24),(R Z6535 u99 99),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3876,(R (R Z7832 u104 104) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1294,Z4867,Z1294,Z1294⟩,⟨Z2214,Z5531,Z2214,Z2214⟩,⟨Z3092,(R (R (R Z6915 u18 18) u82 82) u118 118),Z3092,Z3092⟩⟩,⟨⟨Z484,Z4172,Z484,Z484⟩,⟨Z1491,(R (R Z5010 u76 76) u124 124),Z1491,Z1491⟩,⟨Z2360,Z5709,Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z7166,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z693,Z4426,Z693,Z693⟩,⟨Z1822,(R Z5146 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2622 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7735 u99 99),Z88⟩,⟨(R u86 Z1059 86),Z4754,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,(R (R Z5286 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6670,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R (R Z3982 u20 20) u84 84),Z300,Z300⟩,⟨(R (R Z1340 u82 82) u94 94),Z4902,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2250,Z5565,Z2250,Z2250⟩,⟨(R u127 Z3152 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4206 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z5044 u76 76),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5752 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4496,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1844,(R Z5187 u112 112),Z1844,Z1844⟩,⟨(R Z2696 u84 84),Z6063,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3561,(R Z7432 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z163,Z3793,Z7755,Z163⟩,⟨Z1168,(R (R Z4774 u20 20) u84 84),Z1168,Z1168⟩,⟨(R Z2130 u106 106),(R (R Z5304 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2988,(R Z6818 u94 94),Z2988,Z2988⟩⟩,⟨⟨Z366,(R Z4052 u76 76),Z366,Z366⟩,⟨Z1388,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1388,Z1388⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z5604 u112 112),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨Z3197,Z7112,Z3197,Z3197⟩⟩,⟨⟨Z585,(R (R Z4232 u20 20) u84 84),Z585,Z585⟩,⟨(R u88 Z1649 88),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2526 113),(R (R Z5784 u112 112) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R Z4584 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R (R Z5222 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2755,Z2755⟩,⟨Z3615,(R (R Z7641 u94 94) u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7677,(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4684,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1977,(R (R Z5246 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R Z7810 u118 118),(R u65 Z225 65)⟩,⟨Z1268,(R Z4842 u106 106),Z1268,Z1268⟩,⟨Z2152,(R Z5471 u124 124),Z2152,Z2152⟩,⟨(R u127 Z3056 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4124 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z4978 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2342,Z5660,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7147,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4348,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z5125 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7707 u94 94),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2037,(R (R (R Z5264 u20 20) u84 84) u112 112),Z2037,Z2037⟩,⟨(R (R Z2906 u104 104) u118 118),Z6559,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3881,Z7845,(R u102 Z277 102)⟩,⟨Z1301,(R Z4884 u106 106),Z1301,Z1301⟩,⟨(R Z2236 u99 99),(R Z5538 u112 112),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3096,Z6978,Z3096,Z3096⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4186,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5015 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2369 u38 38),Z5716,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),(R (R (R Z7179 u18 18) u82 82) u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,Z4452,Z704,Z704⟩,⟨Z1826,(R Z5153 u112 112),Z1826,Z1826⟩,⟨(R Z2645 u99 99),Z5939,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3517,Z7339,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R Z7740 u99 99),(R u1 Z100 1)⟩,⟨Z1129,Z4760,Z1129,Z1129⟩,⟨Z2095,(R (R Z5291 u20 20) u84 84),Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R Z6695 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z4910 u76 76),Z1356,Z1356⟩,⟨Z2254,(R Z5571 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3163 127),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4210 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5051 u76 76) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2476,Z5767,Z2476,Z2476⟩,⟨Z3319,(R (R Z7228 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1864,(R Z5192 u124 124),Z1864,Z1864⟩,⟨Z2700,(R Z6095 u118 118),Z2700,Z2700⟩,⟨Z3578,(R Z7567 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z180,Z3810,Z7762,Z180⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4779 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2135,(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124),Z2135,Z2135⟩,⟨Z2998,Z6824,Z2998,Z2998⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1393,Z1393⟩,⟨Z2295,(R Z5613 u112 112),Z2295,Z2295⟩,⟨Z3201,(R Z7116 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z590,(R (R (R Z4238 u20 20) u84 84) u112 112),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5070 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z754 79),(R Z4636 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),(R (R Z5227 u20 20) u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6198 u18 18) u82 82) u99 99),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3619,Z7646,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7681,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4700,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1989,Z1989⟩,⟨Z2855,Z6302,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z7823 u104 104),(R u65 Z237 65)⟩,⟨Z1283,(R Z4852 u106 106),Z1283,Z1283⟩,⟨Z2156,Z5510,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6894 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z4988 u76 76),Z1452,Z1452⟩,⟨Z2347,(R Z5690 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7154 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z677,Z4368,Z677,Z677⟩,⟨Z1787,(R Z5134 u112 112),Z1787,Z1787⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5857 u112 112),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3456,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R (R Z7717 u94 94) u104 104),(R u1 Z44 1)⟩,⟨Z1038,(R Z4741 u76 76),Z1038,Z1038⟩,⟨Z2047,(R (R Z5269 u20 20) u84 84),Z2047,Z2047⟩,⟨(R u49 Z2920 49),(R Z6583 u99 99),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3885,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1317,(R Z4890 u112 112),Z1317,Z1317⟩,⟨(R Z2241 u99 99),Z5543,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3127 63),Z7010,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4197 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1501,(R Z5020 u76 76),Z1501,Z1501⟩,⟨(R u102 Z2394 102),Z5731,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4460,Z712,Z712⟩,⟨Z1830,Z5169,Z1830,Z1830⟩,⟨Z2664,(R Z5995 u99 99),Z2664,Z2664⟩,⟨Z3536,(R Z7390 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7744,(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z4765,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),Z2104,Z2104⟩,⟨Z2966,(R (R Z6752 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),(R Z4024 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z4919 u76 76) u124 124),Z1369,Z1369⟩,⟨Z2258,(R Z5581 u112 112),Z2258,Z2258⟩,⟨Z3175,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z568,(R (R Z4222 u20 20) u84 84),Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5056 u76 76) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z5772 u106 106) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R (R Z7232 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z737 15),(R Z4526 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5211 u20 20) u84 84),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u49 Z2707 49),Z6147,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7612 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3816,(R (R Z7777 u99 99) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4783 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2140,(R (R (R Z5312 u20 20) u84 84) u124 124),Z2140,Z2140⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6830 u94 94) u99 99),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4084 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,(R Z4953 u76 76),Z1398,Z1398⟩,⟨Z2316,Z5629,Z2316,Z2316⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7127 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4243 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5092,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z5825,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R (R (R Z7248 u18 18) u82 82) u99 99),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R Z4652 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5232 u20 20) u84 84),Z1911,Z1911⟩,⟨Z2806,(R (R (R Z6205 u18 18) u82 82) u104 104),Z2806,Z2806⟩,⟨Z3635,(R Z7650 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R Z7685 u118 118),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4716 u112 112) u124 124),Z917,Z917⟩,⟨Z2019,(R (R Z5255 u20 20) u84 84),Z2019,Z2019⟩,⟨Z2871,(R Z6486 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z247,Z3868,(R (R Z7828 u104 104) u118 118),Z247⟩,⟨Z1288,Z4858,Z1288,Z1288⟩,⟨Z2189,(R Z5519 u124 124),Z2189,Z2189⟩,⟨Z3085,(R (R Z6907 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z475,(R Z4162 u106 106),Z475,Z475⟩,⟨Z1470,(R Z5001 u76 76),Z1470,Z1470⟩,⟨Z2352,(R Z5700 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4408 u112 112),Z689,Z689⟩,⟨Z1818,Z5138,Z1818,Z1818⟩,⟨(R u49 Z2598 49),(R Z5862 u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R Z7284 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R (R Z7725 u94 94) u118 118),(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),(R Z4748 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2051 u38 38),(R (R Z5274 u20 20) u84 84),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6623 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3954,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4897,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2246,Z5550,Z2246,Z2246⟩,⟨(R u63 Z3138 63),Z7027,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4202 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4484,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1834,(R Z5177 u106 106),Z1834,Z1834⟩,⟨Z2679,(R Z6023 u118 118),Z2679,Z2679⟩,⟨Z3543,(R Z7427 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7751 u104 104),Z141⟩,⟨(R u88 Z1159 88),(R (R Z4770 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,(R (R Z5300 u20 20) u84 84),Z2121,Z2121⟩,⟨Z2979,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z349,(R Z4036 u112 112),Z349,Z349⟩,⟨Z1376,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1376,Z1376⟩,⟨Z2262,(R Z5596 u124 124),Z2262,Z2262⟩,⟨Z3192,(R Z7096 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z576,(R (R (R Z4228 u20 20) u84 84) u106 106),Z576,Z576⟩,⟨Z1606,(R (R Z5061 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R Z5777 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R Z4546 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2743 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3603,(R (R Z7636 u94 94) u104 104),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R Z7788 u99 99),(R u1 Z195 1)⟩,⟨Z1236,Z4818,Z1236,Z1236⟩,⟨Z2144,Z5431,Z2144,Z2144⟩,⟨Z3018,(R Z6841 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4108 u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R Z4967 u76 76),Z1406,Z1406⟩,⟨Z2326,(R Z5643 u112 112),Z2326,Z2326⟩,⟨(R (R Z3229 u94 94) u118 118),Z7132,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4248 u20 20) u84 84) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u38 38),Z5105,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2538 113),(R (R Z5833 u112 112) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4660 u106 106) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1959 102),(R (R Z5236 u20 20) u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),(R (R Z6211 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R Z7656 u99 99),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3660,(R Z7670 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R Z5243 u20 20) u84 84) u112 112),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z6222 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3845,Z7804,(R u1 Z211 1)⟩,⟨Z1264,(R Z4834 u112 112),Z1264,Z1264⟩,⟨Z2149,(R Z5452 u124 124),Z2149,Z2149⟩,⟨(R u63 Z3030 63),(R Z6853 u99 99),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4121 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,(R (R Z4975 u76 76) u112 112),Z1421,Z1421⟩,⟨Z2338,Z5653,Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z7144 u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1750 102),Z5114,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2544 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R (R (R (R Z7263 u18 18) u82 82) u99 99) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R (R (R Z7698 u94 94) u99 99) u104 104),(R u65 Z34 65)⟩,⟨Z963,Z4728,Z963,Z963⟩,⟨(R Z2029 u99 99),(R (R (R Z5261 u20 20) u84 84) u106 106),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2885 u24 24),Z6547,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3878,Z7833,(R (R Z272 u22 22) u38 38)⟩,⟨Z1295,(R Z4876 u106 106),Z1295,Z1295⟩,⟨Z2218,Z5532,Z2218,Z2218⟩,⟨Z3093,Z6927,Z3093,Z3093⟩⟩,⟨⟨Z491,(R Z4174 u112 112),Z491,Z491⟩,⟨Z1492,(R Z5011 u76 76),Z1492,Z1492⟩,⟨Z2361,(R Z5713 u112 112),Z2361,Z2361⟩,⟨(R u127 Z3261 127),Z7169,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,Z4440,Z694,Z694⟩,⟨Z1823,Z5147,Z1823,Z1823⟩,⟨(R u113 Z2624 113),(R Z5870 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3501,Z7295,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R Z7736 u99 99),(R u1 Z90 1)⟩,⟨Z1075,Z4756,Z1075,Z1075⟩,⟨Z2084,(R (R (R Z5288 u20 20) u84 84) u112 112),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6675,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z4903 u124 124),Z1341,Z1341⟩,⟨Z2251,(R Z5567 u106 106),Z2251,Z2251⟩,⟨(R u127 Z3153 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4207 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R (R Z5045 u76 76) u124 124),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5762,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7222 u18 18) u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4498 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1858,(R (R Z5188 u112 112) u124 124),Z1858,Z1858⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6067 u99 99),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3563,Z7448,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,Z7758,(R Z164 u20 20)⟩,⟨Z1181,(R (R Z4776 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R (R (R Z5305 u20 20) u84 84) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2989,Z6819,Z2989,Z2989⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1389,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5606 u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3198,Z7113,Z3198,Z3198⟩⟩,⟨⟨Z587,(R (R Z4234 u20 20) u84 84),Z587,Z587⟩,⟨(R u88 Z1650 88),(R (R Z5067 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2527 113),(R Z5785 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z4624 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R (R Z5223 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2764,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2764,Z2764⟩,⟨Z3616,(R Z7642 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7678,(R u65 Z20 65)⟩,⟨Z811,Z4692,Z811,Z811⟩,⟨Z1978,(R (R Z5247 u20 20) u84 84),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z6230 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7814,(R u65 Z226 65)⟩,⟨Z1274,Z4848,Z1274,Z1274⟩,⟨Z2153,(R Z5499 u112 112),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6868 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4979 u76 76),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2343,(R Z5661 u124 124),Z2343,Z2343⟩,⟨(R u63 Z3242 63),Z7151,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4352,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,Z5127,Z1782,Z1782⟩,⟨(R u113 Z2569 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R Z7713 u94 94) u104 104),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z4737 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2038,(R (R Z5265 u20 20) u84 84),Z2038,Z2038⟩,⟨Z2912,(R Z6563 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z281 86),Z3882,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1304,(R (R Z4885 u106 106) u112 112),Z1304,Z1304⟩,⟨(R Z2237 u99 99),Z5539,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3097,(R (R Z6985 u94 94) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4188,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),(R (R Z5017 u76 76) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2382 102),(R Z5728 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R Z4454 u112 112),Z706,Z706⟩,⟨Z1827,Z5154,Z1827,Z1827⟩,⟨Z2647,(R (R Z5963 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3519,(R Z7341 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7741 u104 104),(R u1 Z104 1)⟩,⟨Z1141,(R Z4761 u106 106),Z1141,Z1141⟩,⟨Z2096,(R (R (R Z5292 u20 20) u84 84) u106 106),Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,(R Z4911 u76 76),Z1362,Z1362⟩,⟨Z2255,(R Z5573 u112 112),Z2255,Z2255⟩,⟨(R u127 Z3164 127),(R (R Z7048 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4211 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,(R Z5768 u106 106),Z2477,Z2477⟩,⟨Z3320,(R (R (R Z7229 u18 18) u82 82) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z733 15),(R Z4506 u124 124),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5208 u20 20) u84 84),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u49 Z2701 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3579,Z7568,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3811,Z7765,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1217 88),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2137,(R (R (R Z5309 u20 20) u84 84) u112 112),Z2137,Z2137⟩,⟨Z3009,Z6826,Z3009,Z3009⟩⟩,⟨⟨(R Z379 u24 24),(R Z4064 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1394,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z1394,Z1394⟩,⟨Z2300,Z5614,Z2300,Z2300⟩,⟨Z3209,Z7117,Z3209,Z3209⟩⟩,⟨⟨Z591,(R (R (R Z4239 u20 20) u84 84) u112 112),Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z5820 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4640,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6199 u18 18) u82 82) u99 99),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3620,Z7647,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,Z7682,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R (R Z5252 u20 20) u84 84),Z1990,Z1990⟩,⟨Z2859,(R Z6343 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R Z7824 u104 104),(R u65 Z238 65)⟩,⟨Z1285,(R Z4855 u112 112),Z1285,Z1285⟩,⟨Z2157,Z5511,Z2157,Z2157⟩,⟨(R Z3068 u124 124),Z6896,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨Z1455,(R (R Z4989 u76 76) u124 124),Z1455,Z1455⟩,⟨Z2348,(R Z5692 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z679,(R Z4394 u106 106),Z679,Z679⟩,⟨Z1788,Z5135,Z1788,Z1788⟩,⟨Z2594,(R (R Z5858 u112 112) u124 124),Z2594,Z2594⟩,⟨Z3458,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R Z7722 u94 94),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R Z4743 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2048,(R (R (R Z5270 u20 20) u84 84) u106 106),Z2048,Z2048⟩,⟨(R u49 Z2921 49),(R Z6587 u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3886,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1318,Z4893,Z1318,Z1318⟩,⟨Z2242,(R Z5544 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3128 63),Z7011,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R Z4199 u20 20) u84 84),Z512,Z512⟩,⟨Z1503,(R (R Z5029 u76 76) u106 106),Z1503,Z1503⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z5734 u106 106) u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3270 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,Z4468,Z715,Z715⟩,⟨Z1831,(R (R Z5174 u106 106) u112 112),Z1831,Z1831⟩,⟨Z2668,Z6007,Z2668,Z2668⟩,⟨Z3539,(R Z7423 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7747,(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z4766 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R (R (R Z5297 u20 20) u84 84) u106 106),Z2105,Z2105⟩,⟨Z2968,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1370,Z1370⟩,⟨Z2259,(R Z5583 u112 112),Z2259,Z2259⟩,⟨Z3177,(R (R Z7052 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z569,(R (R Z4224 u20 20) u84 84),Z569,Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5058 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z5773 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7233 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4530,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1870 u104 104),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2719 49),Z6159,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7633 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3817,(R (R Z7779 u99 99) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1228 88),Z4813,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2141,Z5418,Z2141,Z2141⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6832 u94 94) u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4092 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1400,(R (R Z4962 u76 76) u112 112),Z1400,Z1400⟩,⟨Z2317,(R (R Z5634 u106 106) u112 112),Z2317,Z2317⟩,⟨(R Z3226 u94 94),(R Z7128 u99 99),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5098 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z5827,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z761 15),(R Z4654 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,(R Z7687 u118 118),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4718 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R (R Z5256 u20 20) u84 84) u124 124),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2881 u24 24),(R Z6495 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z249,Z3873,(R Z7829 u104 104),Z249⟩,⟨Z1289,(R Z4861 u106 106),Z1289,Z1289⟩,⟨Z2191,Z5520,Z2191,Z2191⟩,⟨Z3086,(R (R (R Z6910 u18 18) u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z478,(R Z4164 u106 106),Z478,Z478⟩,⟨Z1471,(R (R Z5005 u76 76) u106 106),Z1471,Z1471⟩,⟨Z2354,(R (R Z5703 u112 112) u124 124),Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z7162,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,Z4410,Z690,Z690⟩,⟨Z1819,(R Z5141 u106 106),Z1819,Z1819⟩,⟨(R u49 Z2609 49),(R Z5863 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7726 u94 94),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R (R Z4749 u76 76) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2052 u38 38),(R (R (R Z5275 u20 20) u84 84) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2940 113),Z6655,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3976 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4899 u112 112) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2247,(R Z5559 u106 106),Z2247,Z2247⟩,⟨(R u63 Z3139 63),Z7028,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4203 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R (R Z5039 u76 76) u106 106),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5747 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4488 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1835,(R Z5179 u112 112),Z1835,Z1835⟩,⟨Z2685,Z6031,Z2685,Z2685⟩,⟨Z3553,Z7429,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3769,(R (R Z7752 u104 104) u118 118),Z146⟩,⟨(R u88 Z1161 88),(R (R Z4771 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2122,(R (R (R Z5301 u20 20) u84 84) u124 124),Z2122,Z2122⟩,⟨Z2981,(R (R Z6759 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,⟨Z1377,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1377,Z1377⟩,⟨Z2263,Z5597,Z2263,Z2263⟩,⟨Z3194,(R Z7107 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z579,(R (R Z4229 u20 20) u84 84),Z579,Z579⟩,⟨Z1629,(R (R Z5062 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u49 Z2522 49),(R Z5779 u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R (R Z7237 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4550,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R (R Z5219 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z6185 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3604,(R Z7638 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R (R Z7789 u99 99) u118 118),(R u1 Z199 1)⟩,⟨Z1254,(R Z4819 u106 106),Z1254,Z1254⟩,⟨Z2145,(R Z5439 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z6843,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,(R Z4968 u76 76),Z1407,Z1407⟩,⟨Z2327,(R Z5647 u112 112),Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7133,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4249 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1734 u38 38),Z5107,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2540 113),(R Z5834 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,(R (R Z7256 u18 18) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z765 15),(R Z4664 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1968 102),(R (R Z5239 u20 20) u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2824 63),(R (R Z6214 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3644,(R Z7657 u99 99),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7673,(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4678 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5244 u20 20) u84 84),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2841 127),(R (R Z6223 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,Z7807,(R u1 Z213 1)⟩,⟨Z1265,(R Z4836 u124 124),Z1265,Z1265⟩,⟨Z2150,Z5468,Z2150,Z2150⟩,⟨(R u63 Z3031 63),(R Z6864 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4122 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4976 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2339,(R Z5656 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R Z7145 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4340,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1751 102),Z5115,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2546 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7700 u94 94) u99 99),Z35⟩,⟨(R Z964 u84 84),(R Z4732 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2035,(R (R Z5262 u20 20) u84 84),Z2035,Z2035⟩,⟨(R u88 Z2892 88),Z6551,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3879,Z7836,(R (R Z273 u22 22) u38 38)⟩,⟨Z1298,(R Z4881 u124 124),Z1298,Z1298⟩,⟨Z2219,Z5534,Z2219,Z2219⟩,⟨Z3094,(R Z6971 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z502,(R Z4176 u112 112),Z502,Z502⟩,⟨Z1493,(R Z5013 u76 76),Z1493,Z1493⟩,⟨Z2364,Z5714,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,(R Z4444 u106 106),Z695,Z695⟩,⟨Z1824,Z5149,Z1824,Z1824⟩,⟨(R u113 Z2633 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,(R Z7332 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R Z7737 u99 99),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4757,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2089,(R (R Z5289 u20 20) u84 84),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6679,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1343,Z1343⟩,⟨Z2252,(R (R Z5568 u106 106) u112 112),Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4208 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1525 u22 22),(R Z5046 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2465,(R Z5764 u112 112),Z2465,Z2465⟩,⟨Z3317,(R (R Z7226 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4500 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1859,(R Z5189 u112 112),Z1859,Z1859⟩,⟨(R (R Z2698 u84 84) u124 124),Z6079,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3572,Z7463,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3797,Z7759,(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5306 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2990,(R Z6820 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1390,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1390,Z1390⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z5607,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3199,Z7114,Z3199,Z3199⟩⟩,⟨⟨Z588,(R (R Z4236 u20 20) u84 84),Z588,Z588⟩,⟨(R Z1655 u94 94),(R (R Z5068 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5786 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),(R (R Z5224 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),(R (R Z6194 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,(R Z7643 u99 99),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7679,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4694 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1983,(R (R Z5248 u20 20) u84 84),Z1983,Z1983⟩,⟨(R u127 Z2850 127),(R (R Z6231 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R Z7818 u104 104),(R u65 Z227 65)⟩,⟨Z1280,Z4849,Z1280,Z1280⟩,⟨Z2154,(R (R Z5504 u112 112) u124 124),Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6875,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z4980 u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2344,Z5671,Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z7152 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4356 u112 112),Z669,Z669⟩,⟨Z1783,Z5128,Z1783,Z1783⟩,⟨(R u113 Z2570 113),(R (R Z5852 u106 106) u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R (R Z7714 u94 94) u104 104),(R u1 Z40 1)⟩,⟨Z969,(R Z4738 u76 76),Z969,Z969⟩,⟨Z2039,(R (R (R Z5266 u20 20) u84 84) u124 124),Z2039,Z2039⟩,⟨(R u49 Z2914 49),(R Z6571 u99 99),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3883,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1307,(R Z4886 u106 106),Z1307,Z1307⟩,⟨Z2238,(R Z5540 u124 124),Z2238,Z2238⟩,⟨Z3124,(R Z6987 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4194 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),(R Z5018 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2383 102),Z5729,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),(R (R Z7183 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R Z4456 u112 112),Z708,Z708⟩,⟨Z1828,Z5156,Z1828,Z1828⟩,⟨Z2652,Z5982,Z2652,Z2652⟩,⟨Z3521,Z7357,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7742,(R u65 Z115 65)⟩,⟨Z1142,Z4763,Z1142,Z1142⟩,⟨Z2099,(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),Z2099,Z2099⟩,⟨Z2961,(R (R Z6731 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4018,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R (R Z4917 u76 76) u112 112),Z1364,Z1364⟩,⟨Z2256,(R Z5577 u112 112),Z2256,Z2256⟩,⟨(R u127 Z3165 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4212 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5053 u76 76) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R Z5769 u106 106),Z2478,Z2478⟩,⟨Z3321,(R (R Z7230 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),Z4510,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5209 u20 20) u84 84),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u49 Z2705 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3587,Z7577,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3813,(R Z7770 u99 99),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4781 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2138,(R (R (R Z5310 u20 20) u84 84) u124 124),Z2138,Z2138⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6827 u118 118),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4072 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1395,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1395,Z1395⟩,⟨Z2312,(R Z5615 u124 124),Z2312,Z2312⟩,⟨Z3215,(R (R Z7121 u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z618,(R (R Z4241 u20 20) u84 84),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5072 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z5821 u106 106) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨(R u102 Z1906 102),(R (R Z5230 u20 20) u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6202 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3632,Z7648,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7683 u118 118),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4712 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,(R (R Z5253 u20 20) u84 84),Z2001,Z2001⟩,⟨Z2860,Z6462,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R (R Z7825 u104 104) u118 118),(R u65 Z239 65)⟩,⟨Z1286,Z4856,Z1286,Z1286⟩,⟨Z2159,(R Z5517 u112 112),Z2159,Z2159⟩,⟨Z3073,(R (R Z6905 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,⟨Z1464,(R Z4991 u76 76),Z1464,Z1464⟩,⟨Z2349,(R Z5694 u112 112),Z2349,Z2349⟩,⟨(R u127 Z3252 127),(R Z7157 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z683,(R Z4396 u106 106),Z683,Z683⟩,⟨Z1789,(R Z5136 u124 124),Z1789,Z1789⟩,⟨(R u49 Z2596 49),(R Z5859 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R (R Z7278 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R Z7723 u94 94),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R (R Z4744 u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2049,(R (R Z5271 u20 20) u84 84),Z2049,Z2049⟩,⟨(R u49 Z2927 49),(R Z6591 u99 99),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z3907 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1324,(R Z4894 u112 112),Z1324,Z1324⟩,⟨Z2243,(R Z5547 u112 112),Z2243,Z2243⟩,⟨(R u63 Z3136 63),(R Z7017 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4200 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1504,(R (R Z5032 u76 76) u112 112),Z1504,Z1504⟩,⟨Z2401,(R Z5735 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4470,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1832,(R Z5175 u106 106),Z1832,Z1832⟩,⟨(R Z2670 u20 20),Z6011,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3540,Z7424,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R Z7748 u104 104),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),Z4767,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,(R (R Z5298 u20 20) u84 84),Z2107,Z2107⟩,⟨Z2977,(R (R Z6754 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z4032,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1371,Z1371⟩,⟨Z2260,Z5587,Z2260,Z2260⟩,⟨Z3182,(R Z7066 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z573,(R (R (R Z4225 u20 20) u84 84) u106 106),Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5059 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z5775 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R (R Z7234 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z4538 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z5216 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R (R Z7634 u94 94) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3823,(R (R Z7781 u99 99) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4815,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2142,Z5421,Z2142,Z2142⟩,⟨(R Z3016 u106 106),(R Z6834 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z406,(R (R Z4096 u76 76) u106 106),Z406,Z406⟩,⟨Z1401,(R (R Z4964 u76 76) u124 124),Z1401,Z1401⟩,⟨Z2318,(R (R Z5636 u106 106) u124 124),Z2318,Z2318⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7130 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5103,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R Z5828 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R (R Z7252 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R Z4656 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),(R (R Z5234 u20 20) u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2811 63),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3639,(R (R Z7653 u99 99) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3696,(R (R Z7688 u94 94) u99 99),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z4720 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2025 u99 99) u104 104),(R (R Z5257 u20 20) u84 84),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R Z2882 u24 24),(R Z6511 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z258,Z3874,(R (R Z7830 u104 104) u118 118),Z258⟩,⟨Z1291,(R Z4864 u112 112),Z1291,Z1291⟩,⟨Z2203,Z5522,Z2203,Z2203⟩,⟨Z3087,(R (R Z6912 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z480,Z4168,Z480,Z480⟩,⟨Z1473,(R (R Z5008 u76 76) u112 112),Z1473,Z1473⟩,⟨Z2355,(R Z5704 u112 112),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7163,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4420,Z691,Z691⟩,⟨Z1820,(R Z5144 u112 112),Z1820,Z1820⟩,⟨(R u49 Z2610 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7731 u94 94),(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),(R Z4750 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2053 u38 38),(R (R Z5276 u20 20) u84 84),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2943 113),Z6663,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3978,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1338 u82 82),(R Z4900 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2248,(R Z5562 u112 112),Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R Z7029 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4204 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5748 u112 112) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4492,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1836,(R Z5183 u112 112),Z1836,Z1836⟩,⟨(R Z2694 u124 124),(R (R Z6034 u18 18) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3557,Z7430,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R Z7753 u104 104),Z152⟩,⟨(R u88 Z1162 88),(R (R Z4772 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2125,(R (R Z5302 u20 20) u84 84),Z2125,Z2125⟩,⟨Z2984,(R (R Z6760 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z354,Z4040,Z354,Z354⟩,⟨Z1381,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1381,Z1381⟩,⟨Z2266,Z5598,Z2266,Z2266⟩,⟨Z3195,Z7108,Z3195,Z3195⟩⟩,⟨⟨Z580,(R (R Z4230 u20 20) u84 84),Z580,Z580⟩,⟨(R Z1630 u24 24),(R (R Z5063 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),Z5782,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R Z4574 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5220 u20 20) u84 84) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7639 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3831,(R Z7797 u104 104),(R u1 Z200 1)⟩,⟨Z1259,(R Z4822 u112 112),Z1259,Z1259⟩,⟨Z2146,(R Z5441 u124 124),Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6845,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4112 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1410,(R Z4969 u76 76),Z1410,Z1410⟩,⟨Z2328,(R (R Z5648 u112 112) u124 124),Z2328,Z2328⟩,⟨(R u63 Z3233 63),Z7136,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4250 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u38 38),Z5110,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2541,(R Z5835 u124 124),Z2541,Z2541⟩,⟨Z3417,(R (R (R (R Z7258 u18 18) u82 82) u99 99) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4666 u106 106) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z6216 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7662,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28990 ok28990)
