import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14631329882) (lf 57349) (lf 57349)) (node (lf 4093992973) (lf 1008901980485746734) (lf 4093992973) (lf 4093992973)) (node (lf 48933972369477) (lf 8560262104693537964044) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 8560280149878373056580) (lf 16577781943) (lf 16577781943))) (node (node (lf 9740205143286557491204) (lf 95667175669776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702322573477) (lf 1008916274136907848) (lf 134702322573477) (lf 134702322573477)) (node (lf 136354476007638) (lf 91270471270436) (lf 136354476007638) (lf 136354476007638)) (lf 3187075)) (node (node (lf 88520417976457) (lf 102260219002904) (lf 88520417976457) (lf 88520417976457)) (node (lf 1613893) (lf 8560054936911655288840) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 129753513033766) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 1319067) (lf 131953610063926) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 7305649320498383061004) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 127556637229126) (lf 7449731119) (lf 7449731119)) (lf 3342709))) (node (node (node (lf 1597575) (lf 900827139937992756) (lf 1597575) (lf 1597575)) (node (lf 11745452175) (lf 1080962874132299828) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 8117306064141126238228) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521933528) (lf 120959835799626) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9597722763) (lf 7379508356586416799760) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 1117005965339295822) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 103365099356196) (lf 120410684874907) (lf 120410684874907)) (lf 3375377)) (node (node (lf 14161191059) (lf 112155823800344) (lf 14161191059) (lf 14161191059)) (node (lf 118211393167559) (lf 8560136001704948105224) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 107763548586026) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 15101075617) (lf 117660629778496) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710733) (lf 7305676342096147333132) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723048) (lf 120960775323736) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 107212047581200))) (node (node (node (lf 4630683653) (lf 927851487487967304) (lf 4630683653) (lf 4630683653)) (node (lf 131954281660560) (lf 9150666026733141884986) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108004270019068102) (lf 129752305074196) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846119099) (lf 129757136912476) (lf 16846119099) (lf 16846119099))) (node (node (lf 112709673787531) (lf 8265105194513416765456) (lf 112709673787531) (lf 112709673787531)) (node (lf 138001260109995) (lf 9150666044325327929434) (lf 138001260109995) (lf 138001260109995)) (node (lf 123160135155916) (lf 7748515306650433257508) (lf 123160135155916) (lf 123160135155916)) (lf 3522847)) (node (node (lf 12080816260) (lf 1080987063388209176) (lf 12080816260) (lf 12080816260)) (node (lf 40136939708425) (lf 8560199052099731406856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 107764085456946) (lf 16175145161) (lf 16175145161)) (lf 3490135)) (node (node (lf 10847144907794593103878) (lf 123158993305676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 129751768203276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 115461338054716) (lf 16443662515) (lf 16443662515)) (lf 107214866432024))) (node (node (node (lf 4764852231) (lf 136350381572180) (lf 4764852231) (lf 4764852231)) (node (lf 8929061901273685835922) (lf 1008911876090396736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332425) (lf 127553281785876) (lf 53332287332425) (lf 53332287332425)) (node (lf 1056887) (lf 9003056064037875679324) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 14630469656) (lf 11745222795) (lf 11745222795)) (node (lf 1581121) (lf 7969660047360073564168) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8707809048879858073636) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 10330573011789929414664) (lf 102266661453876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 118759872987196) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 7969885229540465754124) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641320629) (lf 8707773037675025088580) (lf 136905641320629) (lf 136905641320629)) (lf 13087752250)))) (node (node (node (node (lf 548869) (lf 15033983072) (lf 548869) (lf 548869)) (node (lf 7315365925) (lf 819754093865517108) (lf 7315365925) (lf 7315365925)) (node (lf 64327672045651) (lf 8707908114877520871436) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393833) (lf 9003056050843736145988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13490004103) (lf 105562780467216) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460757) (lf 9150548940839411433544) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 7453250307880231714852) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 720655664502898824) (lf 963875879145439256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97926681115943859833552900) (lf 8560090965708674318344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 107763548586026) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1269903) (lf 112162668904506) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 7969732107153134878732) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 118760812511306) (lf 16040943823) (lf 16040943823)) (lf 3449251))) (node (node (node (lf 1335443) (lf 107214598209590) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 8265006136212335362102) (lf 16040452239) (lf 16040452239)) (node (lf 65426915254343) (lf 93468420816916) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905574121688) (lf 8707836091368343273546) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11476787339) (lf 8855247882485865283600) (lf 11476787339) (lf 11476787339)) (node (lf 135252212596902) (lf 1008923970718318676) (lf 135252212596902) (lf 135252212596902)) (node (lf 1126020867820175514) (lf 115459727441956) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3178773)) (node (node (lf 14161240211) (lf 113255335444504) (lf 14161240211) (lf 14161240211)) (node (lf 118210990497927) (lf 7748515291257270468616) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 8707755008982864412714) (lf 66528037642341) (lf 66528037642341)) (lf 3408207)) (node (node (lf 352291) (lf 136352327729216) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 8560054939110678544396) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 127558113624156) (lf 16175194345) (lf 16175194345)) (lf 878300893047848976))) (node (node (node (lf 11074084997) (lf 1008916280780783688) (lf 11074084997) (lf 11074084997)) (node (lf 102816619602099) (lf 8855337980866691924032) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108003719927611542) (lf 7748515297854340235284) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846266589) (lf 134156257230956) (lf 16846266589) (lf 16846266589))) (node (node (lf 918813498284261508) (lf 9150593946049359642640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126003273486385306) (lf 6272523563778688778248) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976316444704) (lf 9002893903664964468772) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3309861)) (node (node (lf 5838675991) (lf 100067235512366) (lf 5838675991) (lf 5838675991)) (node (lf 57730333745221) (lf 120955406614536) (lf 57730333745221) (lf 57730333745221)) (node (lf 8255283307) (lf 103366038880306) (lf 8255283307) (lf 8255283307)) (lf 3178845)) (node (node (lf 15503581351) (lf 123159127523406) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 8117414146134136815628) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 129754989428796) (lf 16846315699) (lf 16846315699)) (lf 13086916632))) (node (node (node (lf 11208302727) (lf 1008926176385433690) (lf 11208302727) (lf 11208302727)) (node (lf 64325524299827) (lf 9150548936441364922432) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972287513) (lf 8117513229723985657876) (lf 48933972287513) (lf 48933972287513)) (lf 1720445434587955310)) (node (node (lf 13892968591) (lf 810743593928343576) (lf 13892968591) (lf 13892968591)) (node (lf 1441222253865304096) (lf 90169080578056) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1990891) (lf 9002983975657512042532) (lf 1990891) (lf 1990891)) (lf 3326259)) (node (node (lf 6107389979) (lf 113261777895476) (lf 6107389979) (lf 6107389979)) (node (lf 1044945627757707400) (lf 7231790286609372577804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194661) (lf 134153036005436) (lf 7584194661) (lf 7584194661)) (lf 3309929)) (node (node (lf 102816082649227) (lf 136355548954736) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 8117477196528920117260) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543)) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (node (lf 1351139265865924644) (lf 8855301945472603127860) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 64327135158293) (lf 6567779561946705330196) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515480) (lf 120959567364166) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 900799099506311300) (lf 9664364560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1098981675319574676) (lf 963882476215369804) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765696388745191374874) (lf 8117333094534983532580) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3350935)) (node (node (lf 3422724115) (lf 1116998268757737496) (lf 3422724115) (lf 3422724115)) (node (lf 918844288368394372) (lf 1114120) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 127554758180906) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 2214797329) (lf 119859250413626) (lf 2214797329) (lf 2214797329)) (node (lf 8634058123378647646346) (lf 9002749775282748817420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 1769560) (lf 16040714415) (lf 16040714415)) (lf 3219847))) (node (node (node (lf 872488965) (lf 1080971125167358006) (lf 872488965) (lf 872488965)) (node (lf 1071952929991475342) (lf 8855446061760190873654) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748167) (lf 97866467393556) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 120960372670546) (lf 2056435) (lf 2056435))) (node (node (lf 13624500363) (lf 8855301925681393827856) (lf 13624500363) (lf 13624500363)) (node (lf 67623924949019) (lf 1080983764853276756) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555817037) (lf 129753378816036) (lf 53332555817037) (lf 53332555817037)) (lf 3473689)) (node (node (lf 46730922074131) (lf 117653516222488) (lf 46730922074131) (lf 46730922074131)) (node (lf 8486466157489772093634) (lf 8707745983091911983112) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 127554758180906) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539279)) (node (node (lf 1400995) (lf 119860189937736) (lf 1400995) (lf 1400995)) (node (lf 130306960629963) (lf 97865930522636) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255348851) (lf 134155988795496) (lf 8255348851) (lf 8255348851)) (lf 963877532305375248))) (node (node (node (lf 13221601413) (lf 113262784577614) (lf 13221601413) (lf 13221601413)) (node (lf 133603213615283) (lf 7896125303430559924288) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882133) (lf 8707745989688981749780) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443613373) (lf 8560280157574954451026) (lf 16443613373) (lf 16443613373))) (node (node (lf 1171471) (lf 12214255640) (lf 1171471) (lf 1171471)) (node (lf 4362575931) (lf 76974940848136) (lf 4362575931) (lf 4362575931)) (node (lf 15101296856) (lf 115459727441956) (lf 15101296856) (lf 15101296856)) (lf 3326247)) (node (node (lf 12282159239) (lf 112161863598126) (lf 12282159239) (lf 12282159239)) (node (lf 12101532535098123534344) (lf 7969939270536971042824) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040960235) (lf 127555295051826) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 1368229) (lf 14630469716) (lf 1368229) (lf 1368229)) (node (lf 1504262753983447054) (lf 107761535320076) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 66528305913909) (lf 8707836083671761879100) (lf 66528305913909) (lf 66528305913909)) (lf 123158389325848))) (node (node (node (lf 11208417415) (lf 1117024662070427760) (lf 11208417415) (lf 11208417415)) (node (lf 33538661720085) (lf 9150666030031676768320) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 8707836061681529323540) (lf 66526963769369) (lf 66526963769369)) (lf 16779231470)) (node (node (lf 18143082815497) (lf 900818886352863256) (lf 18143082815497) (lf 18143082815497)) (node (lf 565315) (lf 7969732104954111623176) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 7969759143044550311974) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 14698111115) (lf 123157382692916) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 118760409858116) (lf 15906726093) (lf 15906726093)) (lf 3457393)) (node (node (lf 837765199679471754) (lf 7896017207143898185774) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 120955675049996) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 8117513256112264724548) (lf 7986667575) (lf 7986667575)) (lf 13691543628)))) (node (node (node (node (lf 1597573) (lf 107214061338670) (lf 1597573) (lf 1597573)) (node (lf 1360147563759878158) (lf 8855337974269622157364) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327403610181) (lf 7305649324896429572116) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554793) (lf 8560262136579375169606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5033271307) (lf 131951059927056) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 9150548943038434689100) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 97867541135396) (lf 121510733439131) (lf 121510733439131)) (lf 3260681)) (node (node (lf 5570453523) (lf 963880277192015896) (lf 5570453523) (lf 5570453523)) (node (lf 47834058006599) (lf 134149546344456) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 7969840210036866383914) (lf 16040911047) (lf 16040911047)) (lf 3342663)) (node (node (lf 6509830161) (lf 109964048269376) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 8560036924712169029644) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 1998964) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 1008908582051905594) (lf 1409392645) (lf 1409392645)) (node (lf 16174669969) (lf 8265042167208377647162) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 1212436) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 127557845188696) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140957189) (lf 9150485859658302554128) (lf 1140957189) (lf 1140957189)) (node (lf 138001394393267) (lf 1117024657037197396) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977997) (lf 8117414159328276348964) (lf 123709890977997) (lf 123709890977997)) (lf 3408159)) (node (node (lf 10000416900) (lf 1008923970718318616) (lf 10000416900) (lf 10000416900)) (node (lf 8486466157489704943750) (lf 8560181037701221892104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 8707836073776157229098) (lf 16712016103) (lf 16712016103)) (lf 3359063)) (node (node (lf 12148056197) (lf 113263388508236) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 115458116829196) (lf 121509793800333) (lf 121509793800333)) (node (lf 7718199347) (lf 8560172059089269456956) (lf 7718199347) (lf 7718199347)) (lf 1008913528579162128))) (node (node (node (lf 7231862348606289805445) (lf 1080977173353726030) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6863008549520194945170) (lf 8265069192104676802624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 8560199058696801173524) (lf 53332287348761) (lf 53332287348761)) (node (lf 137455329968316) (lf 8707854113463434182744) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 5301985295) (lf 13690830872) (lf 5301985295) (lf 5301985295)) (node (lf 12953559227) (lf 6051198663690790535176) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 129753378816036) (lf 843877) (lf 843877)) (lf 3506477)) (node (node (lf 13745439023113) (lf 123156980039726) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107668906183) (lf 8560262102494514708488) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 107764756545596) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 1351817) (lf 123159664394326) (lf 1351817) (lf 1351817)) (node (lf 130855776895174) (lf 8560172032700990390284) (lf 130855776895174) (lf 130855776895174)) (node (lf 112434528969722038816768052) (lf 7969885260326791331908) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 12080930868))) (node (node (node (lf 1122313) (lf 900799095143333904) (lf 1122313) (lf 1122313)) (node (lf 103915996995749) (lf 9150503904843137646664) (lf 103915996995749) (lf 103915996995749)) (node (lf 136903762043081) (lf 9003074038853966594068) (lf 136903762043081) (lf 136903762043081)) (lf 8657969249)) (node (node (lf 1224996691971784712) (lf 1008905279020367896) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1614019) (lf 8707610875103090622472) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 7231970444888118886438) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 270351) (lf 112162400469046) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 6272631652368769122316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211051) (lf 134153572876356) (lf 7584211051) (lf 7584211051)) (lf 3178869)) (node (node (lf 8633913991695749628042) (lf 8855301942174068244526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 7969939272735994298380) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 8117540277710028996676) (lf 16712130743) (lf 16712130743)) (lf 13826023502))))) (node (node (node (node (node (lf 90117) (lf 15033172003) (lf 90117) (lf 90117)) (node (lf 7315365931) (lf 8855446057362144362542) (lf 7315365931) (lf 7315365931)) (node (lf 64327403610195) (lf 8707836057283482812428) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 8707854102468317904964) (lf 16577650871) (lf 16577650871))) (node (node (lf 9740205143287027277830) (lf 98965710602256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134702322573461) (lf 1080973869248577608) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354006221000) (lf 6936741473815424745508) (lf 136354006221000) (lf 136354006221000)) (lf 3195139)) (node (node (lf 9731940489) (lf 1008908577555300376) (lf 9731940489) (lf 9731940489)) (node (lf 46734412161093) (lf 8707628889501600137224) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 8707836071577133973542) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 1319063) (lf 136351656640566) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 7453223273088327909388) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 129755660517446) (lf 16175194347) (lf 16175194347)) (lf 3252619))) (node (node (node (lf 1204363) (lf 1008913530995081268) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 8265105214304626065460) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 8560027921910960783380) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708437736) (lf 129755928952906) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10403029131) (lf 810727103401459728) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418967) (lf 9150548944137946316878) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 107763145932836) (lf 138003407855771) (lf 138003407855771)) (lf 3457297)) (node (node (lf 12013723795) (lf 963882476215304216) (lf 12013723795) (lf 12013723795)) (node (lf 127007486189767) (lf 8707709954294892953608) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 7969876238833885413418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260747)) (node (node (lf 123158188531856) (lf 119859653066816) (lf 123158188531856) (lf 123158188531856)) (node (lf 59929625468997) (lf 93467883945996) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200706664) (lf 127557845188696) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 109964249694280) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 7527172407557188288576) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 134150351650836) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846332141) (lf 134155183489116) (lf 16846332141) (lf 16846332141))) (node (node (lf 112709673787525) (lf 8855401004873196158992) (lf 112709673787525) (lf 112709673787525)) (node (lf 846779546229620890) (lf 9150666047623862812768) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 7969876235535350530084) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 1237015) (lf 1117015860944044056) (lf 1237015) (lf 1237015)) (node (lf 57730333745223) (lf 8707773004689676255240) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016073) (lf 1458226) (lf 16712016073) (lf 16712016073)) (lf 3359067)) (node (node (lf 10847144912192639614982) (lf 131955086458956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062962225558880396) (lf 134149814779916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 118759872987196) (lf 16577880275) (lf 16577880275)) (lf 109964249595928))) (node (node (node (lf 4765048839) (lf 136352529055828) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 1116998268757901376) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 129752305074196) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056879) (lf 9003074085033454960744) (lf 1056879) (lf 1056879))) (node (node (lf 13892706443) (lf 15033171992) (lf 13892706443) (lf 13892706443)) (node (lf 175926223011872) (lf 8559955857719852957704) (lf 175926223011872) (lf 175926223011872)) (node (lf 1990887) (lf 9002956954059747770404) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 10330573015638421454856) (lf 105565196386356) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 128107668906121) (lf 6051198665889813790732) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 120958896275516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342691)) (node (node (lf 3959808043) (lf 136354072559706) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 8560181039900245147660) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 115461874925636) (lf 16443662517) (lf 16443662517)) (lf 12885426211)))) (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (node (lf 7315169293) (lf 837768492375031860) (lf 7315169293) (lf 7315169293)) (node (lf 51132995624981) (lf 9003056020057410568204) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122665) (lf 9003074065242245660740) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731907717) (lf 109960827043856) (lf 9731907717) (lf 9731907717)) (node (lf 134702322458773) (lf 8265123239698251857992) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398278219) (lf 93469494558756) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 1204243) (lf 981890277923356696) (lf 1204243) (lf 1204243)) (node (lf 112713432342661) (lf 8707664918298619166728) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1392682) (lf 7047274567) (lf 7047274567)) (lf 3260741)) (node (node (lf 1237135) (lf 113262180548666) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 8117306059743079727116) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 120959835799626) (lf 16040943791) (lf 16040943791)) (lf 3506553))) (node (node (node (lf 1597587) (lf 963870386754863158) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 8855301946572114755638) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 93468420816916) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332443) (lf 8707854105766852788298) (lf 8255332443) (lf 8255332443))) (node (node (lf 13624270987) (lf 8264961079325340647440) (lf 13624270987) (lf 13624270987)) (node (lf 135252212596886) (lf 1080981565829988436) (lf 135252212596886) (lf 135252212596886)) (node (lf 1126020317460381850) (lf 118758262374436) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293461)) (node (node (lf 14161436819) (lf 963883575726948376) (lf 14161436819) (lf 14161436819)) (node (lf 127008023109831) (lf 7969876220142187741192) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 111062083518506) (lf 66528037642313) (lf 66528037642313)) (lf 3440975)) (node (node (lf 417827) (lf 112163608428616) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 8707628891700623392780) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177961) (lf 129757136912476) (lf 16175177961) (lf 16175177961)) (lf 878301992559493136))) (node (node (node (lf 13221568645) (lf 1080973874818842696) (lf 13221568645) (lf 13221568645)) (node (lf 100617462112403) (lf 9150485886046581620800) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 7969876226739257507860) (lf 1777753) (lf 1777753)) (node (lf 16846266557) (lf 8117540285406610391122) (lf 16846266557) (lf 16846266557))) (node (node (lf 112159850864778) (lf 9150666003643397701648) (lf 112159850864778) (lf 112159850864778)) (node (lf 1126002723126591642) (lf 76974940848136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585337444088905760) (lf 108862657576996) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3326245)) (node (node (lf 5838921751) (lf 102266258800686) (lf 5838921751) (lf 5838921751)) (node (lf 48933166948361) (lf 127552476479496) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 9002857882564526833714) (lf 7315742795) (lf 7315742795)) (lf 3277149)) (node (node (lf 12282290311) (lf 131955220676686) (lf 12282290311) (lf 12282290311)) (node (lf 61028197556295) (lf 8560136003903971360780) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 134153036005436) (lf 16309182643) (lf 16309182643)) (lf 117658683621400))) (node (node (node (lf 13355786375) (lf 1080987066810892384) (lf 13355786375) (lf 13355786375)) (node (lf 29140480991253) (lf 9150566950839874437184) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 8560235087493820203028) (lf 66526426865689) (lf 66526426865689)) (lf 2056439)) (node (node (lf 7600842263877932630150) (lf 927837185984806936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 175930450911264) (lf 6936714436824497684488) (lf 175930450911264) (lf 175930450911264)) (node (lf 1925315) (lf 8707854084876131860516) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 12550627475) (lf 12080283700) (lf 12550627475) (lf 12550627475)) (node (lf 8560262138234951729288) (lf 81373255860236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194637) (lf 111063828348996) (lf 7584194637) (lf 7584194637)) (lf 3285391)) (node (node (lf 129205167055019) (lf 7379508373079091216430) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 8707773006888699510796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 129755526299716) (lf 8121147479) (lf 8121147479)) (lf 13423108168)))) (node (node (node (node (lf 1138821) (lf 878301994572759086) (lf 1138821) (lf 1138821)) (node (lf 1351139265865924620) (lf 7600959377255090946100) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51133264076869) (lf 90169885884436) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872496543863466164312) (lf 127556637229126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (node (lf 1098977826827436180) (lf 981896874993287244) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696388745191309338) (lf 8560054952304818077732) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3178761)) (node (node (lf 5570207763) (lf 918844280247222296) (lf 5570207763) (lf 5570207763)) (node (lf 109964384813188) (lf 118756383326216) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577798375) (lf 129753781469226) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 4362346521) (lf 123157785346106) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 6272640659568023879692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 1802332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 864793393975787578) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 7527136375461634375738) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 9002812830075578630164) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056427) (lf 129756465823826) (lf 2056427) (lf 2056427))) (node (node (lf 7453250302387237781643) (lf 7600959357463881646096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104750433446215706) (lf 1117012562409111636) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 51133398294605) (lf 134151425392676) (lf 51133398294605) (lf 51133398294605)) (lf 3490073)) (node (node (lf 46732801155093) (lf 123151745450008) (lf 46732801155093) (lf 46732801155093)) (node (lf 7896134315035445444742) (lf 9002893888271801679880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 129753781469226) (lf 136905372803303) (lf 136905372803303)) (lf 3162451)) (node (node (lf 1466531) (lf 123158724870216) (lf 1466531) (lf 1466531)) (node (lf 121509793849485) (lf 103363488743436) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679251) (lf 134156257230956) (lf 7852679251) (lf 7852679251)) (lf 1008885487810928656))) (node (node (node (lf 11074183301) (lf 963883583041880142) (lf 11074183301) (lf 11074183301)) (node (lf 102816619585683) (lf 8855355995265201438784) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106603545) (lf 9002893894868871446548) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443482301) (lf 9003002015344788996178) (lf 16443482301) (lf 16443482301))) (node (node (lf 1140973575) (lf 12482723864) (lf 1140973575) (lf 1140973575)) (node (lf 4094124085) (lf 7969624018563054534664) (lf 4094124085) (lf 4094124085)) (node (lf 123709823844512) (lf 118758262374436) (lf 123709823844512) (lf 123709823844512)) (lf 3375405)) (node (node (lf 14429642887) (lf 113261375242286) (lf 14429642887) (lf 14429642887)) (node (lf 119310502125765) (lf 8117513223126915891208) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 129754318340146) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 11208532105) (lf 15033172052) (lf 11208532105) (lf 11208532105)) (node (lf 131405532717255) (lf 7748515293456293724172) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316500) (lf 8707908141265799938108) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 136352529055768))) (node (node (node (lf 13355901063) (lf 9663873040) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299813) (lf 918844280784126024) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426767385) (lf 9002983966861419020308) (lf 66526426767385) (lf 66526426767385)) (lf 8658034801)) (node (node (lf 10035172900632860393480) (lf 927840484519739416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 581699) (lf 8560027915313891016712) (lf 581699) (lf 581699)) (node (lf 1089999768120737954) (lf 1359910) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3391803)) (node (node (lf 14698373275) (lf 131953475846196) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 8707529812508821061644) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 120959433146436) (lf 16175177933) (lf 16175177933)) (lf 3482023)) (node (node (lf 1053944579064422562) (lf 8855247898978539700270) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 127552744914956) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 8560235113882099269700) (lf 16712130803) (lf 16712130803)) (lf 13690830915)))) (node (node (node (node (lf 1138823) (lf 963877534318641198) (lf 1138823) (lf 1138823)) (node (lf 1360147563759845390) (lf 8855355988668131672116) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 48933972254741) (lf 7453223277486374420500) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554777) (lf 8707836089169320017990) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (node (lf 1396180759362289686) (lf 9150593979034708475980) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 138003542139083) (lf 6936777502612443775012) (lf 138003542139083) (lf 138003542139083)) (lf 3293449)) (node (node (lf 10134659219) (lf 1008916274136809496) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 7231970428395444469768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 8117414162626811232298) (lf 16040911015) (lf 16040911015)) (lf 3490121)) (node (node (lf 6510092321) (lf 112163071557696) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 93467883945996) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 118761349382226) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 1008911880586788928) (lf 2483134469) (lf 2483134469)) (node (lf 1581201) (lf 927843783457488954) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 115458653700116) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 129756868477016) (lf 16846315707) (lf 16846315707))) (node (node (lf 5167521805) (lf 981863889644453904) (lf 5167521805) (lf 5167521805)) (node (lf 103916399583387) (lf 8855446079352376918102) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 8560136017098110894116) (lf 15101305051) (lf 15101305051)) (lf 3440927)) (node (node (lf 12080816274) (lf 1080981565829988376) (lf 12080816274) (lf 12080816274)) (node (lf 1646665) (lf 8707754990291166740488) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8707854088174666743850) (lf 15638257865) (lf 15638257865)) (lf 3408215)) (node (node (lf 98967120789636) (lf 13690896460) (lf 98967120789636) (lf 98967120789636)) (node (lf 130305886822541) (lf 118756651761676) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 8707746011679214305340) (lf 16577896691) (lf 16577896691)) (lf 286744))) (node (node (node (lf 1105927) (lf 117660831105108) (lf 1105927) (lf 1105927)) (node (lf 8929061901273753084066) (lf 8855365002464456196160) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882121) (lf 115458653700116) (lf 66526426882121) (lf 66526426882121)) (node (lf 137455329837244) (lf 9003002018643323879512) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 9731956875) (lf 13825064984) (lf 9731956875) (lf 9731956875)) (node (lf 12685107381) (lf 81372987424776) (lf 12685107381) (lf 12685107381)) (node (lf 942181) (lf 134151425392676) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 48929945329673) (lf 131953073193006) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125705) (lf 8707836055084459556872) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 108864268189756) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 1908901) (lf 131955757547606) (lf 1908901) (lf 1908901)) (node (lf 113813011087502) (lf 8707745985290935238668) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724904574675183108148) (lf 8560181070686570725444) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 13087703092))) (node (node (node (lf 13745036271623) (lf 79170474541072) (lf 13745036271623) (lf 13745036271623)) (node (lf 103915996995733) (lf 927851480038883400) (lf 103915996995733) (lf 103915996995733)) (node (lf 136904298930377) (lf 6272640672762163413028) (lf 136904298930377) (lf 136904298930377)) (lf 8657969217)) (node (node (lf 1224996691971768328) (lf 864791188308672536) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1630403) (lf 93467615510536) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 7969840207837843128358) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 221207) (lf 12214501430) (lf 221207) (lf 221207)) (node (lf 120410416455883) (lf 90169349013516) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 1622086) (lf 7584211047) (lf 7584211047)) (lf 3195253)) (node (node (lf 4093992997) (lf 7600959373956556062766) (lf 4093992997) (lf 4093992997)) (node (lf 1089990970752647314) (lf 8560235083095773691916) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 8560262135479863541828) (lf 16577880279) (lf 16577880279)) (lf 1597524))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (node (lf 7315218445) (lf 9150666020136072118318) (lf 7315218445) (lf 7315218445)) (node (lf 48933972369429) (lf 9002983962463372509196) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150697582724241866934) (lf 9003002007648207601732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9740205143287027277828) (lf 100065222246416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103915996881045) (lf 1117002666804412488) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 7231889378995314442276) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3219847)) (node (node (lf 10805715085) (lf 900825483422728216) (lf 10805715085) (lf 10805715085)) (node (lf 97926681079912863791333380) (lf 97865662087176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 97867943788586) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 1319055) (lf 105565599039546) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 90169349013516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1654858) (lf 16175194343) (lf 16175194343)) (lf 3375481))) (node (node (node (lf 1335435) (lf 900827140072210486) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 8855446060660679245876) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 8707601874500905631764) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 134153975529546) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11476770955) (lf 7896017190651223769104) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 8855446074954330406990) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 108862657576996) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3490065)) (node (node (lf 14161207443) (lf 1008918473160097816) (lf 14161207443) (lf 14161207443)) (node (lf 113812943986823) (lf 7305793433487435923464) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 8707746001783609655338) (lf 1908841) (lf 1908841)) (lf 3293515)) (node (node (lf 303139) (lf 123158187999296) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 7969759128750899150860) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192107241) (lf 129756868477016) (lf 132507192107241) (lf 132507192107241)) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 963880284506996808) (lf 9463472261) (lf 9463472261)) (node (lf 63225610018867) (lf 900825484228100160) (lf 63225610018867) (lf 63225610018867)) (node (lf 1108004270019068054) (lf 103364025614356) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846332125) (lf 129757942218856) (lf 16846332125) (lf 16846332125))) (node (node (lf 79174300680324) (lf 9150548910053085855760) (lf 79174300680324) (lf 79174300680324)) (node (lf 1126003273486450858) (lf 5460866824533992112136) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585337444088905816) (lf 8117450188125295378468) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3195173)) (node (node (lf 1677910035) (lf 1117024657037197336) (lf 1677910035) (lf 1677910035)) (node (lf 48933166964745) (lf 115457848393736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465800) (lf 129754318340146) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391835)) (node (node (lf 12282355879) (lf 136353133035596) (lf 12282355879) (lf 12282355879)) (node (lf 1062970472097464460) (lf 103363488743436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 120958896275516) (lf 16577880243) (lf 16577880243)) (lf 113262784528408))) (node (node (node (lf 9597689991) (lf 1008923977362178134) (lf 9597689991) (lf 9597689991)) (node (lf 33538661834789) (lf 8265105220901695832128) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287332377) (lf 134150351650836) (lf 53332287332377) (lf 53332287332377)) (lf 1007727)) (node (node (lf 11745222791) (lf 16107044888) (lf 11745222791) (lf 11745222791)) (node (lf 175930450911292) (lf 8707529810309797806088) (lf 175930450911292) (lf 175930450911292)) (node (lf 1892547) (lf 8560262117887677497380) (lf 1892547) (lf 1892547)) (lf 3162419)) (node (node (lf 10330573015638421438472) (lf 109963242962996) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1044953874296258756) (lf 6272559594774731063308) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 127555966140476) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 3154468875) (lf 131956428636256) (lf 3154468875) (lf 3154468875)) (node (lf 50033618231379) (lf 8707754992490189996044) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114357) (lf 118760409858116) (lf 16712114357) (lf 16712114357)) (lf 12886237248)))) (node (node (node (node (lf 155659) (lf 16107724912) (lf 155659) (lf 155659)) (node (lf 7315365901) (lf 864790090139303988) (lf 7315365901) (lf 7315365901)) (node (lf 64327135158341) (lf 9003074034455920082956) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077785) (lf 115462009143366) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13490004101) (lf 112159850332176) (lf 13490004101) (lf 13490004101)) (node (lf 846776247694688404) (lf 8855446071655795523656) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 67626206978123) (lf 7748398213060121411620) (lf 67626206978123) (lf 67626206978123)) (lf 3293443)) (node (node (lf 1543675923) (lf 1008911876090232856) (lf 1543675923) (lf 1543675923)) (node (lf 112163609419970) (lf 103363220307976) (lf 112163609419970) (lf 112163609419970)) (node (lf 7047274535) (lf 115460130095146) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 87971266216078) (lf 12482936890) (lf 87971266216078) (lf 87971266216078)) (node (lf 8043708269824413548682) (lf 8560027917512914272268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 129755928952906) (lf 16040911055) (lf 16040911055)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 981891933365026870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 7896107283534492270646) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104419557713788950) (lf 8707628896098669903892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255266875) (lf 9003056054142271029322) (lf 8255266875) (lf 8255266875))) (node (node (lf 11476885643) (lf 864770298930003984) (lf 11476885643) (lf 11476885643)) (node (lf 135252212498582) (lf 1117010363385823316) (lf 135252212498582) (lf 135252212498582)) (node (lf 1810525) (lf 120957285662756) (lf 1810525) (lf 1810525)) (lf 3375385)) (node (node (lf 7748434236364146507923) (lf 1008919572671741976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 118211393151111) (lf 8117450172732132589576) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044900) (lf 118758665027626) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457359)) (node (node (lf 1351843) (lf 113263120072776) (lf 1351843) (lf 1351843)) (node (lf 130305886871749) (lf 9002776796880513089548) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990184) (lf 134155183489116) (lf 132507124990184) (lf 132507124990184)) (lf 927848735286345744))) (node (node (node (lf 10000375941) (lf 1117002671837872200) (lf 10000375941) (lf 10000375941)) (node (lf 133602945179827) (lf 7600977398250670227520) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348821) (lf 8117450179329202356244) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846135485) (lf 8707836095766389784658) (lf 16846135485) (lf 16846135485))) (node (node (lf 112159649513604) (lf 11677319192) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548349) (lf 6936606350433440595976) (lf 1548349) (lf 1548349)) (node (lf 1585337444088872992) (lf 8707755005684329529380) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 3162407)) (node (node (lf 12282159251) (lf 105564793733166) (lf 12282159251) (lf 12282159251)) (node (lf 57729259970569) (lf 129751499767816) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 108863597101106) (lf 7315742763) (lf 7315742763)) (lf 3318163)) (node (node (lf 15503646887) (lf 136353267253326) (lf 15503646887) (lf 15503646887)) (node (lf 43435743043599) (lf 9002857861673805905932) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 8707809062073997606972) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117660831105048))) (node (node (node (lf 11208351879) (lf 1080987068958376032) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 8855446067257749012544) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769417) (lf 9002956945263654748180) (lf 66526963769417) (lf 66526963769417)) (lf 2056431)) (node (node (lf 1187857) (lf 1008901980485435416) (lf 1187857) (lf 1187857)) (node (lf 12953559201) (lf 7231862342004387381256) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 8707908128071660404772) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 14698111123) (lf 117659824472116) (lf 14698111123) (lf 14698111123)) (node (lf 1044953874296258696) (lf 7748299120674179547148) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177963) (lf 1605700) (lf 16175177963) (lf 16175177963)) (lf 3375473)) (node (node (lf 129204361715851) (lf 7527082325669036064814) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 9002920912068589207564) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 134153572876356) (lf 8121147447) (lf 8121147447)) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 900827139535339566) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 900818887158333492) (lf 1433647) (lf 1433647)) (node (lf 64327672078421) (lf 6936714443421567451156) (lf 64327672078421) (lf 64327672078421)) (node (lf 13872528070710259417176) (lf 129755660517446) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1812045835) (lf 119856431841296) (lf 1812045835) (lf 1812045835)) (node (lf 9002857884217955877012) (lf 1008918473160163404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 8707628904894762926116) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 3422773267) (lf 927851479636181016) (lf 3422773267) (lf 3422773267)) (node (lf 112163408068740) (lf 127552476479496) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638257863) (lf 134151828045866) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 6509830169) (lf 131953878499386) (lf 6509830169) (lf 6509830169)) (node (lf 1679437) (lf 91268860657676) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1900648) (lf 1974385) (lf 1974385)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 927843788759089210) (lf 2483101701) (lf 2483101701)) (node (lf 1433745) (lf 864793388674187322) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 103364025614356) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 134154512400466) (lf 2056411) (lf 2056411))) (node (node (lf 1155085) (lf 900799095949033488) (lf 1155085) (lf 1155085)) (node (lf 103916399648939) (lf 1080987063388209236) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767885) (lf 103365099356196) (lf 53332555767885) (lf 53332555767885)) (lf 3522841)) (node (node (lf 10182981059645083369476) (lf 131948912214040) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8486430125394151096454) (lf 108860778528776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 134151828045866) (lf 16175145191) (lf 16175145191)) (lf 3227987)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 107761535320076) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 107764756545596) (lf 7852679219) (lf 7852679219)) (lf 1008895936393117712))) (node (node (node (lf 13221666949) (lf 1008919577168183374) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 9150503900445091135552) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348809) (lf 108861583835156) (lf 53332287348809) (lf 53332287348809)) (node (lf 15906611389) (lf 9003056058540317540434) (lf 15906611389) (lf 15906611389))) (node (node (lf 3154255887) (lf 12885426200) (lf 3154255887) (lf 3154255887)) (node (lf 4362575925) (lf 8559919828922833928200) (lf 4362575925) (lf 4362575925)) (node (lf 15101296800) (lf 120957285662756) (lf 15101296800) (lf 15101296800)) (lf 3391789)) (node (node (lf 14429905047) (lf 11677630510) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147973) (lf 9002956938666584981512) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 134152364916786) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 1368201) (lf 16107044948) (lf 1368201) (lf 1368201)) (node (lf 131405532717199) (lf 7969876222341210996748) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087124272316468) (lf 108864805060676) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 810727101253746704) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299797) (lf 8265060189303468556360) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709622509769) (lf 8560280123490093989908) (lf 123709622509769) (lf 123709622509769)) (lf 8658034785)) (node (node (lf 1224988445433233416) (lf 98961684070424) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 614467) (lf 8707601867903835865096) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 120957419880486) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 981886983751221386) (lf 136351522422836) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 99740291233317385855918146) (lf 9002677717688710758412) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131957302051020) (lf 127556503011396) (lf 131957302051020) (lf 131957302051020)) (lf 3506545)) (node (node (lf 1053937981793255562) (lf 7527136368864564609070) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 129751768203276) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 8707809066472044118084) (lf 16712130791) (lf 16712130791)) (lf 13691805772)))) (node (node (node (node (lf 1204359) (lf 1008913530592428078) (lf 1204359) (lf 1204359)) (node (lf 11142328842320922066958) (lf 927840484922605620) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327403610133) (lf 90169885884436) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775456473) (lf 115462277578826) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5033385995) (lf 6641611572038928285712) (lf 5033385995) (lf 5033385995)) (node (lf 1396180759362191382) (lf 981897974504915022) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 121510733373595) (lf 97867541135396) (lf 121510733373595) (lf 121510733373595)) (lf 3326217)) (node (node (lf 10403094675) (lf 1080973869248479256) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 103363220307976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 8560136020396645777450) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 12953329809) (lf 113262583201856) (lf 12953329809) (lf 12953329809)) (node (lf 59929625469003) (lf 6936741460621285212172) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657386792662171752) (lf 120960372670546) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 918844286085726280) (lf 4630618117) (lf 4630618117)) (node (lf 1974465) (lf 1008908577555513402) (lf 1974465) (lf 1974465)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 134154915053656) (lf 16846250203) (lf 16846250203))) (node (node (lf 5167489029) (lf 1008885487811330064) (lf 5167489029) (lf 5167489029)) (node (lf 138001394393259) (lf 9150593984532266614870) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853197) (lf 9002857874867945439268) (lf 14832853197) (lf 14832853197)) (lf 3473695)) (node (node (lf 98966046916740) (lf 1117010363385823256) (lf 98966046916740) (lf 98966046916740)) (node (lf 48933166964805) (lf 111059801817096) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803273) (lf 8707908131370195288106) (lf 136905372803273) (lf 136905372803273)) (lf 3424599)) (node (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 120955675049996) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846332147) (lf 108864268189756) (lf 16846332147) (lf 16846332147)) (lf 1597464))) (node (node (node (lf 2617319431) (lf 123158389325908) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 963875879145603136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106505241) (lf 118757188632596) (lf 48934106505241) (lf 48934106505241)) (node (lf 137454792966332) (lf 8707908156658962727000) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 9731956871) (lf 688152) (lf 9731956871) (lf 9731956871)) (node (lf 12953559221) (lf 7231790284410349322248) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 7969939285930133831716) (lf 942187) (lf 942187)) (lf 3408175)) (node (node (lf 84628054144109948558278664) (lf 136351119769646) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 128107668906181) (lf 9002983960264349253640) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250187) (lf 1540156) (lf 16846250187) (lf 16846250187)) (lf 3162467)) (node (node (lf 1908873) (lf 136353804124246) (lf 1908873) (lf 1908873)) (node (lf 130855776895118) (lf 9002893890470824935436) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724918087123332661300) (lf 111063828348996) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 13087719478))) (node (node (node (lf 40133852274697) (lf 1008885487810838544) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859460787) (lf 8855365006862502707272) (lf 134702859460787) (lf 134702859460787)) (node (lf 1117015867454570696) (lf 91270471270436) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8657838145)) (node (node (lf 9731956877) (lf 900819985864507416) (lf 9731956877) (lf 9731956877)) (node (lf 1663171) (lf 93467615510536) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 7969885243834116915238) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 188431) (lf 119858981978166) (lf 188431) (lf 188431)) (node (lf 129206509478091) (lf 6936714439023520940044) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 115462009143366) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 2885984269) (lf 8265042160611307880494) (lf 2885984269) (lf 2885984269)) (node (lf 8929206034056095482002) (lf 9002956940865608237068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 8707836088069808390212) (lf 16577880247) (lf 16577880247)) (lf 14362894422))))) (node (node (node (node (node (lf 286725) (lf 15033172035) (lf 286725) (lf 286725)) (node (lf 4093943821) (lf 7084369478396991160372) (lf 4093943821) (lf 4093943821)) (node (lf 51132995625029) (lf 8707854071681992327180) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 8707908145663846449220) (lf 2039929) (lf 2039929))) (node (node (lf 9731907719) (lf 102264245534736) (lf 9731907719) (lf 9731907719)) (node (lf 134702859460773) (lf 8265105225299742343240) (lf 134702859460773) (lf 134702859460773)) (node (lf 136354476007624) (lf 7305676355290286866468) (lf 136354476007624) (lf 136354476007624)) (lf 3227907)) (node (node (lf 10805715081) (lf 105558753935384) (lf 10805715081) (lf 10805715081)) (node (lf 97926681115941660810297348) (lf 7969795155348894924808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 103365502009386) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 1269911) (lf 109963645616186) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 7748371178268217606156) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 115462277578826) (lf 16175194319) (lf 16175194319)) (lf 3424633))) (node (node (node (lf 1597579) (lf 927848737836482614) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 7527136373262611120182) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 9002749779680795328532) (lf 1761367) (lf 1761367)) (node (lf 136905708339416) (lf 8560235117180634153034) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 13624254603) (lf 8264952072126085890064) (lf 13624254603) (lf 13624254603)) (node (lf 100617260679318) (lf 9150593980134220103758) (lf 100617260679318) (lf 100617260679318)) (node (lf 1126020867820241050) (lf 1343524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3522833)) (node (node (lf 12013756563) (lf 1117004865827602456) (lf 12013756563) (lf 12013756563)) (node (lf 127008023060679) (lf 107761266884616) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 108863060230186) (lf 66528037642343) (lf 66528037642343)) (lf 3359055)) (node (node (lf 319523) (lf 131954281152576) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 8117333081340843999244) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 134154915053656) (lf 16175194349) (lf 16175194349)) (lf 878297594512916496))) (node (node (node (lf 10000343173) (lf 981894683016511560) (lf 10000343173) (lf 10000343173)) (node (lf 92487031319405306755432466) (lf 8265042170506912530496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108004270018969750) (lf 9002857866071852417044) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846332093) (lf 134155988795496) (lf 16846332093) (lf 16846332093))) (node (node (lf 918813498284261508) (lf 8855446040869469945872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126003273486450842) (lf 6051162634893771505672) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585320401323098144) (lf 8707745998485074772004) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3260709)) (node (node (lf 3691192343) (lf 98967723868206) (lf 3691192343) (lf 3691192343)) (node (lf 57729259986953) (lf 118756383326216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 134152364916786) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 11745419399) (lf 13825114190) (lf 11745419399) (lf 11745419399)) (node (lf 1062970472097415308) (lf 7969840193544191967244) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 127555966140476) (lf 16846315731) (lf 16846315731)) (lf 10939432984))) (node (node (node (lf 10134560903) (lf 1117010368419266646) (lf 10134560903) (lf 10134560903)) (node (lf 33538661834773) (lf 8855401031261475225664) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426865737) (lf 7969939277134040809492) (lf 66526426865737) (lf 66526426865737)) (lf 974959)) (node (node (lf 13892706439) (lf 16643981336) (lf 13892706439) (lf 13892706439)) (node (lf 1441222253865304096) (lf 6272631650169745866760) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 1892515) (lf 8707836070477622345764) (lf 1892515) (lf 1892515)) (lf 3195187)) (node (node (lf 1269787) (lf 112162266251316) (lf 1269787) (lf 1269787)) (node (lf 972888033719779464) (lf 81373255860236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194667) (lf 129754989428796) (lf 7584194667) (lf 7584194667)) (lf 3211625)) (node (node (lf 7181033515) (lf 136354475212896) (lf 7181033515) (lf 7181033515)) (node (lf 63228026216531) (lf 111060070252556) (lf 63228026216531) (lf 63228026216531)) (node (lf 136355885498548) (lf 120959433146436) (lf 136355885498548) (lf 136355885498548)) (lf 12885450816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644333688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351112876378849292) (lf 8265006135112823734324) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 46734814781461) (lf 6272631656766815633428) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515496) (lf 118760544075846) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13490069641) (lf 113259361976336) (lf 13490069641) (lf 13490069641)) (node (lf 1098981675319574692) (lf 9150593976835685220424) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51133398212635) (lf 7969759141945038684196) (lf 51133398212635) (lf 51133398212635)) (lf 3318163)) (node (node (lf 1812111379) (lf 1080969471201902616) (lf 1812111379) (lf 1812111379)) (node (lf 918844288368394372) (lf 107761266884616) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 118758665027626) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 8707601870102859120652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 1720402) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 1089541) (lf 1008913531129298998) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 8855355989767643299894) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104419557713690646) (lf 6936777493816350752788) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8255135803) (lf 118761349382226) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624369291) (lf 8265006115321614434320) (lf 13624369291) (lf 13624369291)) (node (lf 1107986125593821334) (lf 1008926169741606996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817045) (lf 127554355527716) (lf 53332555817045) (lf 53332555817045)) (lf 3424537)) (node (node (lf 1220629) (lf 1117005965339246616) (lf 1220629) (lf 1220629)) (node (lf 127007486173319) (lf 8560172030501967134728) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282160193960349040712) (lf 120957688315946) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490127)) (node (node (lf 1368227) (lf 13422461000) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 97865930522636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 129757942218856) (lf 1990771) (lf 1990771)) (lf 107212048072720))) (node (node (node (lf 11074117765) (lf 112163272949836) (lf 11074117765) (lf 11074117765)) (node (lf 102816485367955) (lf 918839882737614912) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106603593) (lf 8560172037099036901396) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443613405) (lf 9002984000946279481426) (lf 16443613405) (lf 16443613405))) (node (node (lf 112159850864772) (lf 12080021528) (lf 112159850864772) (lf 112159850864772)) (node (lf 35738222026805) (lf 7231754255613330292744) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890961569) (lf 111061680865316) (lf 123709890961569) (lf 123709890961569)) (lf 3309863)) (node (node (lf 14429642899) (lf 109962840309806) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745161) (lf 134149546344456) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 115460666966066) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 14362001492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1504262753983479822) (lf 7453367388276404027404) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2007157) (lf 8560262131081817030716) (lf 2007157) (lf 2007157)) (lf 119859854393368))) (node (node (node (lf 13355835527) (lf 1117015865977405536) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 9150593972437638709312) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287234073) (lf 8117540251321749930004) (lf 53332287234073) (lf 53332287234073)) (lf 2023663)) (node (node (lf 9346855575561) (lf 864790088797028376) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953551008) (lf 90169080578056) (lf 12953551008) (lf 12953551008)) (node (lf 1990851) (lf 9003074047650059616292) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 12550627467) (lf 119858847760436) (lf 12550627467) (lf 12550627467)) (node (lf 1044953874296242312) (lf 7969660049559096819724) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873101) (lf 115461874925636) (lf 132507057873101) (lf 132507057873101)) (lf 3441009)) (node (node (lf 129205167022219) (lf 7600869301964008489006) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953375891) (lf 118756651761676) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896983) (lf 7969939303522319876164) (lf 7986896983) (lf 7986896983)) (lf 13690830883)))) (node (node (node (node (lf 1335429) (lf 927848737299611694) (lf 1335429) (lf 1335429)) (node (lf 1360147563759878182) (lf 8265042163909842763828) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 51133264076821) (lf 7231862348601457147924) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070710125199448) (lf 134153707094086) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (node (lf 1098981675319459988) (lf 1117004865827668044) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 138003542139091) (lf 9002776810074652622884) (lf 138003542139091) (lf 138003542139091)) (lf 3227913)) (node (node (lf 5570256915) (lf 109956800512024) (lf 5570256915) (lf 5570256915)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 103365502009386) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 4362346513) (lf 136351925076026) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 7969741114352389636108) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 1933420) (lf 62129856946281) (lf 62129856946281)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 981886984287633466) (lf 4630585349) (lf 4630585349)) (node (lf 1974447) (lf 8265006138411358617658) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 107762072190996) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 120960775323736) (lf 2056379) (lf 2056379))) (node (node (lf 1140957195) (lf 8265042144118633463824) (lf 1140957195) (lf 1140957195)) (node (lf 103916399648923) (lf 1117015860944044116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567303803656110156) (lf 7969840206738331500580) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3359007)) (node (node (lf 98966046916740) (lf 136347495596056) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 7969885227341442498568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 8707809052178392956970) (lf 136904835915977) (lf 136904835915977)) (lf 3277139)) (node (node (lf 10773348927598900822020) (lf 136352864600136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 1146892) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255332403) (lf 7969876248729490063420) (lf 8255332403) (lf 8255332403)) (lf 1008885487811190800))) (node (node (node (lf 13221798021) (lf 1008919579315667022) (lf 13221798021) (lf 13221798021)) (node (lf 133603213598867) (lf 927847081992372288) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 111060607123476) (lf 66526963769431) (lf 66526963769431)) (node (lf 137455329968348) (lf 9003074072938827055186) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 5301739535) (lf 13422362648) (lf 5301739535) (lf 5301739535)) (node (lf 106115557187765) (lf 8707493781512778776584) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101264032) (lf 127554355527716) (lf 15101264032) (lf 15101264032)) (lf 3457325)) (node (node (lf 963870385950048390) (lf 119858445107246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 110514274869385) (lf 8117540244724680163336) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 8707836078174203740210) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 1908903) (lf 16643981396) (lf 1908903) (lf 1908903)) (node (lf 131405532684431) (lf 8117450174931155845132) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272185396) (lf 7748524331441874059332) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 13087653934))) (node (node (node (lf 7305658333200028598407) (lf 864770297587499024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 8855355999663247949896) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930391) (lf 9003001981259928535060) (lf 136904298930391) (lf 136904298930391)) (lf 8658034753)) (node (node (lf 1224996691971784716) (lf 963869282075574296) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 680003) (lf 7969741112153366380552) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 129753513033766) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 270359) (lf 105565330604086) (lf 270359) (lf 270359)) (node (lf 99740291179273090748661770) (lf 6125057699778824273932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 1053944578863022218) (lf 8265006131814288850990) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 134149814779916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 9002956971651933814852) (lf 16712130775) (lf 16712130775)) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 1080971124630487086) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 1008905279020630068) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045637) (lf 7748371182666264117268) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 118760812511306) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5033517067) (lf 6715425569931664982032) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 1008919572671791182) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 9002812838871671652388) (lf 138003407855819) (lf 138003407855819)) (lf 3244301)) (node (node (lf 12013707411) (lf 1117002666804314136) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 7969840191345168711688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9002857878166480322602) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 15100813457) (lf 12885590080) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688525) (lf 7231889365801174908940) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 134154512400466) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 918844288233209928) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 8855446063959214129210) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 120956211920916) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 127558113624156) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887797105876965343236) (lf 1116971880478834704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816351084699) (lf 9150666042126304673878) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 107763145932836) (lf 15101305037) (lf 15101305037)) (lf 3490079)) (node (node (lf 98966046916740) (lf 1008926169741606936) (lf 98966046916740) (lf 98966046916740)) (node (lf 57729259987013) (lf 7969903241739952013320) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712081641) (lf 103366038880306) (lf 16712081641) (lf 16712081641)) (lf 3473751)) (node (node (lf 56628540203047) (lf 119860458373196) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464516) (lf 127552744914956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662547) (lf 111063291478076) (lf 16443662547) (lf 16443662547)) (lf 107214061027352))) (node (node (node (lf 4764803079) (lf 131954482479188) (lf 4764803079) (lf 4764803079)) (node (lf 8929061900174174208146) (lf 981890277923520576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882073) (lf 120956211920916) (lf 66526426882073) (lf 66526426882073)) (node (lf 134156258083004) (lf 9003074076237361938520) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 13892722831) (lf 14362001432) (lf 13892722831) (lf 13892722831)) (node (lf 105565801365684) (lf 81372987424776) (lf 105565801365684) (lf 105565801365684)) (node (lf 106994141370981130044981282) (lf 8117513238520078680100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440943)) (node (node (lf 10330573015638421454868) (lf 100067638165556) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 119310502109321) (lf 9003001974662858768392) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 115461338054716) (lf 16846250155) (lf 16846250155)) (lf 3195235)) (node (node (lf 127554490237064) (lf 123159932829786) (lf 127554490237064) (lf 127554490237064)) (node (lf 130855776862350) (lf 108861046964236) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114419) (lf 8117477227315245695044) (lf 16712114419) (lf 16712114419)) (lf 12483584058))) (node (node (node (lf 9740205138888510980100) (lf 1116971880478343184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517816152213) (lf 963880277192114248) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687688) (lf 7305658340891777351716) (lf 123159866687688) (lf 123159866687688)) (lf 3162371)) (node (node (lf 9731956873) (lf 864793387331960856) (lf 9731956873) (lf 9731956873)) (node (lf 1728707) (lf 7969759126551875895304) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 127554489745446) (lf 7315693637) (lf 7315693637)) (lf 3473729)) (node (node (lf 1288047087359016974) (lf 123157516910646) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 113813212455051) (lf 7231862344203410636812) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 118760544075846) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 7315218469) (lf 8855337970971087274030) (lf 7315218469) (lf 7315218469)) (node (lf 51133264076883) (lf 8117540246923703418892) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 9002983993249698086980) (lf 16577781975) (lf 16577781975)) (lf 14631067738))))))
set_option maxRecDepth 524288 in
private def p33085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a5e17c8e969ebb066c7ae431385f20c4a764c2f91d913cde17c8f369e7706c479d4f3585fe3cd278cc1991e313b9e33e8ee69e0b0bf478243fd8b960ff277bc2fd1ded3b361788ecc9d8b06cc7624efd85fa3bf276dc2f31db53b2e0288eca86230be41884ebd85f23af20f8c1b103e107d60d881f483e706c40f94e6585fa3992186c2f906190e4e17e8392871b0bf41c6438b85fa0e2a1fac2ff07e9073e0d781ce83ef06c40fb422b815208aa12cc1b304b109760d9825c87ef0bfc1fb433785f60cda130c1b304c1096e0d9825a84bf06cc12f41f9836207e219cc2fb06710cd617d833486630bec198433385f60cca1c7c2fd071d0e4617e839087f70bfc1fd4f6385f63d8a6fdc1b11bf53b860d98ee09eeb015474f4f7382be3dc63a986af8f121aba35cc6b902fd1d063ac87408ddb1e243764f6f80da06327b6c3071ed71c343bf4f69844202a40fa451f8a3e145c3114f678ada13ca7b2c171028101a6034807506d53d8e03a852106713d860d986370c6209827afc0e501c200b2183c2f1060d3d7633e84c89eb73d342d64f599eb2100c20e841918913d667ac8411081a312a7accc67084a37ba1fcc2ff07f13d5e2088df09eab19d47a983e50e861d143cb87930e9e1cec790817708593cf60cd8f3c9ea705a431783e509213d4631b82c4998b07ac1624c1f983e330460b840b19890c4e02583129e9f11ac231845112713d362c2858309e53d2e3a987878f121e1a7a4c21f03e53d1e6298dff080a37da7a2cc771c0a103c7294f438cd6195a1fcc5cb07f13d064d482d1132d3cfe2ff8327088d0fe609583f89e7b19f42648ee905d13cee17e856109e53ce60268eb69d930144764431587560c5279bc05706293cd609083fa9e67098401681e902de0b22798c51f0a3619c266fc2ff02420fe2610c637058d2d4e6108b53080a2d5a610c41708162d4260fccdf183e101c6104cdf8842103c66f4f2f85fe0fe2796c50b00be14c43b4c0810e3b1da434dc74d0d351b6e38e86da9e57035410d4e198c6e0b226fdc561016207da0ddc1ad050206ea6ecc58f0b1613ca687cd0f1bf60d1c6ec4d0f869a0d0470c4be988e62a1a5ebc45f08b211745474b679776056c5b34bcf979e2fa45eb8399180d2fa65e78be9072e2f6a5f5c34d09f20c1a5f4c39d179f2fac5f483a3179d30a657d8c2902b6343a794c66b0c4d3c9e2de85c10595380e1cf839b1c053c962de85c105892d7e0d68b5e8e1b1d3438646ab8e9a1aaa791c5a90ce12d7e02781ba965b2d4c5af840d16593c8623184c89e3f037c1ee4f1d83420bba78dc57f01aa086278cc67909953c5e77f86708dcb1e3c3724f158342135a789c0df02113c4678885050a02382a788ccc709fa33221fec12b07f93c3e34a87089e1b113422c89209e1700dc1824f0985f601bc07483389e0f37941d38bee9e0b029c1c64f038f2e1b6a780c5a10e3a1c9a77fc6330c6213ca067c5590b25032e0658013019d3bf6053838e9df73bec6f58bd11bb93bee77d839b07322fd277dce23074e2f9a77ccb27169a0e6459e4bd187420e645e84ea781d23a9a77bc0a707213bd65938b4d074e2b42779cef31bd60e945fa4ef387460ea45e84ef197e239041d38de69ddf15542ba4eed83363b9c775c4cb1dd31c043abc7590ead3b9e0cd82ea9dcb18fc771c5830ce10c4602a83109dc3172c095825c9dbf16ec27985f50bcd3b7627d81b69db7143c031831e9db301fc3c8c6c50d2b1e4434a4e69823e39a276bc6810e0d3b5621185da9da7011408180c882030404062468b8d161df42ed4ed18c0605541554ecf804e004c1894ecd8a06010421283089d9713bc764c3b906293b1e2d286709d8b1724320825e9d87104408981349d83180c0aa84449d7f18643384ebd80a20c423c5c6b30eb21e2a75dc1470bda0a7430a8eb98dd61e5c3c241418c6a129a09dc141002a04ea75bc0a501893ad630e86709d630bf47584eb39d4604da758c56101620e3a757c2f906ba0c4a756c63f05893aae052821f03e93aa609b80231d4604140624ea3823a046c0c646cd9d461b32753c59107b939e62c883e0861f0be41874cf983660a0c73c46d183a233e2348c6910da11c5e3a687168e3b1e5c3b647118f1e1c72340c6810e21001e00380010a1a0702752c03100662daa751c78f0ec93a861dd8cd89d3f0be418a4e9d8a9a152c6444e9b8e261c7a39bc68b0e6d3a66285831c9d2f0edc18a47678a621a1634287668e271a143894e9585f20c4a749c03500622e12392c11f027d1a3e34787249d2319cc3084e8f83b63652746c78f0d993a2e2f5842e9d1306b40dd4e87824204fa742c7550d471dcc3514e83829e054c0164e8182a205340164e7f81aa03e273ec087011600b2115c1af045607c273dc46508c6113449e4a3585a628d273cc11f0b8209726c5ce791ae60e6c6c54e79873e0e946b54e779aba350c1348d989ceb06bc01084e5039d39ce20f84071b3d39c619f834d06922cda737c1af09c609540e74d479cde351c13482731931351e65982651a8d39be6508d3f04da35a2736cd43194e09946ae4e6b80da01c40c64e6580a23992734c04d027d399e200841318d12b167338ac5006200d45b14ac59cce2b6401d8ac49ccf00cc01c803f158d2ffe5ff8c03074a39625ffc3a707462ffa732c3af0629) (ReplayFast.packedGroup 6 0xcd4842c3f108913fce2e48ff2a10730e46cc8277194d3fde06c8ff6a067066406b90330999420606b873f0e721cb43a783d10cc641ba3c8c0810f2206da83fc1730c82129a83ec0db01ba00b283dcf9105d541e60d084d4a0ef1804157507586e63882839c19f09ad41c63818ee6a0230664808506f83321332836c1490bd610b2835c6f30f2941a62838306a0cf049401650659d0200b412582aaa0c715f42cf505f82b6310214ec1470bda0a725f4c45f08d62aa25ebcbd71286246c22d893897af2f5c5f48abca0b3416449b8461123d417682f846f20b941860aa8448a0bf417c54484711231417e22b8459123d4176236845512793f362f586109c57051c7e64ddf979e1e3c6ef83a71c550496094812503192ffe5ff8df8a0b711bc2328a84a0b311b42318916a0af011c09c4fcd8cea06542388fcca0ab01f48035053838a08c280ec1f50b1240727c7c19b0df23e3a828c59101d20f7a827cf6b0ba540160a590049f570b440f18faaa09b09fc7f642b383c60b4431781691f1e0acc37986faa09702948245025a04a0c12824c55703e91b4e2bf82d103c6084c36986d71e061bfc10c81791f25411e0cd8f8ea08b18bc7d450438b82179a820c1971e3619ec781903f8df20baa36ec62f0db91cc63af8730a07b3a1407b46bd8d7a03da81dc04501893cce22c81491e66133281bd03702da096281cc07d02c540de770903704b53b1612f8ec50b96129a81bc5c9094d40d60238090a0670f3c818c72d0ea940be0aa84468dbb078c78d86dd056540162f8829a87070e0c0b884a89fa715f435086a50e4e1dd4802472b9fa61caa816c16d03191b7637986dc801f0174286800ea057062425450298d0a137a813c7210d0d409629887098d0a1c22811c0b103e94086025830ea03f1abc37e82eaa03b15841ee4f9f8c6a3e7a80dc32507b5406627485e6809301247444fdf9fbe0f3a80bc63303ed3b2e6318e49084a10446f58e3300a23b2c187847507e9405625f84d4a0273a147ee47518e8a1d42808c0d701ed403e7e38306a01b1ce43a784cca017171430250098db6167a803c14702c540161e883430b413fbe1688fd68d7b1a8c35e47298e8a1ca2398c76d0b3d1b8e2bf80d50e621c9c35386e30eda3fba801c57f01aa1d3c3aa8f030d461dc47f7cf1b1fde03da800c66b0cb93ffe31b865c9ffb1c9c1e74ffb8bf619c27fcc3731fef16041e74ff58c760b1c7f9c5c50ce13fc62c082189fdf08142cf4fed80a63a227f5c5310d0a1b127f4c7010d7f1d5c266468f8d1e1afa7f3c55f03f13f9631f82c89fc718d425d865c9fc3062470c4fdf9ef603da7eec0d501ed3f6e0f08f1a9fb3155c0f94fd7832e02ec7d94fd583c60aca7e9c73d085d3f4603e80f89f9f066c7754f839f06167a7e6c4cd1ee2058a7e5c371079d3f2625f8f9c9f8f1b2c3874fc59d0a13327e1c0d503c603dc78d8fc19e061a82249c62f06e6124a7dfc2e70d66058a7dece8105593eee06c83d09f7319042554fb788aa0c642f8814b085d3e362be8f8c9f6b035c1e883470b413ece1748f9101ed3ec67c2859e9f5f05cc2544fad84162e8a7d5c1690c5e0aca7d4c16909253e9e0a481629f4b15f41e74fa38a420cda7d0c18902113e7e1bd84a89f3b067c26a4f9b86f63a9a7ccc37b1f2f05cc32084a89f2b0c841ed45a38cde111a2cec5a30cc616727c9c67b05d13e4635287009f1f19f41744eeb8cfa3bac1744f8d81ae0f3a7c5c6a301f13e263b885a09f0f18d42544f858e061dda7c1cf7f09991ace359870086a30c641a84f8189963dfe3ab87749efb3bc407c4f7b8e4e1a827bccef10b413dde39b870a9eab3c647a4ce8501f13d1e38686be9e671a343a74f2d815202c41ee4f2180ca019c0c6400f801e1afa785c17f0ec53bce07b859f1de31a9c3bb4ee38b0e16b276ec321088d3b5606b80f89d5704ac2e5825e9d53004400e813e9d3306cc7994e03809a3aa25f5c04d01891e7e2f58f548f3b0d1c796479b9eb23d1a3ccc6751e411e5e27e8ed48f273bcc778478f8742380a3c4c03717d51e0e3198ee28efb06bc7a4431585fa0c523b9c2f11e151d661798e988e9b069476e4101808a04023a3c1b11d551c160cb8e7e863f0bcc18f41c3834e070a0e0c1a703810dde17a8376836f06940db42478356091a182c2f106090c26178830887d30bdc1f4431b85e60c6a18ec2f306391aee38286ba8e071c1438146e38e0a1b8a35ac7050d691a9e38286a682ff1d640bf472f8eb21cba38dc7590e8d1a963ac86a48def1d6438d46b38eb21aca365c6f70d951a7637b869c8dd31bdc374400f8e9a003a3b8c7730ee11cb63b9872c8daf1dcc36b473d8f121cf23a2c7930e891bce3c986f28dab1e4c36a475f8f2e1d7a346c7970d191d0e3cb87428e731e5c39c47278f2e1c9a378c7970de11bae3cb86ea8ed71dac3be474b8ed61d2a390c7830e411a7e3c1869e8ebb1e3c3ae467f8f1e19fa399c78f0e6519a63cf86688f2b1e6433447638f3a19a23b0c79b0cd11d7e3ca866889bf1d7c26f475d8eba137a360c76309bd1afe3b084de82ff1afc0bf46bd8d7a05fa35dc6c102fd1ade35d817e8d1b1adc0bf400f8d1a003a344c689001d1a1e343800e8d071a0c007467f8cfe003a1bcc2f506f10dd617a837487d70bdc1f54e678836399a7b4c1b11ed1)) (q (ReplayFast.packedGroup 6 0x462799c1951e6546be2fd91ba8ea312bc3a85189881646222cbc4ff0b2d1b6e2bf86daa0ab064482a479f88ae1e7a8d1c511235d46868d191a0957b3d3c55e503d833240f28e1c1032075403622b900ca2d700f48b550fb881643ea82dc47120b53fe606c8ff8892705a424951c1832e3f72775c1991dd546fe28391bea35305448d4510f8086443a842c5fb21093e7e25e8f9e998b18fc662478985e21e228dfc043060945e627c91788eff10443bf51bd892a0e428ddc4f109de3a0c0168329088d46e61bf80e307b540be301902ea36f14442898670853717b414d51b5899640c41e851b380e60cca843c01d029e421a8d8c559072546be2a884f2a35b146419a51ab80de06328d4c1cb055921e643c846108de21ea8d3c46108de24a243cc87908ca22d28d2d1a5234e468c1a38de8a34f468459351a5a34a468459251a5a346375288ed11d04d609dc6aa511da23a31928d1c34d0682384a8d0cb4b067e2cd28cfcff304bd467606f818ca337064c0af47cd835e0bec2908efe8f971f2c3e684f2a333065c0c98872a32f23544b18133133d39ee1678970957b39ec4a18e7b08a62af27dac57d01ae1c0437f86a50e5e1dc47da80f8a32b1624279503d81aa40f478c4eed8cfa3bb28c9c0d70afa0f428c8c1a109a51276057849d0721463e05281f6a31b19b432b518b8c6e092416d82c7030e0a9a8a6c57d22991d462268f530ea2131a3bfc03f04ee1dfa806c675032a403483650fb822643ea89ac0a5043e07c2877c48b226a43ba8c4c2750efd461e02b9180a28700fc8a1518586763a527efce8d0d251b360218fde8383017429886cd03811d1e05281f48e33155c3a3469d8d3a1c62549c407072e2a4a3c8c03500ba1e428a3d185228e23e28c2c45708e223da851c0512145460e0288e94a3030d4c74a517f82be1acc173517d850e19728bdc023002604e23cec0310f3945e61a68772a2ef0a2c1428658a2eb143429751738aae07da884c19b215b19f41758ee91eb91d9e06b81991f8a03e2078c0f1215a02fa344c7670ef5046617a910902321a22559c48b15653dfe7bf859ea213122c8845153850e3a223b0c7870ec142b68a9807e863b018c287831c8eff16cc3bf4aa388e22a8a39bc05121591a2639b8688a2e33d2c30a4be988e22fa2030c0610cfd45be1dd8f74a2db0edc7ba516b87360c228b4c4e304b9459e0588561072545962e0825ea2c7006c062516180360e4a8afc2b505bd45760098392a2b70aac156824d22b30734279515781b23fc286dc05321b545568a584caa2a71a7c34b51518cf615f40cb914f9f120baa8a6c6791e32452e7bf85a0a29319ec1724f899f121bfa8a3c45f144545162da870b860e1a2e345870a87fb0bfc1fe514384ee06da8a0c2851fd944fe2aa838aa27b01ac199513b8c8205cc1644fa380ea3e8a89cc2db18411c26384852e9f43049479748c583023e8243fc8c510fd44de03181c0a1df02641cf90eea26b13741f551338a2a0cd2898c4e903ed44be15a8dfaa18f012c02a90c715bd449633785aca18f44940258057218e2bba761c63509492a4e2458a928eff3b0c355c6ab0efe176a863c02f218d43262ab8574a18f431c13b90c8a25b087c82450c78a0a09dc863512b8aaa0e3a894c92108e22a52893c561072144960258b4e822f0bdc08b80950cfd448e24385f708fd4486286805d0381447e15a825ea23b09b461851138132152c889511b84162d3288cc50b068e017c18e51178c6e196288ac50b068e14c2889c3a106ed44461d38304a0c3180c830510f807600d4567510d8a0e010c0db510b8b6a176a884c1190b720faa883c7030f191ba612386e90d814416308878d22071c0c17551018cee0baa87fc04d21fb048409c50fb89160faa348c6910e1d43e633f86a8a1ef005474450b7808a42da87ac01500460332863c5b30822431a85ad0b50f0143ce02e8080a1e316cc2ed50bb876a42ea877c48b06f143b61a3900ea1d701fc38e852ea1d3142c29750e780223a52872c5bf1e5d438e0db8fc70609438627481f8a1bf187c2a250dd806e0c1c787807ea1b70a2c74450bd83e642f40f850d98d36403a39fc5e50c451cb6396873ea1af046433f50d589c215d2869c11f04c11e2e3c5815e8db7422c36d8f2aa1a3155477e50cf892a0fd2807c05f01013f7e80781b68eb3096c12c84e3003a073a2cbc037068e1b243868773074e0e64285834700be1b0c36486c50d021a6c3428759010201fc297819101ae165c7ef5093a1261e5a814d0290a611bbe008830e8a9f153c1bb46bf8d7e1bba866c2930ca60a32865c1cf00223a7a864c505036d3fae27d8feb0e99431e34586c6a18b141413681b6a187075c1b648c588be11c4460487f918a21fc22c88c8a18303640bf46838e261a0a85fc52100ea073a85ec4e10036073a85dc5551ded42e61ab8312a16f024400d80c6a16b1b2c0db50b38c0e121a858c06b066d42be04f854f06f142b61dd8e9ea1570d7418650a98256172c13050a780a23a7a852c0551d5d428e1dd830ea143170412d509f814a07c284ec3b70619426e1a3850b00be0c7a84cc43106b2425e28a8336a12b0d7c18950938ed61b1a848c3610625423e2da85d8a11b16fc79a508b8afe167a836c45f20d91bae37586f89f6719ec0cb8fb2a1131c0c334508789c6) (ReplayFast.packedGroup 6 0x63291bc123246d487e0b7921ea627121c6c853118366049c73e530f89ce13b42c942e78cee0b9a956c2fb255925164a29311261e2502988c47108be2aea987c45712754c362188368a617146419c53098b820972956c2fd255a4c1e06f83daa60b19d433b8a6c8f0b17ac3c2906c944b19dc51251e581ba01da6bfcd891b4a35c46bf8b1309fe0e648f251a980e24baa67ec05f00ba33f26e7cb471c1e0d1c71c4db98336065446a4b21a352419258dcb2106920d3c58d4b219b720d2c5904b1f9b9e36dc1a68b1ea60711ac22f8a7ea437245c48c8451123d24f649e845d08e611a4556493da43624dc227893ca603156c0fc52ff968e37941a08e0ea5fb2d1c6f2834d1c714bee8178bd6a5f3146419852f7833e134a97acd69186a09bc69f519d82ea467293ec0752359417693e892497af41745eb4a2d8292051c5164661a51e1982979c5eb0f294bc627c91dc9527387c6f28e2f152638da977cb111b2e35b46bd8d8500be0d041cc92ed89fe4772833c66f00ee112417f9066a55b139495652eb8cda4b62974c559071d4b9e05180a103194b9602880c4a5c7004400980eaa5c3049c15b8258a5bf01bc19a52dd8ab607d296dc0ad03194b6679881cea2fb45f432b52d788ae24c296ac02909e20fea969c2492272061c155505b8022006c0664a8fa0b62adc2348a8ea5a30d3456952cf809a03340118138a59b258c2e8899ea59711c42358a60a59315cc8fe52c78ab607ca811c55b20454b160a485eb0f154b0e03381568f1711ac3c552c19c5628aa95fc04f1d6d4af61af83bea577178c2e651ff828e17b48ff52b9a51a112295bc72f0e0140c618c84cd20623eea95ac01f06694ace1f685cca56344ec26052af89c613a42c94795892618bc3ca51c5858a47141634abf82de07d235bcabf0d6d4aa6336866f04aa4aa415752ad89d6164a955c47b20e54aa60c382caa54f06bc0d982a8a54b156c3a347958e8a1e52951c5110a894a862a88574a32b16348ca529f9ee2057294ec019004e033294dcea302714a667838da48f1704cc2e8878aa527071494952978a56477a94ac04d02714a4e12682a8a5231114220815306694a3e17f82fb08814a360d982ff0b9613ca945c5430c4d4a2612682aa892318bc0b484908f0b1ce43c28614a50f035c2cc46619d06111a30bc5bf0bcd184e30b86610c254a1625e84a8a5070ea45ea5253888e494c2205281815207d293fce391bca0cfc707527d94ea11cc54d472989261ca47fc527b8266251a7b9c195028e3dca93cc0d90b33052c2cc46f382923efa35cc6f30d71166618c85f10b3149de6ca8d7b067e35b23c5c78b0c2149d615a81f2a4e719d4266527180460074075526f88ea135a7b9cf73098d49b6698834d1a4149ae0aa82aea4d3068480a5267829610b2932c65520f1498e4b9813313a949864f3925f88ca275a88ed11d19b630741378c9ca4bb017c84d869d8d3a01fa92dc2d704c20a4a8ebc52b23ad496633786228e570b6416e825e8def1c5c89b45998e560f4222dc3e508590d46339852b08b6166437b8350a4af06548e9525588ea40ba929c14f07f5494612491388537051c14d524f895212940b68f2ea47f14ac0cd923ea49b0b548fb46bf8cea1afa925c6b323351afe0ca86bea49319e426652478cf21312922c52b247d490e25d84a89a1f3d8c1b446bf853a11c435f4b599a1e2d62920caef197e0d3466b523f88da474a91ec50b1fd52aae22c8aaa8613010c184523b80be479c8745229a4522d32525c46f08e2292a8e9c67923a6133291cc3210b2548de093818ca46b037c05180a7233a48141ed523382e605ac1fd523182aa0ab2917c4770c4d48b600e80908def1bdc3ba522b88de41ba914cdeb0682385289bc50f226d489e0c18446a44b35b458883411af5488e6908d2706822bf2910c3451c25480e093920282ef04941fd4165856a0a4a0b0c16502ee058255fc6ed05352516561894508b22afa90fc16b1cf9487633b8fbea23f09f488f521b88b6119c4984fbf83263efa90cc0a30189485e0258090a2e319d48b8500d87ca403290ac4bd0cad484e6698cbf06962bba908ce71128a2ae42328ac2a41f2444537920d88ca298a905c1730595482602e91dc8dd719dc0c986ea944b0b9c8838614942328448fb8a249ce339c44a08463126939c6238846b15692d665ac8e711655481e79784a6a40b01cc21c8336a4070adc12f5059a0b64162900c19508e217b40a38675099a1d4c8ffc6af0dda1e1c14d815f04de18428fec66d097e195a785c5ed028e3c2a8fdc675032a11c426651638022458a652cca3194a2ba238bc6cf0e2e3b6a8fcc3a1079d3e9e22f8fa6a3ef066c8f451f5814603328e6c013239947ce1a091dca3e3117c76d46eb853a1bac1734ca5868232928ebc67323ad47be0198aeca3db0aec0fb51eb9ee61332217c319085d18ae3158378a3d319f47f49046a3cf1c7403f51e580be47728f1c023018945c62369171099947860e282aca3bf17b430a51dd806e01fc8edcf0f0ee547661d98efc8ec31d8430a51d78bda47562cc86150f0e1dba8e9c7550ee216628bcc70d22f147461168592a39f029406451cd803602428e5c12304b93f7e01b834d00ba44847ef807ea393011406451c780d60cd2384c7090609471605681f4a377007413041198356))) (q (q (ReplayFast.packedGroup 6 0x4b4c8ac915b254e25ec0f9818303164d9403c81d50116023c0ee92391e9e2ab41bf8a4b17ae0d446dc86751f0627e45248a672062296a1a8ca6d148e29941a88a588b374d7c7e4823f042608ec51b890f0a864b5c2cd920d120e2442906c4712419166e29285650aee269c33c859b0ede1e1c4d491df12ed4d1e16d8abf258206cc8ca52d78a4a15942bb8a6d14de243451486730b361dbc3c392cb23bd243e29285650aee19bc95185e50c4a112c96b8db9268e474c48753478aee112c292856524ae269a96bcfc913494b0616d8251157d28de109823b155a26a411f935f1f92084c11d92c1146e4b2c483c463120d28de33a8db90aca15dc51b52c1a6be3f24109823b1349292e4888a7114de0654525929693ef4b044d489f71b7219d451bcf83134d27de53689f7148e28dc698c52b03c634c2881d10325834b5c922d24511a9440e881891114e229bc0ca92978cf23e0a881d2971b72440c33a8f8325814cb655e8a632596241a991c7e5232a267296bc911149629ba94bca6d1452475c523524588e211cc5235103921e49144824f4fa2b62c840c380b2920719dc4f2859f22061dda34cc2d11325084e11f9347047615942bb86990426240c292854326aa1bfc3b889e9126f19ec2cd49038aa208d411f8213011e1a649a38aad1e9e24dc48150ad9e62077a7a7c9e7155b19bc39f493788960db46ef8abd05672ab422c89368427084c225823f0cde0acc9518a018bca1892159c66f047e084c2258699268e08ec2b285770c4e4d5437f877120b24d5a109c69904764d1c99b823f0cde084c0ee8a010c460acc9aa867d1fd10ace337862313cd084e11d9347266e4d7c11a823f255a15442b2866d0aee240c29285112546076c2c985e51e9e196c16682db1f9a42b482386fb0daa26544ad81e30566084c4f080b5118a3e7a856c55103e628fc50181e31a153f3633d859b1ebb3e147c94f4f8aa212b432a828f0366468c12881f3215a264c4ac82d103c6341a481c23f0d3208ec9a393370cde2804311890294034cdc2f28903a6aa1c043ab935b13cd1a6611d9347266e4d7c11a823f255a15442b285770cde19dc94b808f12f61a6448182cd05b6195417486f90dfe1bc43b88a010a4a166c7384a0188961544336836f06da0eec1d68ddf118a3d3c5f484a925ae2802481c66f0aa208d411f92ad26be4a5c047897b0d324d1c33689030a22076c2c9932d089619bc1de93611dba3d3c4c0cbe911b9240e22586070aa219b4481836d0cb614646ef85e317d23d3c3e384f292f7456c953936526c11a6694b867704764d1c99b935f047e15942bb8fcd059a0b6c32a82e90dfe1dc434c85252646166c4c04699847e023c11d9337046a19dc16682e90df21bc438087570dfa1e1c357833b0c0e154413180ed0cda15dc49f83bb075a231425493691eba25ec2f691df0c221d7c27b85b1269a19dc0a386991f7e00cc0af53698aa2181c49f83ad0cda0eec46284a90cee0b34174897d8df21bc44be535183fa32aa7e6d297011e08ec9a3935f046a08fc95685510cda3f3428881db0b26037c9a8932d8cb6178c8d18017005206cc9965351877a0ec41ed8359220b2eec65582071ac13f3630393370aa219b4481865b0b9e24fc1dd83ad118a12a4557caaf0cee0bac37e87010f0e1d5c3088f5d0bda25ea557c97f0cee17b4882493f86d20dbc6ef84809207193c1db935106dd1bae2e785e30c223f348ca85ed10551a6633b86eb028e3efc0af805d084601fc2ed876b0d3123b6476893f1f56240a500ca3d155e3eac500497d9326277c7d5895892f725ec257897ca6a31544336865b076e12046ef8368a52f19dc11d9347266e0bac303823f0cee4d1c2b285770dfe1dc49a88607047e4d1c11a92ad0aa219bc94b915926cf12146c853658182030c740515ba54e456a8acd2a702aa48c49449158a52f08ec9a39337252e19dc7f45297847e4d1c37e8787252d4d8e0ba818c957f3d4455f8c20a63b19bc7419067031a111428c81290b264c7401653618306062c084535f8aa24d7611f8574a6b719f426653598dfe1dc49ab867d0b3e27a29aad33726a94d5e9a28ac2a6ab0bac33d89e8a6a70aac154818303aa04229a8ce7120b22a3c2cd852b123526c64d889871f56253a9a5c7010eae1bf43c3934aa69f11c4489534d91c2234c7d588cca69719dc26492978cee25fc4d9929713c94d2623888d6a68f08fc2a88fc90ae940164cb89e90cf60bac37e86ed130640144ee53458cf6167a9a1c2fb05f20d9a99bcdb90326238a988c66d13c705ac91b82ca939b48dc13049978326239a14ac2610529124e38d89cd132e271424989e2a473022c9884de188964cda1cdc39b1b09377e28c9238979f1564279478f979e377c3c783a9074a37829a0c93d16b14cfe8838612a67b3aac83041c380c6070a99dcf3f09e54ce61908448a66f19845eb533584e23192999c19311114cc66ca860d1b314cbe61a8d3f04d63282996c139051946a691b802c9edf46a47b781cea65704ac1fd53298976195a993cded1c2e0d045a753259872099c6a15227a44e135a991c5ed14494c860228090a63f060426a531d81ce3a0c98dc32d00ed1e161f28784951f4164547847308d62a0298cc18305594c5e12685cca62b366461c82751ab9087606c821ca6233a0433782af2622) (ReplayFast.packedGroup 6 0x365a35cc989137e23644de8a6302d2064c0a486b88dd741ac4f4461385b60b22249c23f042646b4951830d25d21baa126c23f046a08ec109849300f20754043808b011e0764081810703ba241c12685771496121c18789f7090e15dc525866f25a6440c783899a849b4cdc33685770cde121c4a1830f2536244448182cd05ce1c043ab824d0cae173c13e82a912ee26cc90d87930c2525de4a1935a849b0b341738943266e15dc25686531e7a0a4c4d9921b0366280c9a5824d2329240e33685770cba12b46e193371e824aec4818a3e922319b416d86590cba0a342f184c1036644ec8ca8eb1235a1baa483c49303ba041c08181d9011e022c0ea8079047e08d411d82130aee19bc83984d5061e4a6c2258483097648c448392c712220b343298293036648dc4e68e7d255e28dc4bb8a4313ea29545298d31146525de4cc89a9134e25dc2b591d6946f28dc4e2867705ca1be43788a63931226fc7d58950946f3bec05783d3031a050c93b88d7243a26da488c66d0cb20a342f189cc920f124c109808f020e022c94d830f03ba040c0ec80870cda0b6c32c828d0bc606cc91b9195243e39f48d682c901621bae77d92771355124e11f823b042615dc24986eb059a0b6c4888653120e1e162bb933705ce1c0437f87570ee21e1451b8a630cfa3e0c2664a63896a275c46e89d508e2483251bc9e5152a27023c2cfcf0f0a28dc492c925153528de4f38a371ce11e1651f8785146f15ac6d5491185b60b3411f823b0aee28dc483c9a514c6241c4884a6394822b04531520d8cf24c0a560ca41134e19d4981899a946f19b41098657095a08fc11d82e70dfe1dc49068fcf146e39c45608924a41b08ec11f84ad05ce1bfc3b88785147e2b062bb8a958ad64d12538c19314d91bae249823f04761bac502ca0514df483c483d2cb120d28165208577140a29bc531ca71241a4a5a502c9a70ce6266c2bb8a05148336e44d24a05a6062692375c235047e19b410986590cba124c2608a63095a08ec3758a3714811bae5028493046a08fc33682130cb219742608a6315821baa492c92508d62a52977c7750eee1d5c38184cb0d323e4a560c23f1ce208d49638ac11f0549165e5820b197529a65348bc5041632d27c1c9c11dbb26ec23288d8958315ac534cbf51b9226c61008d328f8f2fa43e346eb847e124c33682130cb208d45348a0504764cdc2e789b126c223143758ac11dba0dbc1b68e9f00224c2a76ec52513212b06336865d0cb2130453192c7266e1bac987866f1e7e111422380cf07de0ca4059802d037229ae5f793511a591bae33b866f0b123b748ad82eb220e1baa534ca05092629a44d849038ad619dc7c1890294d308ec11a823f042619b432e84ad0cb21304531844b148203b433686590902109c22593370cba130453184ad0b9e0cec53483531d3e00bc4c88d7b24ba2c42534c44b132228fc292893f0ab23bea531c5e30cda19bc89d92d302e644e40d892dd0ab60a048ca801b0b264bac8db81de940b19b410986590cba124c26084ad0bc6173c4d88235047619bc08292a5248a3b2482d92cf22764654502836f06ce075c0ed930b246227341464a05a66e112c2408a0514833d0479e89e6940b112c4c88525261a281251fc9c1147e2622502cd8f1dda30e46b6840f13a5264633b933f05d51e1695d8f3d13c9124e4d8823f046a08ec10980ed033e41cc23a810909aa416c25684bb248a263c249899105b64bbc95786f58dea269c3398577264626144d1899b25e6268237aca6314d6483453483e51c65124e4c79245095a02d482d844b0aee264416682db25de4c2c76483690a4a1e144cb84930dea1c047c98ac114823eac50247858f0a41aa977c5891dee0f6c1ac9195151e09e412692eb03bd263e09283f68f0b19dc3c2898f0326236446686d38ad61b4a835c67713c2256c4ed89950c5e3eac2f5906a9323491482d866d0cb2178c76491951e0a4c2c977498f85d23f34380856b0e3626ec4df8f5313791e1633b88d3131e26443c2898ca5770b444ca5245802e009406649b193622a244a192ba9497491452553038ad63e0a51fc2d11e79280e2bb82cd05b63cf417386f90dfe486c78187710cee4a445018a3f154a4bc60f1915693ef4b1c4fb52d7a49214ac8a552bb93622a2498952918a56168290dd359153615ac5614a89833e0422517d21b26062a142298a888c2719dc17286fd0f0e184c308852b0bda28ba930c66f0a324a4497c49b1936248e62439059928636424fbca4b13ee269c82c856b1485292e525920d94aa15ac5385059934e14ac71c42e7a66e0b9c9aa49b1846a4a94082823f0476084c337907309aa120c25d905b20b2194c2f18ebd254605dc90691ad234a11240c38e19133226d433d919d13620baa906c589268e40c282cd05b09aa12ec839866d0cb20b3416d903125463af48d691a5259e41645218a4514923b2e2b58ecaa0b341648cec19311ad416617189b18df21bc44d850318b12163477b923507b60334902801523393fa6634840d18993d3e02f92f09dcf141c9044a8f8cda19bc95d4943a0b22a3c48d893308ce250a536c67b05d5241e483890c9223298c2328910946f498447349f99fd23b9a487c11f0271166e0d781ad03bd0d4628d84f284274d7c7e48235047e4ab4109823b0aa215942bb866f0b36)) (q (ReplayFast.packedGroup 6 0x38a47268c711aae102c01a8cfd013e046249ec3bf06ce21861e980ce86370c5495283950cde12f41dc83b306364abc98792a303522c8419d836725364334488805b10c22534976893c86ef0ddc9768d7090c3273416d833b10c226446638d2503f636ea4c8c243139a244416d8329132229bc4c0900490c3339c6fe8b5b1dce340a18dc3db25460c94488831a8f8f1f1c43049918802338469b81fb1b99263e0fd8dd092fb25f46fe8e0b080637d24bec97d0802106472b497d9cbe10347264911836646a218dd29b21990c560ef8599097a0ee41d9836f12860c54957831b1b9e35fa481ccfd25d90fbe6fe8e1b1cba3d3c5ad4315835a0c5413c824c86ef2bfc0ff8af0863746b4930801d07f50c562c4931d232a263c54741a99e6a4cac8664003842603447e4866d046a08fc00186070bca2ab432c865703ae07740ed854305b612f49638511072a098c076847f084e240c1bb90a512fa27dc79a90fd0b5e4abc01783c903520c54102820b07dd0c5618a831b132232920d4c1a913ea2fdc2ea87810d961a5448849f78cde4d8422443ef990e2b9c642834107dd26460fe8b031a4a017c28391f292232dfc563891116fe0d045c041a995ae2f945ed8341035125f634380cf07850dde337826305260ddc9b0844912ef172c99543778cde48c421883771d2a1a1c95791bb23591a1e1e983c286ef2b141ca8011002a0164899826107560f242d7837712ee082c1028c8918f6303c64682f50132444c0d381130e421a1c02e8ae692ef32c449fc1fd1a250dde5628bc1127e3a745c38b8316c62ddc5638b7905ee044c04f8377034e0174813493f8a021a5436186c70e221dac2ea8bed175a152c04f83769207030407e810501864a6c9568293036648dc7419362800703447e48003011e121a34ec03f15b91a5628081b681bb19b48bb4003847e08d410980d11f920e5413180ed0cde121c240833b084e4ab4001936101ba075c28881db06b20d7422483c7078612f42ac80cf251a0f249a392c7219a43f4846802f06360fbc26cc4d9040a082c57344d9959207fc56343ef92220d461a88205041632121a8cb9f03fe2dfa18dc31b063f2bd458181fd15ad0c6e0d4831500be1a7418d43159a5207f466641a997ca2e3c6068bdb00be14148ee40dd81a2084c7e4848700064d8411a823f255a1204213833b01da19bc18f830b06a6112418a80db01ba037c96e930f20fa042c1f7812123622c8497581a909b10c564628235047e4ab410980d101da19bc87e831507b60f1434a92af097a4cac1fd93532272042c00e92c725d606a60d4835115a2081457e435186a23a9492e435197be081469341a986a22d0c5818ae515ae2be459d82f5013206a401c80630d063b6a1a8cd8324ba00c40198b72862b19b42ac83150cae16642f181df035e0d4234ac23f046a03b433783db078a4abc25e83fb265600749a992eb09b32c546c0805f17e600c403f86930d023b6c67f431f927e15641e14003846a08fc06882131f92121c95684810476112c07680c101fa04140618977261e3a0c00181d706b2419a001c481261e3a0c0c692af25364a94213848706760e54131866d0cde240c833844906d2146c0e8817707de12841dc8b210b2612247d78261005a151c02d897d063e253426c925d2136000c01a80330e2a306c390837889b3136401a80331831136603f86950d8a1d34665431f863e2ce45808b0915c62d0457982f313210c7e6c0831f006a00cc611431f80fe1a4c34a86810d8a0c7c26c81b719ad25f66d7897d16862bd45818b0b15ca0bd44c8c09f06f20694088803f204d25f66c1925d006a00cc612490389024c3c74192af090e112c28c832906a6033c01683bf262240b42568991059a25f448149f589fe3c424bec2e71e7a25f24c8d30f0cda19bc32c85cf164235749578f4112061ae45574977847603447e486b901fa08d411f92ad042619b42c4858d06420f6c1d783b3127e195c29285cf0bc613cc3f28991101d253657d81ff15d124f668481ff1945244627f80370ee64bb4387805f00ba1b2c0db8c7e8f0b29cc489846b14f11bae3c289988da724f451746b9a66e2902126c66d049a19622ccc66d22f909362f1919481a308fc11a823b04260934556852503ae077428881db0a860342249c6792295034633685e50cae12b432c82db059a19bc312844b0aee034424993371e7a1baa249c4ad148226944d3867922961322068c66d0bca196416d86570cde18942258577033e11dc25d8493061a0cc406786d302124d8406882ad0d723bec5268a511486166451346d3a58e02d496786d3134e241c5218ecb14891b4e3698907a44648a40ff8ca4920726a499189a5130a253433a84c503c61d3c78191568da726ac4a789b50da6261a3c2c2d1130d1bd60d681b90059093611f8235255a0932375ca3f0dea2792249c0df033e12ec8188108849b08fc11d8493140a124c126818901b619b411a92dd0c2608fc11d82130f0a12b43758f83147d1e16336865d059a1e12375c24d0476124c99b818901b619b411a92dd0c2608fc2bb84ad0dd61bd633d856b25de167a375d2bb1f9e2792249c24d0312061406d80dd01be03f4249866d046a4b74309823f255e4ba4068823b042641cc23a84d524860fd425686eb0de91ae677d86b88dd715dc35c86eb0ad6) (q (ReplayFast.packedGroup 6 0x2d4639786e0968714d477f42e58cf63ec41724a1d94422834451915114392d0628890de967712bc4d14b37895e2782590cd6d069236523bfc5050efd1e7e257879e946f156c51b49f58aca27d2309c6370c252c7e0c89332963719cc9824b0b8c6a490a584c5a525452c1e2fe9292960716047dd4b018bf6421a57fc0350e992bee301923095f3053c84240f1806203c2374c1ab0dd1124e249924895ef0a34328829295e71954327829695cf365c5db83a71ad92b961028d0a95a719d42644abd832a4a7a4c0cbb71a1607f46534945874a2eda159cabd13020acc55b493f928a24fa513cad3144d2b8e2ac838a8d0f33b43438c0895a70834101820916f1289e5138b7d03fe2e72513c20b144d2b265648dd5068637a2564c349067a384a560cde5074a2fba55ac06b23592abe288859295571e6c7ac841b080231b249ac93515692a6e65d8bcb03fa347254acdfb07812a3e0258e96950f0e5c5f344a1815e12840ba4a6b83fa345a531c5070086438a52ac41117a5294e0208043183929462818041084a3db42ee4a4d814e0ed40664a4ba49e44ac0118f2f1ec9291e0cf8f12948319e47bf9246932326445364935948224d449dc44d127529062328aaa947f19e47c0859e8a9f153c5364a378a364742519ccaf03fe34424a2c94503fe3eb24a2c945170928be27d834700be27da49fccb1127e2f02513c205041a320a34cc6991349281658d8b1e93233e1449b493d8a9e3e4a48dc5e5090d244694b8a468a9f3e149a2409f813e153a481c405082e394a480c41d082a100c63448ed978e32dc0fe8d188f8f3d94895469f883e101c5aa459985ba0bba1bbc40119c50c6e02e805f18fd0c5661b8c43081a30ea173c3b90cad093614b890f051d084e1098425045b103c6cf42139af210446b741a9950e114c48d41198cda196406ec5e31e99034633c9154811735b4588834d1b29021e9a78a7880c749b457e405b963a371c1a68db48007016c0478063042603440018313078d000e11a823f00b64ab408380ff03b2023c10980d1000604647e489430116021c031929b219a244453580b1012f0c4c1e1405b80c6084c068800302323f24131866d046a08fc02d865d0cae166416d85e3258e025c0d7851b01ba4d0c5e783c481bb4b1c4a180bf86ee0c6a04bc0ed0cde077c28892a306764d0c49e9361078a0d542ac844709e6025c4c8831a812f2af43e3405b847e08d4031821301a2000c337805b268623140d4830b0756025c0d781d70a360db4116807525d6419406d80b2812f0344109800300c608d411f805b118a4d0c25e84ad047604647e4839501da19b418a824d035a076c06e836d14de14641168613012e02fc106820505ce1be43788c291f9e23b205fc0bf0d2f2d9c56840bf817e080c5cd40bf94de0b9c37c86f12699025e5e08b17067600c482f80850d2e1a7c6898097017d093606882130006018c11a823f00b606a41d5833b04c603b4480824d0a220d5498385930ab6240a126d3430676098c1b68519049a240e481897b841625161028c8a92072e140ff8ac9140207fc5c94901862a0344109800300c608d411f805b03520eac4629361047604647e4866d0aee19bc0ef85250a220d5498384470d7229bc2c98abd128a156c7e686131e820b445f489008d0f07f469e43ef80ba27da18ac2130006018c11a805b26860c540d681db06da14646d2822d06ef2fbc1028d2c862b0344109800300c608d411f805b03520eac07683150a220d5498385930ab629aa18dcc0319ce07f469c4315a6860cec131836d06ee14644c8824d836208b62ad81f3258213ca0d4c367045a0f0a02dc0d1000604647e489430636074428d81d701a212f411f823500c6084c001826301da0c5417c83ab26c2093402d81a9260e164c2ad8a05144e280c105805f17c106a633780751f464bac22292890351016e0e881d704c619bc72e8c0319ce2d6c27d89f703fa016c69c92eb0ab64b4c3be43158636075c031821301a2000c1ca80ed0d0e2d641f781d103ae0c5411f8235072a098c076866f255a0f0c2ac902312f62814975805b1406477466146878d0e49f218dc0d1047e08d40318213000604647e4831b03b606e474a8943072a03b41e1822d204646941f78a0512062f541028d228637034400181191f92250c11f823500c6084c06880030232098c07692ad06364a8c126837713223b3c96e4991940a2644513cb89040a323a4c8ca0113212816569820515fd280602e8a02932333c40fe8b9686ef39746818ce716b6017427d89f6849b373c5f785191c7608141bb81b10ab607cc2c982db04990dde1058c8e86370f0c8118a6a862b140427a8ce4845b146434380ce82ef08b496e406381a2030c060821300063f241ca80ed0cde08d411f8103254a4ab408c8063035e075c0e88b2125d6016c03a836d0cc2378474a934106ee0fba08cc66f1401018e076821301a23f2400180c1018608ec11a823f020603f408292ad254a098c33685770cde0c54292851103b60c6c32e8657059a178c951828904fa0cec35c893d075e0d54983930f0cc2493c0bb899100c629bc4a282e70cf63e22031ca05166e2cfc57f8af115ee2b845a88b0716ae027c0318b53007e0462502ccfd19a6280e28089f7806a3b640db4991932229bc7e68944932339646738b5b1a72) (ReplayFast.packedGroup 6 0x11ec9a253898bee11dc94750818b224e227dbc3191f6e1154840538985f60bf407483e0a70f35cc6ce840d1b594e160c28230a70739442078c74a703392c6fc840d1cb54dfe30f85e6a6fb161c1ec537b85f60bfc0a38149105139e60748e78a2d7140c8b548299052418442d5379a2ca3aac0938140993f171c1fa4c278c6a0fea608cc1104e630ca608cc9f184e09a46084c9f84ce09d464f449f8ce2127c86c53778c9219c29bad37508e611b447c5375942e11c447849d19bca38f42128c5c845b08b463244b1896212d44e8537388fe189a9b8c51d0bee42c29b7c5510aa619c2931d26311c949ae935936d82563b029b5c3991b094da62328abaa6c716fc1fd535f8cde189a1c4c0e307114d6e2ef84f29cbf35bc2018d7898f3314c20a8c4c98e3397c638841918f1397e20d84251cbd4d669448bf9081a30129abc1f503e2157c16353558a3a17dc19c53538bee1112868c3b521a14d4606f80db071d4d3617d8327029e4d329a7c0a107b936c628184f91b61091e2da8246a69b11141f884f2a69700f49a3c4f90a1a1c229a2c4bf09a14d0e2df901e87130e241ee46cd8a0e1b329a0ceab1da14cfe2c3930aa67b29ac65a527388ee41ca396c19924e50f3e2f5845f029215f406b83cf0e5a10b2935c60324d54cee24a8976a0df0c8483753378a423b440e75333816215840fa50d99b020fea5b3c4e30a89126e24d8b6687d71ccc1f54d4ba1b21b22623c5bf092a0fea617c26d04e609dc6174c33986609ac1388d4a9867311c1328c329f233e4407a532ba67a3b42991c0c51d1224fa98fc0510a863a527e5c7010e5e15f406b8fcb01ae1c0437f86a50ee203dc83180b50aca0f1298ecff304c105e621f833881f70adc13040f581ea05e407d4c858ce61bf437f87870ee2321430a5311828e1aea982c4f9069a4372981c1f125b702a496d52f38bca18a2977c5f90c4d4bae23784cca5af15fc969c679229632ea965c6792583400c65d431584260c5295ac97720c14ab61af9020a53f15541c852938a7213ca5d5cbb707370e6c6b64b8f971e07ec5d55291878231ec1e35289880210645fe4d719ae249f66cd840f18792a6693e92891532114c493528988a211ac491527d92422a4422f8a969a4b13842a24c0d83623032663c5f905552f6e12582a686a30d446928cc703fa2f6a93cc057061d21f60c9819710f949b62c09278a4c30764084524780ae3a528b5c40d22d63dac87850b58a0a42d4878524380a2031a774ccbb1dd229b2918c2d918411d162fb84408e771d1439d521f8b1e19c290ec5730b59486e28a8330a41f12ec2685155897605020b8c17122a93d960228f64a3e7187c24351dd85020b1a8ebc639203e12a283dc48709020c8483d83dea3a30c8488951bb82e63ae41fc91baa37b05cc8ddc641058d409e1b2902706d946a61778240a30b08ec446517d8b1a0cac1ef508785fa3a541868017210d407e17e901ea2ef0d54186515582da00b2893c381097a15c41df5113888611040c5866f07bd320e64184f2a2070c8c2c683dea1c7023c9b0508786fa13ca842c3d907b619bc83dc18b089140ae31a84aa9f730f641ed866d20553ae60b98fb89617477c75c829a8c7b12ec98f8b0a8c7318e431e84f2a0df037c1ef506d80aa3a52835c51507bd419e33783d30891419619d8486a0bf005c0148138a0ab144c2fd84f2a07309e47445031886212548de84e907e940b602780c4a04f012c74f50238aa61554252501f8aaa13ca802c5a70ce13eee2fb86209f63007409c4faf80aa1c927d6c35b20693e0e1da8f81814e03227bfc26314c53db623a8f149ecb029c0164f4f803a3cba796c0a1014e0f72783c3bb01953b6602a91849d970be499d4ea580aa0eb474f4e9d8a960de2745c03100fd39f602b8e8896a3161c79690488d6f03645a8410d821e043408886b69ce312ec83c4e598bbe465272bc5f90ce1395605891269beb01d46fa4e4d8bee188a714c58709aa06141ef4e1b802e00940644e139cd6073a6fac521066937a62ff84469bc30af480b4dcd9fe6096a6ddc3b7215536062e385c30ce135fe2fd86710b8e11222ddc5bd0b7619c26abc637059527e633e89f89a7b199c30a49f9833627e269bc5f50be613ca698c2eb02fa1bf43578ce49a4f065c80f90549a47448c3114d1d8aae463a68bcf670be6177c3114d03832e340a688cd9b1b4e10346b84d03a0f603e267fc1490bd619dc17586fd0d5e1cf43c3919b20da10443084cfd8292117c7454cf184822fb6074859117d933960c890388d671acc5364ce38a6e3bfa670c6350c6219ac23c9253064e3bfa65dc67920dd32be1c383e099130c848284c858cce1682641c025072102162ef8620810717dc2234001810a00040414c7f850e2d7a63dc555072531a619892f9185314743384c23a36e15124fdc57d0afe27ea60dce9507813066203841f1ca930360d7823097db3a9c5f4cdfb046101be037833297c3065c1744bdf832e19ec7da82e8979f19cc9484bcb83c62d4a5a8c5811fee2d4410d4b9fa0f603da5cece01081637ca512c19714492e5e2df83f4941728d416a82d1141528d651a8a0c9727139c95a4b878afa24f25c1c0d71f652df62be928696f30cc45bbc33700de0f725b3c55d07152d5e16e8f1c96ab19cc96b45338a663bfa5a9d1571fee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab435886af1e061a8c37e915701e6080417144cd89ca13323e2d29506291d464a68b168be317c43a847c190ca2074417926d10ad1eb62a182f905f611ec1b247998f323f242758575127d1e6604d84eb05f20bf449f85750782193c3b1ce4d08fe18a2346c1390bca0a4a26cc2fb05f20da218fc4d9063d13be336865a898b11ec94540c78bf20ab204dc2ff05fa031c75c87bd09de065440886750136139401582f900320bec09c87fb1cbe200426287990ea61e1c30a86110a4a17447ac87db090e120483087dd028e1eac34640c7818e1f82277c09b101106760ce82ee898b20242578800896b00dc8e0409ba71a1fd425a87fb09de0be417e82ff1bba3874262840f080e389462b8e210bce0a2c04d864f199e36fc1048e22898b0be417e82ff1bba103470e44b5896a4e7c2628373100113163b193a30ff112d63fd84c5095a4e4c25a44c5818e0bf417f84c51d721f82373c5ed0c2113163b180c7274613143e283730f811316408876327461b9c3fd84c50f5a0dcc80688268f5b139417d82ff105a41843cac4811b211b9e434837310ad131640885ed0ec616543fd80c709ca0be417d82ff0cea13149008f730ea604c437687871b224a3c8ef8611090e1b9c27b8411084a0cec34290e91bad1d8e3b1839509d60be417e87ce8ec70e5494e471b9b162ef235dc66b0cb512d625a84b310d1132640f8859102d031e26480c7272612b49d5939f047e1fd4404880d27521fe42be84e50ad62902264c0c7272612b49d38167273e204427288090f4a19d40cc84c90eb64ecc3de823985f60bfc79993112729031e40086bb05f60bf49c680c709aa06141ed87f50ff61fe42599074818f1aec9c687f5018e2034408871b272e19dc84082390ff21e9406b8fee8e371f5c06384ad100220349d187290ff1031e25686bb271a200440882fb05fa19cc3fe871b018e15dc2be83d910a11c6e40882fb05fe1eb2063c84f0c5e009c17c801905f60bf43b1875f0f2a1c6c3b688511f5242049838819018e2f4484547fd902219cc25686bb271a200431782fb05fa0bfc3fa8e5f10361d8c3ca871b0ff23d4c84287fc90370bec17e85770afa0f643fc4813897e0efa35dc6bb10011e9e0cc872d0176404a35dc6bb10121fec25788110cea4e8c31784e51cbe1fe488493970fae16043af874f0f3206543de46bb901a200435d88088ea30f9493346bb90e2139435d875127521e9c2be857f10a2205c2579109272d1e9e3d387fa8f5b17ac2f688288f4f21c435d87510c5e204427282fb05fe1e7c25784c50e9e1d7c2f687a70a4a14ac3d5882520c221123d5c2f905f64e823d3c4e522951d4631788110f5e1e7c3d585ed0ea21d7c3a7939c8ea315f42bf87ad21021e9a35dc1690c5e2044272819919761d3c35d85eb0ea2204a35dc6bb1021204e3af857d0afe4ec442846bb89ca32ec3a786bb102617b43af857d0afe214c840881a902713940cc8ee910624e5c40946bb89ca32ec3ad874f03320bec17f93b527721d7c2f4844902861aec06a80d7276d4ee62be857f276f209c8408812a76b139465d874f033217b43af857d0afe4ed47749396a76b0bec17e82ff210a205a40fc57d0b02207a9c6c4bf1f3a4e329d7c2ff18b521be17d82fd10dd3dc67b88ad28d1b1d4c376874f0f4a4ebc34693b381ae03543fc90810fad4ebe0b381690fc244e4928824305361f72965d0810f8920c60cc92ca904b2094295883090b7035c06a885a8f830bf417f87c0904f0bec17f882720c2214a3d5c2fb05fe1eaa947c5ed0536091c308481385f60bfc40990611035397e17d82ff0bd617b49ca47cb9b22139622587cb09c9367e39582ee909b10146f844e5909a13923e9c3ff18911f2e17d82ff0886060c17c84d70f960d940ee83668f971f2c225928f0fa61f0a581ce5f083210046cf486f81be0f82433c3191605218e33d85a090b7215c840881c909b213442d87c3089e1f2242dc45308ba210a426c84d10c6112c9d7484d88a2117c3e447d3909211c442647cb88964a3c3e5846f08e621ba3e5c44b251e1f4423687d289cb216c22584ef09d613943e5846b08d2219c9d78844a763420440c48638fa6114c43153af85f20bec9d748598afe21629d7c54306c9476e2fc8624967f082c65b413fa6b22f5204dc289027d018604d8060827f00ac00c813e87332cac59f839916b547068ed808098e719ac31241c38a1e070a420cc73081e393a40ac6230e0b19ac32c44cd833219f4266875b0e061d54351874f1e061c1403c93af274619f401384eb05f20bec11b81f517c2205440b88412762470240ac02709d607d417c82fb202220549d8c2012445205640a820122ad4ebe0cc82fb05f215041b480790e0b1c149d182371daa205a9d6c23d0fd148362bf920ca75712f49c953a985f60bf498353a785fa0bfc8154aab88962aaa9d2c19901ed4e8e17d82fd26f94e860478368a73f12ec9c94c3388fe448c2244c2f985e30ca3e7c5751df51f063e78eb90f811ec617d82ff028e0524417906110c91eae3d590610f614e768fd87a0a297452c2624871a73a21bc33c8870a73b19cc33a886ca73739046f39399873238829cbc2330fd14e563ee90610ff94e4e17e82ff1d854e462be9296a51f17dc947538f841a40429c6c02705f2006417e80c507812d562368b54a717) (ReplayFast.packedGroup 6 0x160410e4871a0fe476475c486fa65637d457d486d88a6052492582e282130304084486b832201f47be8bce90d3015474347178e2e070a432c51918511cee0eb82308be31cec2f8401980324d6a431c0192525217e00c91d690bb00647b2485b8032320a31cc0190c71216600c905482e300640b8485780322d0a42ac01919c5214e00c8ce08a67006429948518032345a427c0191a6d212e00c8fbc9093006472c40dd8032037208cc0190231211e00c9364908b00648ad48438032456237ac0190de9210600c9194907f00648d1483d803241f241dc0191bb120e600c8f66905f00647a6482d80323a62414c0191e2d209e00c8ede904b006477f482380323a02410c0191d0500b600c802c89e70064279481fa28e25d240ec45723ed0dae74f836a9037129c948481989020db2079c41501e5205e2bf886290230b34608480d832a4baa404c075266d20060cd8ee889cb05ac27247fd851204ea0bcc51d02f103ee09380fa8ff718d494247f9833621f23fac14d17b502162f980848fdb02946f043898b120e223f5c019042a007c7af47e9868e49723f0c46f24ad1f762df8fa08fb7107448147d78a363dba3eac67723bd1f462bf87ae8dbb05a436e47cf87f632323d5c0bb0ad63bca356c6ad036606c47a887df003e078c3d546ad836606c47a886ac8f97085412047ab8362341a356c6ad0f551ed62bf867920123c6a3d5c7d905a61f7a3d2c6790afa3de480842e18a4a077a00fc7d5003e08d43d1401f803e1f5411987e4803f007c3ea87cb05c21e940cc867d0f690b863ea82e10f551f2e11b880a8f6b3f3c82391e908961fdc37f87710e021cbc35284ad0afa2e0c5ef8b871f963b548c985a1075201e418b852506da20f23d8c2030412322a00fc01f0faa1e9442a823710d608cc11a883b0f6a1f2c16682d10f6220e23e5c1970afa06b40d88b8312f624f23e4ce4119aa07fc69747c39aae0b7a3e0c39d07522f9a3dfc0d71a051ef62be854e8f5f24dc7c29148803f1f5411a801e8f570b343d887e505a21f7a3d0c19714d9007e3ea87a1003e1eac3d747b1836606c416182c5031219b460647af802e009406287a509e200a40d681af097e40549a2818108ea3cbc8aa92910f5b0d7c0ef47ab8f421f5400f87ab06ba4d123d5c01f0f4a13c40148025002e031425f929109aa13440c084751e5e455200fc23709ce005c00f854503ba3a5480a8017004a03143d28b93030a303433687eb030213c401480250472133c23b92072521007e3d28b93003e1eac8d287ea8f57005c74a47a9832e2e1a3d0c7d5046a1f5470d82370f411e96074859118191cee39d8f528f4313b42ba81ad036224fa3cdc57d033624f23ccca6b17891ce60ff8dc88d6318d432d46ad836606b482f828c885f06cc0d882db1ea10f462c5823086330c64393873907a2199c21744eb8266259a00fc017003e0242272c253059513662c892e889930b1c16183e58abe1d1a013c19b0afa009a183c0190a7a3d6a17fc61b0ce10bf6210840f1b390bee2fa852285f33d643cd8aab108108e697f82f904720cf459a42f9964e08e61a2834b1ba903ce20c84031be1026e20a841307fe37da015d19905c5009e33d914e8043064c359919a8033009c3d2802b272e03cc272801910621f5a00cc7cb0136006423d880880331fb4013802100320244358402b804e03cc010801904721f3c17d8193012229b437e86af0d6200ac04d84e505f20bfc410884927122114421814905f90bee11c87c3004e03cc33d82e10b2a1e840cb8a6d04823ed496542398f96026c23d82390f9e1f4211cc09b0f9611ec079802709ca0be417f819314da1bf4357823905f621743d882fda336179410942fb81e6139477487a4847300ac07984e50f523ba44114027846a03cc11d87e90cf616540138525275213247c480f314da064c3de40278472136411c8235013608ec3f484e500320f94744873f060e000c2fb886f004e3f243e787c11091009e01382f900320bec17e91a5019a1ab21f2c239046a077c73a8307813617e417d802b05f21cfc93b88208473009c275823503ea03cc2ca808f03b20774081879882f7140c183402b805605ec3e884e5249a1fa407993970f7e20c411d87a082f700ac07984e507ca4e5c3f487ab032a49243ad86790f5a05f40bd82388f5b13940798195249247ac099823b01e61ebc80188188f5700ac40443e581e6139433d924d05aa064c3d8917f02662172015c09b0f5a008400c83e5012200640158263027a1ac43e187b910851ac63d58b1087cb006401582630f9604f41f287ab04761fa416a86b1187204cc3de46b181e619ec27287c926f63efa1f2c263013600ac00c938908f621143e18843027a1ac409983e5108d1eae17c87ab068235b23dcc13318711ac69cf847e899b19ec69340f38136133429f80f305f20bec93b40f381e61fb2266c2f905f6133407992771095133604d87cb0c3e00ac17c801905fe1f7404d853f10bd03ce3e5809b0a8600ac17c801905f60bfc23d84cd10da217435887b90fb608dc1b480f30c361f7609c83148fb7026c23d84cd275a21b2266c80d275a1ac426687a48f9f13944fc43e587ca4eba3d5c2fb1af51ac604d853f0f551ab65d5883e81e7065c04d84e50042006403c8091098a4e8c26687d110b6207442b87b102c6)) (q (ReplayFast.packedGroup 6 0x18fc2794fd790ca3c225fec63925652dd624a916696db103c2128bfc96d32da45ba840d16d93f568289166977b108c5de4fd39fa610842118d789fa735cc2128dac9f8f107c61f48bd917e11c445e4fbf8836107420b8e049f7b219419a4fbb962236541a38d7a9f6b30fc6d684111b393eae30085fd09e53ea60b884a89f1f10dc7b14f8983ee13a4130455d8aba19c255ecabd101935161358d4482cb15846fd85e102c93df66388dfc9ef306347fd81569edf18143384f678aae13ca7b2c02302ad304e6518cad0842304a7afc67105963fcc3024f5b85760b7a7acc2bb03193d5632586708d572bec24241358d5604d27a9c63109e53d364278622980302ec4454bd598024b445ea4f3387ba37d48d24f178cb619ac29188249e1f0da421c836e9e1b386412f82a69dff3ac477d4ebd9d7a19ac39f4ee98c6e3af276fcff305424dbc2794e69a05613026dace691b693b1e0c688231c253af62f286589d3719ac3114e99814a15846fd887107253a1e1a3923a9d0719b45a0865a9d03055c0c64e75884a09dc36647098a161c225f2cbe51b9539a66e283971b7d36f66de8b1d068236d272fc84f105139662dd84f28e1313e43844e4180ba14348754e21a55e20fa70ec637109e19c4763858510a1386e42786269be3041407e818c9bbb22444398133110537668b2825b029a34a26ebc8250cad094e31c8ce083df094c0f7802c9bab4dd44ba4d378c721292694c0c7055a144c2a24d178a0a450a675c55724e9338e79d83c497cb09dc6224ba19fe609725c0cb8117422f940fe8d28974307fc1058ba099c315741c944a3894619c2399c63909511aa608980390e661aa409a4ccd8b6643ea64dceab1f2e0ff2646c209190f081c6014c83987209ac6a14b81970233341028c8698db32445c5820519d505be0b7816b82d600b2617c0af07212b26564927e8eb71d6c8fd4c15a27625da4bdcc2f12f63052629c4bb09a5313625f84d2989320ec614c7eb0461304610f9332981b0d3436643e98b660fa25f3c10703192f6e57d83f897a32f445ed8c6d083e31225edc4070812314a5e8cfe918ed2e1e31b82d90cb52d0e2fc8622964f0e3c1c6855d094d2a9e2fb84790c4d2a8e486844d121129fe4278624926f3a9c80e4689835e190c2b88f3109e5176627b86890bb124ae23b8fba924744e42f34917821e04d22f7c5c1223d0f9e1f385ef0859240e2328a228a1f143c3ae442b8b6610aa0d4c1a911ef11342328918906f0ee475e4835950229fc22c8916905714ec279480f91f2113447b480580ae3a5a3ffc4e30bcd1fde01a90691e1e00d487947e5804607da3efd0f704b91f6613d8e688e671c4439990ee8f9f00d485a47cb8a2a0ce2023c047026d1ed6282826d22150c2688685071f8e0c22331c1930cc51e8e1a9876d83a2148a3afcf0d12461194548474b937e12bc4dd474989d215d2391c3fb0b7e18c432d471f8c6e2192385c0d71fe115be2b784f28de319c4346c571109d199614391dc8bc31784279442f88d611945534283850624bc22b892a85071164551413d823e0a0c09e43e98226103c1f4442b8a0e010c206870a82e7098412e827d2275059e481814f0885050e0b9864122760b1c9998ee11d7100a63d1842b0fb2007c06a81430d5a0b3416e842f0fca1f7c0f1802917c21be478186f104323eac33287ff1faa059c7cf8fd70fe100a60d98029035a005c33b868d101d1c5e31a92148de717dc31246db840a33ba331c14922fd132e22f86f2896f31bc7338c4c891f19e42d0442b84c600a400b813d0855123606a8936885706cc0d684299a86329c1358c38853305041c94143803e198c3e587a30286086e0cc86790dc5050e33187a30fee3e348c984b709121f2c3d181990cc619e400f84f1005206b40d888312006132c246848f0916086c0a1820b040a1f3a0a1c44b062e007c2bf81b3035e1b6c2cf87310eea17a421490c102860a6415784471055086e0cc801f01aa19e42bf90110d7a1a847e9842b1e061d7c10d82990e2d12de3d186630fee464c7c687cb0332007c06a86790afe1d2437087751e36086c84585a10a1a13d43b690af0e461c7c41890030e961a141a184cb096e118c298476d873a0e8481e4749803e1fdc0cc80d50d4a03dc07c86790eae132c65d8f8d232602641cf83450eda113425b87490e223a7485787b48edb03542bf88050eda3c0c78d821b215e3a6c76d48058afe422c2d08e9d1d36426a3e5c01f0f46198c10a8595261e1ab416684f100521f2c16c88050fee1f7c36e81e30ffe2d4c31a84bb06e219c48c884a508663cba419c4bf07891f2e00f86630b2a1f2a331c01f0f46035441a880b0cc61ab416680250362005c41988050fca1f7c33e8fd70fe215cc16d9322906b198c402880b047a1fdc35682cd003e078c8ab8f031f1e1f92419c23d1015198e40581ad004a06c400b80c5127e009400b80c50d5a06cc27681b10c9615cc32a838f09aa41e431e818105961fc43d186ad059a007c0d880bb1746078c41a88330cc620da58bc07323552aae0b9864120fe0fe4163466381ae065c05d8fd706e603dc3318ffd0d4129ae2b5854e948315f42b5893c8eb741c43ad497b997a09bc64d494d81ce00b249bc1991ea9240e220902f0bf60972064c0a700a20ebc064855526b921f603b802c843b) (ReplayFast.packedGroup 6 0x2f14105820d1969398e9498c9c94d314147314a27944e29a2664c5371cbd330e2bf857d12a533062ae885b06464f1a4bdc97b19912f4e2018bd292f7330c2018cc0902320444bd53cb8c8641c29e4ce551d4d4ede191837d09e54aee41b84d4a29319bc8a44f45a56a12026fbd2370059362e95d89a697a33fc44124a879e8a2f442118df6927718dc8db471b9b161c6c54393b6926b24ec49a53c78aba0e2a8dfc55d07210c7618e91bea78b4abc2dd455d8ab215729e1cce12362395a9e0ca1f221228329dfc49507ed4ef6323937aa777021441d938ca77320a47aa86ac9207114c4814d7f8bf24dba2d1c5a31afd4da69b493329c3f2fbc70f839f1c6d4ede6c58bb4a76b494c15953b380064dda9d8cf2f05f1438615f90e104c117862f09168a75f0df419c5369a0a23ac249dd369127625029b4c45326d14dee3358620a6d70f7c76bc66f0cda1734420431d9dae0c725bac3c316ea0f1a987c4071c9d273e4e989cf08b22372548c84107bd293e9b785748997293c54b8921152219dc2654fbf80063d520f7c1b103dd01861798060984f18c46134451832611425c7c347171d388616a930e922f1694710473b8072245a373c6770dcd05ce2e081728213164439d40db81b60422421c603108517262e4937a8adf3efc2b7417980e605e27dfc23f00513bfe0468089011e00a40164cff8ada08fc01484f288a3114467f41198d5a04626fcc3b104a6206a63cc3951dfd31de9b58d968827104c63b4c4b98963efc63c4c4b9bf237fc2118c4a987730ec61b84051add0ff689d83fc98ef106463b4c3b8802106c61d53ad9ada30e42128d98a72b0c246f252a7852603ec14b51ed8b824e5247bc46111ed208e15592a7104540ae8f681af054d37de205902b1bed08767818727043a3fdc0f083710ac54eae15382ad03663eaa425d2a710954ea66cb8d6d0746364a9d3cd8108894e8e00c8624a74335b419e8d7a9cf7269473d899296030964580825a81b3256406c89c895832b0471b539f91c626cc23489d2940f23bc7b98a069a6f360469b500d904211127abc0ad03f13d167a2900d1eae2f42092c12521b14e765a48de7069a38fa8d3d1a713594e5e2fb8626907320e44128ffaa4cf06bc9334d239a4619c29cac5bf02594e4e14982db04c14e36427914b2713190c338537b8572096a057c0af07194dd62dd85e68493092455f536d8c6a19c29b2d21d0ae64d76336865c9d7b4d7475e51f580a20ee48fa535d90a217d439f535ba0fe0fe432050c190ca43029a6c5ad1dc646c29a3c66d0b594d0627c8e40a67b13dc7204c91868e2bba5c5cb8b04023242920c20703f62e9a59dcb3b133d1aa620586a880c70b444c4405b80b649040fd8062a66f0fe417c53239ab62c346508a2f1ac94c3e16889609a374cf45d94cb98ada16ac4278f4d0c8640125e4cd1b179207f465c48ed91da4c3c5d281fb17114c3e1008207191d4bfe7b2818c85f70d6c17d5143804644aa789c8c51e26450a740cf211d011d2e4e084b189621d2a697cd2f03fa335297dc84726c14bae5a8904900360ce2968c48106dd35fe6bf8de909e54b2e2ff85229fe317fc7f84945928a364a1f9c3f302811ce66838739194144a68948a96a477010c9a34ea383fe082c5d44b8f89f62e3a64acea325292e3e01a923a94d329a45c78201040e32526e4cbf519b2081c6e44c8d971232345e34bc5970a08245e24b9b9736080c5d952b3815e05c41c9498f931e34e26f5c48106cd3486061802c848b04146f88b1702f1070e12281c29a27344c0fd8d66997f348465f81ff1bd5439e8739132a53b342c5db82051b2d4a4e2da8cdaa51f157c3384c879ba2321c673511b9596446c574528b841635da942cca724ff2edc1058d96a4f72e341028c92a4db3a6c7268c68936349b410689b0a4db359c1028d06a4cf073492b525d8b920a3a92bc56d104a41c2926c5f702ad492e6f481cea42b290c4fc8a74a4170d741e052078322225a900d2e717d547b67d582aaa3d702b48f651e9856a096c274918ea3bb11c450f42af83d60ad47d582aea3b310ec33851d78ac613ca8d7d1af269a2be28e0ce99077d18563398614a35749ec46649f58a06141c4fa8cee9fd3191c611463b859618ec7f44c779f7e31da8d1c5570ca229fa8cac64b184545fe0538562a2d319bc312463f8c7618fc431515ba6da3b427fec5151bd13b967728ffca2b338ec5a6834b1bd5453e1a58d6ca29319ac8a44f599eb24c0a8a5c84f0c413dde88f86709d9b30e46c78bb71b0a1aa46c943e99872363c6cc8d6d1d9a3ddc1f4451f8a3e188c2fc81ce857b157c15e51498ac63eaa320c6412415451e2b88faa9ecb006c7b25143962e0ce288fc865066e17ec41c42bd857a07ca87dcd811e5d0dfe1bf83dca1e707c40098e88a1df4d0476050eb886e1202860cb17066d42be7448011002a45a419a508b9e62384a840c64d0ce141f692783f4a0eb15b432590719f5619c2834c00305bd397615a8ed09a8b41a41b44c41996235146204b5b96b637f41a68e5ca0d30dbc23c930aa0ab112c97d41679dc2059a815c42117a140365e884251e8940262a98ffd8c7613ca691cffb0bfe13ca551c42518092986691848694bb2a8c46e8a5d08b229827f8c3270a452a8e551846508a6299243bc19510ed3fbe00c92589fd3))) (q (q (ReplayFast.packedGroup 6 0x4ddc43285929c033cc42c94dff8a264dda6f9cf35092e47644844def8ce647526f2c8f5141a1d6c50f4c9f9c6e38f420f8de49833209432d4bd193aa267c44887a9138d2ca631a8c9e921719b45e849099b02337a079cc191211026e04d80f2921337cc2048e0891ff3984700840d1ca11a7e34f8b2908122cca04dc09b11fe107c6f748ff81364c3c6ff48fba63629b22e3c4b113a50b1689d8977058903ce9c080f31c0a100472942c5858a0b0c2e392328e9723ec47f890b0be22422259c74b0966277a99ac40d1bcd31261278c489bc710246f144a187820f4c94841298252128298dcf850b394a3e1fa92af1a8148be335866f1a4530be2aa8c2ea3c748dc12e4def881237ba60acc152151387643284f297cb2f9499a8cdb04ea30725b6c56d1c391f962af82c10fca4c725b4c639095529565b48b6d14aa2f727bcc1892181018e031899a9b1b04642d6452f80ba14342974d119ada10346c74cb9904a1962615cff3051d2f660ff8c2a97ab00548f14ad5847e00a465c4acf980226aa512c5f7245d216e21b8d1290272f544098ad506922b3a409c34b069e2f62129c253011634441ca8813047e28945d589450aaa127442d823d046e4ccc32a8c01162b38643758bb290b7204c6888bab0aaa25141ca849d04a62c5411f802906de11d41b484cf162e4cfc9bb84bb0c9214747d5929f10b6008c0558f789a23289412985951b19289611f80cb0ae6204e12981df1026289411f85951a223632512ca251027094c1ca859503be363458a823f205a029c4094e33897e4d92129c5ab04a532fe5a7840d1689094e29f8252982738cc2078c6288cf11a4233892684a7094c1ca823f150b032c573425383b64a141298a25847e032a129c1db04a60f0c11b8907a66624fa129cb15047e00a412985870a8212fc1df84d106fa120c42b8d2284a7076c58a823f005216a41299375097e14d642b865684a708dc58a823f22c615048998535047a00a4542844b097e0efc26a80a7266606045f582531e4617a448382630a4a08fc30986eb144a304c5318cbe950b4d1458a449f8866127a512ca45116a28945424bc788fe3ef42244b6f8bea2f1a58acb15047e00a465c8b6f162a4a3c2d653138c8e0bfa947c23f0052160c2c28feea4bb0c8c195847e9d7b08fc0148ebc9e9301f40cc8f4910193f4e99983c09f8f054c7e34b6f8a7e2c525aed25d10692b86570842516b92a8e5518b6e9f8f039c98d4c379fa630dc7e38c42a4774a3c8c74daf81560e426c6c08b1b1928ce5198dae9ad73654679923b194d2c566b58b15262535ae6b5854106d20dbc2d38481047e00a41938838a73302ac0c64f0f8d9a329a6b5cf0f1ad62b9a9a5c0bb112e47dc44452d18c6e0b7a787c5411ad60cec2ca8d8d9b2a35b4679934b176d02be70c913b015d35ae2a08d6b25a10e766c6839d07464e626b5c54103be08f46b54d8d9aee36ac1cb8d8c9ad708fc78781a31ad530d67e98c34a74f066443953939b2e44a66ae820d176d1ec66b68a63194d1ce66b98a6319590a9615287b10e713e066508a631ab134465738c77009e3e0258acd11162a2c3c22591290c4e17dc0d451299a22250a6b5d2e7205934462258b1506dd2496894892508ca118c4934b158a7e15044a14769a7260a5a297c7690a5d2c3e58a8d75069e2c3a58ac34906962c521cecd73073a35aa58ccb031a2121667fe84f310b24e9a56dcb1904ee2b6a869ce9f002a43626a0cd8107e909b66a08ca304da35e241ac28f21a60a5a0d4c1a910692dde5bb921aa7c30ea45db53df9b0a365c1ce8d92a7bb25d4231846b11f131de63b8d6c992f007464b53db874236129eccb112367056c61c4ff59e763fd46fd51a3937602ec44851798caa1342198cdf5066142f61de80ca996f32dc6a14b25869e2c9279ec1b11e793f7e19480769cf33d5417741ed83da08c25f4c5911cf203a45f44fb1973630dc20e8d789ba346dc2794d399f560ab2198cafb066246cc28e82ac9a334324950823099cf44847ef86cf017645e20bcc2a902f20a9a53ac59114e92f1e2fb8336974b2e945e38d39040237425e3c20d040a34625d2cba51806080c5e34c8f99a638ec0ff8d2c931f323c4c7820903fe3462647cc8f19cd29d60748230810f021c53a4e6b814e33823f5c1eb0fd5344e33888650c09325e00d81751cd52f060088fb097233eac15446db97221b6c64b4b9b8832106c62149b197b642a2499c1b1234517764d88b9b17810af694a917b023a046c6f88bea854b344c658422b85da0af485e92c7045619c41528f588baf0c2c0618058889f113c49944db8bba136c2eb427384e635729ebc46311b9380e07e8e02a7ab1d242f353d38bbe20fa9e8c0a525bb088c96e53cf9a16365c0ff8ca6996f36641368ca6991f323c1018cb6a48b210478f4f3d8c3220a2733c2d51e79321e2bf9296989732ac6b082731b4d2c6e91b825e928b25146b642c790820f620b5c2c5058e07a40b5484d96362b0a3e9cc87150112de73384b7082e1f4a25bce67109a12da209c413189530261038c089ba749146e94c8da0a24a42643d10914892cfe6438b3f191935266a4826b18894cd6139933497cb2f9465a53cd907608c23f5c7eb07a12fce66b8bf304163912949c41d1c6937264ec845311c5020e23c8082967f083459f4bc59b92) (ReplayFast.packedGroup 6 0xc8e12584bf04960edc256813b17ca2ac49d341d38052092c0e984bf0cb6209427790150d62061435d90790a764b343d1824127e60744191823122ce4afc1e04a0b8c6245aa485c325261d074e96681d30052196c0e881db1215074e12583b714164b340e980290ae2120491782331c0a4fca505c24b259a2e2c5054ad393e62b4a5c5c3bd076a40b4277934e94174b341258029141613bc5c583ad0cb6209419193f297170f041a983d89417074c12583b11bca1202422c2ef03062e1c27786bb108a4c7245dd24117162f220e9c1a303a6282c45d902d090210e497352b985a22632505c24b03a60eec9f988bb83a622ec5ea9295052d074e19d8481259a074c1a9842703a2090410a8e2083a722ec96681b90902092c9b283c10aaa210c27786bb273210d421890fd03a6282c14841d386d2074c1488ff125714e669b292cd1176092c1e085550d7613bc0dc8481034600a483d93f306520c9c21c92b3273237e29f9c1d927e54d9612588bb259a0ec4240826303b607641b48b6988622da2624c25118914b3612588bb049a0c2c55c52b9982a155c9464ab984c64b3255bc2630f6122fe55b88bf157244ec5504d15978635a41008d149c4335ec37b8cf2941714ec1ac92b8930b13bc5c3919e9177261478e824b11760d741af8e7d076e00a40ef82410392306245dc98508ea092c2b28029097e405427786b1030a196c6a0813b0c6e20945438a0b1c420ed49b288ba9c430f046fd82411437072411849858276286a169ce2105a626129e4d1e10316414a966c39506761ec2485c90b090130d696e86709437092c2b28c3507760d741af8e7d08962f940ef92cd043e286a966ce7d0f31310e2b884ef153930d66218c35089615941198a1a9bcb3e540c282ee98872f9474480150092120461a823303b607441b48afb0642310c12e8268988718c49578ffa943725c44b98a1b128d30d624093c90482322461a8975186e379261ac56518860b5461a8bd09887465c4d492cd18854f26256844b262a4e9e9d693c0a72b0b544d252f59ce635e294fced1090145ae31b88348ba3032c3cc424b8496174464585750aaa06e47ba8263019643f45b44fe1a2e61e621bbc41906ed2afe2ab8abf1fb11f963f286709e1b4f2453a4ead8c92216c9bb424b8ba20a5c79b824a990f076c643424b8ba20a5c0ed824b0ba20a5c643c1d906dd092e2e8829703b6174414b8f370ba20a5c0ec857504963c749b790eb06d12da66c78d991b0a35b48b58bb68497174414b81b90aea155486a8029104a432495082910e922da423a8369190e4cfc1258d1296d3032c0dc85750aaa4324950826321aa1d2401481a316d20da4643832908624bf42608a871d992da65b4923701d20902643cbf904812da6014933e943715fc4f99296915330bc7b2929e8ba304ec2e88f1d16d217442b2897504660bbc4b88ab1031e286c4548c87128d27ce0ca93a6824f097412d81271c3122a645487a713e52da62e890d50e9200a45f28e891cfa01242ba90c9104a00542aa936f0cb63ab4302802905de3c740c081db09820dbc2198b689d5b0bbc0c0818303a23c322e8cc8b1cfa17449d6896a8ba3322c2ba8e89002a43243a485d11d120054864874903a209049fa8d191fc2097a2e8c25d25ea3ab47a08a0b1c4217449ca53f5838a0a9c0c58d18a7e7076c1b44c8b819643243cc4b85838a09023cccb8519161e629f8ce2112c51ac625d86b0a7df02ec441422f845e4a029f6c229048130be6179399253d4fae6148240a48349045e453dd838a2bea558d3dd156223d2645c207174707ec5d14b85970a322c1008cb49a1f07540eb8d0ea1e310348784d119a2236626a7c1130222353a9f4cc8909014cc64ba9009a6623642139cd9904e6329a596d00905911a7e34f8b2c80d301a40e753e7839e077a9f2cfab10894f8e0eb8afaa72b465c62150c786d242fc0ef4f09a46e09626e5c40b188936fe8638b44917737146e58dbf1b82102424588ba980b47741ed4bf99e123d8c1184295802a015414a48eb8afa15fc4754b89980a2e2485a8bf89ef306147bc5381864616341ec536586460f6269bc4e31a6d422e1ee83db0b1a0cda725ce4b0846102462d45c98b924b84845533f929a396e42083dc96d72dac01c803f17092dae60e803b16d5392e6328e350816390a637cc6f1cb61044725531b9c6e38f42048e2ea45b0054916530f929a0f7a97ec17116d141760d8837f22cd249e9ca8cd288db4174236846f124d48ce8bd90fd20190dfe016894d06fd402e28e900a95b3484456c8a6e991b0d6464651dd830a13526f9c5eb1bdd352641f90709863190c6114ad98ff2153a132cd4904e20994618495f92be233c35f897084d309a497a4ab1a3ba25d250dca1b12e12a764858d229437286c64389ec8b3f19cc2cf4a5f9b0237ca306c18509ad175601b804115b1171e91793b2896718342ea44b1896212cc2e3426984d230c413a8d5484d3099c1348c6491772a7445d8a5f0f522ac2587cb0f25f947661338c1ca3ab0f4c1b44e019c0219c24a6c0e3129937b603683de969f391c6f6834d169d450e12a8f50a27706649c8504f87be038c94f43fd87fa3aaa730d23726391f1e3e3913e9ca70cac9654e5187ea3cbc8a1924e99d348bc2224cdd99ba10346744e0982f6140c8274e058c92)) (q (ReplayFast.packedGroup 6 0x3c72941c1852029291e0cf8a472576022a2b7c6230b5a17cc2fa856e90d703542bf886aa3f3114c61e44c58bf2131276ac475064218341ef4d31832201f423986771a62340a18cc0d71daa0c64350454f8a9e1c04352872f23f203da898c3212261489e22b872ca26319bc23a9226a1c307d43e14f7188e206547b8815e8f971f2c1b74ca384b2096c0119130986b30d46514f858416329a61ad28b17692dce4928d9096cb378461a4907920e0f0a5b1cb6516e607fc5b14e85902e3e148234dfd8d1a15c49d14bff84c62f221d1c3a317fd300e84b90e087470e8c9418dfc81eb3a1407a43a3874a0e8c60154079cbe1512392c27b0e494a260e88252982b4a041ee493b89e624ec8c74bdb97b63052039c43900e537b685f8ded039d0cf61a5833ca05f06248174bdd83da20e259cc9b5111626b43d48998867b0cf459c4a839506291453d87a911692f4e9448bd317b92a5e25f8c188e3b01fc38e91148337066c47c8193141d157e2af81f492432a5c2398920a2e3199c8b846218d5a18849bd868d0cb150162bf893ca6b315d42aa9244a67b1c7c72552bba5564aea986c3bb0772197a173c3bb05cd4076052901ca3cb0ca48f24fb58a323e5a725c33508ea0ce2430c64b0ae2348a28cc51910c1055e7258fb480e701cc0ab48ef8046093c8b9419b832a066c477498b93160b444ce51e590424792516c03326792466240930d090d052e5168919029623f28f3c71719c2195a6b8c43b0a3a170c3024531a3ce14c266ec61f1e9525ee1058d0087ff0ffc20a8e3486ef0ddc66e897a987730ec6b84bd3a6b22f4a1bbc37712f5500e43283369e972d9c2f346159e961852a00ce6105254ffe61c8d6d081e363a95ad2b51da14ff671f8b491c2228bc66a539b80ea0d640ef4739a7361ce29fdc4e90ed1496e11f8d25046a1d1a788d25b052d27d64fa8f10a7f30d748c153f58bca4be2408c81127e94fde6af8d69081a35629facf5127e14f9e70a8b4d19b228bc72253a79a6a07fc66d4b2d8d5a2cb29ccc59327710b0e3e182c29ae708d429c89171cbd30fe6b982fd187d4d9652491f715192bae1068aeaa69f4dbc987c64b1eaa089c70052ff8c6a493a97cc6ad18313e264d991f713310afe0569237057e3e22973d22f08914b361a08c54a5532c3c84b8238a4f73084375524185aa2662919cb81017e0cf41a851d983e61384902431f863e0d441a08b80a2d7192c25251179f4608c453a92f88d17140c34542d385a64fc2873c4e30a8a4f9a870cfa303bd33be27d84f709ea33ba865c52b19093a8e86a8c1894d308345c646878d0e49ec7518686925f06dc34a8a6890ef063491b892e84cb099464e91d919691fe63fc88769eaf1fe47ab8191115d40be0c5812d1299406e9998a26975b07fc5d64f678a3a0ce27abc7f910ee243263ccc79127d059e8178166855f192c2b8907109e60abc9544e519ca21f1a799d0d50c0a293a4eec45913b93b7e0318f8090ef066443b4ec7a6de3872075c0a101d5394e2a9885b26dd386e6c08d128c03180490f4df9a33223526b7c40b1add37669b78e0080d3432c0344d898032213c90f4cbd86a60f6a0fcc1f91eae02a497f48ffa01209cc4ba47cb8f960d9a079c0f311fd327e2d58e1a815702ac5484c878a8618a2621c1d703aa0dba5e6d17b10352b6602a824c957b0d4c87340af9d6202ba4e8c11d027112de22584b6925f02b487040e781ce406a1f9c16d07e507b62c68e5281c303840f6492d85b2445a084c0e9021108be2ad822e924f06c47b34413882627420b2c1b102c9242e2e08dd8917f0cec79942af83620aba422c46f15791f960d78ec68af706cc76f424985b609222bcc5790af61d72354ccbd179910be96e87e48647242c125832303a600a40e881db085e3c5445f8323108a092c493830b075a43f4217890b03a63c540ed84ef0aca0bbc0c286a8908b0c8c217890b03a6092c78a81db03a200a442288bf98860aca422c90b124e39f41488323085e074c1258f1503b613bc1d6856505de21140c2812b0d530f7445f442f8496074c9a2824b124e0eb41208ea71216076c185832303a61594014842f21fa22fc15986bb246510be1258927075a09047538565085e242c4938e7d0522092c1d682411d4e076c0e8832309de0c2c1dd81d30aca1aa468f8977117d1aa61488263185204ac6cd8da11b122eec3548c3c917f402498d88be924f242c0e98c869217092c485830b049a249a217ca6f24222b642be8929085e24bc231892c97170acc6c84aa1a17e0db254fcb871fb1249e125890b0616074c9a28b8b1b21242e191824b124e0a5c147811f108a249c14b82bd0496074c1918927078215541208297051e00a4126917b011a0dbc29d81d7105613bc946825122e633c411881891bf10dfe485837e924f074c191824b268a0e544938ab102762f92493cc9f1896249a494c929153e1d6c55048458ae2211268fcf970c6a0e0c8b94cbd9a3e07f465e4e0597ca2ac2191c1d304960edc643832297172f24558432384960ef40e9802906463c541198b8b052e0a3c2b884bd05de45ec4bb8183209233a46f2c2b311d92f265f287251a8d2e2e19181d304963c541de813b17ca1e8e558910486470c8c3d1808d04991e8e0e9824b076e0c8c1478241077a00a41b7853b0ae213cc7f982230f31) (q (ReplayFast.packedGroup 6 0x2a640118b431c9a4b0c07f40739fb218dc999855700e6412c54c81b1033e0a8c32d8d491a5a3ad430e91b7273224dca1f4d499fb22a6431b865b0aae07d400d8013143d0a8e151819f00e6155c999904b0fc234b4864855703ea02b49998f871fb2006c009904b03624d841e0835309024b9c50f8977157d34b690585749513439c12e4a1f8c6e0b6c96c894d9d12077a3f0c487054701cc7ce419f80e63e7454c8fd90aae07d40569251033e2d0c0098e8903be07342ab81b109e6095494f419fa09601cc99985570aea482c7e481b11f563f6431b81f500364a040cf84e304aa4e64768908a833f06c441f89271cae145c35540738aae06c432a864900e63f6455f82551a92155c54c807303ea195455f80ad033e3f6412a801305463a5c1b486490aae06c470e42a38caa412c2ab9281153201cc0fa8abf015a067c5448a60833f077404780ff02aa0a8c3118482820f48bc427848480e719542ab81b103ea3f649998abf002601cc7b2819f1d2e11fc24083f9011e3ae4260868d27663a242a190c680e719242ab81f500364b6401180130caa2afc9998a99036215948bd8e971a5a4ddc9d9857704ba3b8427192af0e922a5c7449307129a01cc96d810703be2f942928965062a288447a87e1143d34b62ab81b1245d2a6654c808f0aae4324081864f046a07d4999801318352fbe2dd85c116e7088c55f4a998ca2155c0d88a990c8646dc27985c1046a2afa54cca99219216ec34481b10aae4f2c328823503be2afc0fa82810046097254cc65121924b74111800300262afc74485c10d12077a153c1d70b5643542a181dd03b64a848648b7315f60a9c76f810917f22a641b38cd31a5a1cdc0fe8bee9dbf0a9c2d5901b0a8624946c882a783ae2dcc57d85ab0a86076c2ba855309da3bbc3a4835d06b20b1c1538f330482120431e8f9d251e19543278fc504c6462c76f4fc5827650ca799cafb090212ae9328f1c854f2bec95090c9046a414c0c4818503160a9c1fc84ab1e8a1354710c6550c9e0c8a5b9c1d70b56150c0ee81db21922dcc1ae83591f8a085479984271c413cce3a48f329edf11d47b74fc59f8a08ec06589809f8b09040768ca719e635b47738b1096e716ac2a18fc516e6406e78a907304813f160eb85ab0a864a848648231030a135c5b94c939b123d325c6cb8d1926080454d4ef1904a348a2c9c5510b253b4e80d83c29a5f1114221851d06692bf65688afd03fa2bba5f8cd2f17e139e607c8ef1091d30569d38e488e7700d401f8ade821f043c87c873a81ef06647e280f6958b00bc0628ac4812f16341ec83dd030a145404b851d182a4e042c683d90656145428e9372982b19c4311864509a9025e7538c15283e16341ee80e307b20cac28e832f1e3e4e047698e792642025a73cc58d07b23a9c78f83dd030a1474a238e790481511e2c68ea707b24e0428e832b07ba038ca0f8c150ae63b4e769893f1eaa11f4476cbd711d951169bb84d4a83f16341ee818509ae16341ec832b2702120a60ac58d09c24ccc60a53359bf61fea89bc7db18dd3e0e794935f0ac51dce02281031f051a461a091370d221dca49bc3d71d4e33ac49b8ed70036507a341c05f0d06426a756cb0f1d5a46926ffcb091bfe15125eec23f00522f7297acf311bd9492e42e825297fb17ec5fe51179da215ec57d45bd80ea148419b8437066a06bc9b784f30b7a17047fd8591101101be7d18a7500de445a86bc82125cd306629c8c189ce706ac86b42a99ec60aa26d6d0bf249505460a882a69b3b367497a8dac9b3b39cc99a8d9c9ce739cc6f144b5869613fc25a5443a0024d74414507f8cd619bca0c4c31a0fe30c2a20c16707f12f4e0548bd2a87f0f6411783daa87b087c0ef441198aa104470b433f8d0e2e0419f8350a877061c7ac4137823a04da331c2d50cc550e6047836e9857000c6155359847e4d62a1bd35f27191d062aa8740a86b420c3d8543397ca0c544b5543182de38629edcd9727b62edaa17d25916865002a16c4f31076038217dc66d05f63ca2926c66f0cd6004400a924c9ecb3d9496d50898cf617b484487a0a857218c74d5429852e0a3c026890ea84f3d4c17f54258b5608fc01494250c9e15b48a554258da608fc014856d0c92169c691513f9592471c587504fa09e44fa220d22f08813d4e2a98f52a847008c00981e918514bb61d392eca84320247d1541f8862425a807c27721690f3e88a90e92232426c1e7900e86af012c035835701211d061d68574885b0d5483641178e8205fc08b842ca5130764944541d83a22f9e79b825281ff03fc5f3541b9a46500aa0cc67105fe4064413500da032179c41385bf20193e569d489249f233e443d0494d929a3e52980c83b260132e63568539197103de07b93a51ead37463228dd08c1f19dc307479585661e52a0bc7ff1cb150562f28482838f071c12054138482089611281dea817195ca05940ca79b06b412081d127995046014883b0481503e0fb84e10ab620a2a06ce9b0cad502e319863110c54186198906097a737841178670827f2f4c09f540985da068a494c2a1039d1ea63d48928a0ff190c2b685a51ba316ec6e850379dc241fc81b53a3a04e0c32898c65f1bc2195a786c1d51e193b568988ed4a49b395c92652bb83ae094a7c5c75502fa3e2a09ac5b5022204d2945d0790ca6) (ReplayFast.packedGroup 6 0x12fc26a8185030615cc9348fc906760c4c01592472306228c014879904822e1416f8a09055d18ee8388e010a3628dc41d82550c75228e25f84d1212a12fc93488a311ea0b7c31b8657075a3f242b982411d4e13540c281810ae239f4014802b1aae282427985c5261e077a504c58f143523d67e48029097e49a432f8a971c6613bc12084d50392061478b8a1b06ae00aa451cfc9005212fc93488a30cbe2a5c27785ab033e145c120938509a9228e73e833b1f9200a425f926905be18dc32b85ab0c42112c8529083099b28344518a2111ea13345044b4fa7920902554c97702ad29de32b86370cbe49a416f4a438d1631bc632840918cd24e657f80351a95244e04b90b126f9113e0d4844f08d21174554444f889e24e234fc34f244103ce0798a87206a2d3c34f834d1bc64e1a0a5c14b14ee290c01089129bf30db48c14dcb839e384c082916281ef035c07b4dc1a7b236426d3cc912381368e1a983be9b430a141774bcb8d1a3d524c3c94f130e2f2c4d64d9b83223f426b9c1271ea135868c183c48bc3064c803454f832e15f406b854f0f41162e2c585e09a9319ac7724d2d832a27025aacb550a5645c24f6c23313d9347e2f184f288db420c8508428810f11b404347dd88621f72657d3b71cb5006630c853926de006264fd0bf1d823d8a648d051266650fa646c26316be2f92631d24112c9312674a915d0789215e42b9346987b015402683c69127224c1bc46b383221acc6724c1d907e4962007c0990a96003a609c5010f212ffe58f8df897fb13e4812453180ba00dc27c850d069a14c25f7c43124352f663228f30978f327c41782fe87fb059c1fe4503884a140c8a247618bda1d82589c43116252dde020842502f52c4e9df80232061224e24483fa8f3f224444388951136225c3cf88928fb74c443c691de8d1744dc3ed84230816393a0bdc68b02f51c761a3805f0e392bd69668ade95df37ec99991bd1fa9143e179850e8f13176c7b58788819b013c0664aeb98c62f6460e473b8e7630740198aee957f2b1c5758af4955708ec16f4a9989e620949b7865c952b0ee40654a1f84fa4592259c4e9096524de3288bee92671ab4a1848ff804a50b217bc2f71ce5206e0c4943a8ff306c498047e18bfa4c5a108c4f104211f4e0ee92ba8f970b647ff47bd81c632ba3b7cf5709861fe206dc08f01b503862c580e080e708fc03946fba2462f1a36ac44b2769167e0d98c48852b015c14a449f893e43ea1d3c3a7182512ce27891ae84af13dc259421189c62ff20f9c51516ed05ae356816a83d3161c9ba412d8032195a056c635265102ae1c880ab071500ae0398557036204b43288643015a3c7401540ad9b123c74120402b80564d1403982410446120c2ab81b1015a348a096c19f0aae06c47a693450056155c0d8812d245e120a0e3ccd71922332a096c073097e41e401580ad0482088c33840ad897e1f2a015d34500e611ec01586430c96074a015d0150302063c25f9079268a11d423d80730aae159401581f31bf64cd475380ad025a2f446c5898b0f7a267a096c6510b9e45cc01183f722f637ec2ab81f31d4e41e422581b10aca04b47a08d8b131615f4169859f0bc61dbc2798787243e17a4748412d9b8a372c6e040ad8cb60b348b9802307ee45ec6fd855703e63a9c039856502ae2f42015c19f015a0eb4999836910ca249c01582231b0100ae0cf80ad075a0da4432892700e60ed405890150306060425f907903c215948aa881b09420c947fa8ff30b760b3416d813b025a2a1c82e8059036a071c015899e838f1bec36a8210815b12fc83c807304824d1425f8073033e1f4c1e08353061640540c2818320f206c40f480ad005a071c03b40ad897e4d1468f90150306060423a847b015a04ec12b812d0446350212bc073056a095c2f381d28fa7412c05292e522c63a9c99e8368833f12fc9a2839500e61f4c19d835d033e18dc8db89270fc2482c95f904b1e72088c2dd94348fc312fc1ae819f0c6e46dc493901503020d6423a933301620ed48288c8d10362aac2e18b648fa712fc9a287d308ee1f2c61147d3897e4d1403987d30ca2192c8ca91b70c3a3ad449387a3056a17343f0822326651f8668f83f7002a2f5460d47d3897e155c0d88e83280e46dc3e5c6370f4745cc767819e8c43308c8db8dfc815b008c477913922e501ce056807320e502b60398a990fc202b2124c62911fd02b63d18003126601cc2ab81b1046a412c7ec9333157e094478f84f326c202b46b981db1ffa20ac5eb9104815b06c42ab893300e608d455f87a31fb20944279800321924ccc78f824903ea008c00d80132096067454c8621015a12b41db85c71d5a0acc3e5890f27621f4a056c62126c202b43fd8023002624dc1598f3f183524de6b08da71b462c4c8828da1177613dc018904d187a46241fd8d9a9267155c8f587a3046a3f6493a91388f4708d482593610f4601cc864855724ea3f649998655126607d4009801b209606c48158a1f078246541aa85a317151e8e11a855703ea008c009904b126e43240398a9903622afc12e84e31d122ffc6fe87a2926f43240d892fb0aae06c411a81f51fb22afc00d8023054634e23f0c1dd0c52023c91c4073846a01ca0cfcd1d152901ce039808f033e1f82151ce6f09e6073412e419f80e6155c0fa81dd015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e22592c5c104fa097415a81b31e460a848a48e6524952b7e2e0827d17aa097a562c6471cae21249e14aa98b8206cc42091b094e708840f8468b8d161f4a50cc9eb142e22844188a18920708fc014882e901f240c407401f842a007c41d4a4384464b1a51bc83b105e0902510c6470ce124262f188408f7b3afc9ba468b8a820c32320d0f707ed170e2d58d250ae9132e2b885730a2a501a1f9c323090d0e1e86a85451ea63ad2192c44b0c52250a02cc5a7047e00a42aa8f55109e192c69190750ca21954166823d046e16ac51093330b86219470d90bf1a261f1c2658641070e0fcc253818101960b7c26a87bd0fda01641868bd708fa0be45608b0f14e5016613180cb00520c940b886f5005e01641a982b30d16468c5c447bd9dfe42c2265c5551dee0e44009801b1d3e500c129807906b6134404d82b31582132a2e1cf550caa15543de85c30f8e0f7c0c481411b5d1ef611f80290aaa192c32a90751eaa288411b823d1a4619440558e510f7a0f7c0c48141121243ec00a8e9f21c24a241494a21909e348c7f9900b07f203ec25380aa9437190c5e34a0d825a190c75f466185121ab48008660941315c470e4931850e39f224bcd8112123cd421984970ce121de23b86f288df00f427f911081672314059445588de1154498485780e2072c43b48339fc22f123b6d3470cad175e82882408b0742ac3e945598f2630bc38d453d8f424adc8c94435832e2e7a19ecb59086a0d2419e4435886a0d141a18b2e886b2c946ed430782fa366a042c53d010a0c1a157c0cb23462eda155c0bb176d0a6606e830c845f023c2eb41e9846a25520e9cfef1cbd071e3388635278d05de21a818c829f11d4839412d8ca21ab46184121a002148c54c40dd82423f2401484bf02ee15cc26a8181025a0c2c9c588331c663b8c90e80dd0c2e071c0a09167055d04b625f817709aa060409084d10ae6053c7e4802923063a541e28013025a187c24181d301ba215c6918561127d074e0f4861720320a62096c121097e3a54009857323060f1426a81811f9200a490e9347269a16142c180dd22aa04b430b4177829e048425f8fc903a6191c32881770eda0c2c80a883309a206040c19095038e178c13e822f03be194425f83c50bc613449c586471f9200a49348f3109e615645c28f6e845f00a41d7916303be08bc8a482aa838f048493481c71e4e0b7a3b6d1830ed9240611382408edb04840e981770ca2053c49f422f9e624b64279883b0ac505de0bb9095268905de09081d30ca2191c0a78fc9005212fc9a28177045e4c4ca0c82db1bf60abc61181de845f074c9a28177029e12fc117883303bd08be3378e9500262d920bbc76d045e05dc51b8013016232f474a476d8242191c79886511f9212fc2dd8f3b1ac20abe1858eb70789074e25f81d3055e19743198637231e1c8e6fd83c4855f12fc015909509a1074e0e9814f24d23f2412082af0cda4a0c11842af82423f2401484bf0cba15c46c484d1212a077c4198c3083a704847e48029097e49a41208227039216ec41286890cb9071e0908e952716179a0a7c1211f9200a425f80571cfa454c2f19247202a20cc26881851c6642541a9814f20024d743b68a98829f49a47e4802b2799048625f812103a636646c984091b1d04860a78573075a18f40e98121097e13441fb8431180a11d486c8477161241b49238723059a0abc21390950776159413192691f9224040e38b38920312fc2b9802b120212fc26a8181030a15cc01580b31f922b146328505036e1b0c3408adf18c2426c62a4121897e074c0908d99127730e42118d92920324045de8bf6920307f45f884231a69053e7e48029097e1c5c32b918d0c6618c459490d9002a053c74a84751d950abe49d84bf055e20cc74a8015212249a447a83ad0ae600ac26a863d03021c8c4bb87c291eb197c96886568d17290c345890118c90abe15784bf24d223d480a84d10302425423a893b07f22ca432d865700561f0a49dc1d3097e04ec0ab48f5855e074c09d84bf24d20c4c47a86370cb6195c1d6802b09aa18f40c08aa90f8524be8388ba091eb49a416f88f491472d8c102820b181d21f63a6892e826b141409a47eda282077a31dcf430e7d14d6346873e83a714d41578fc924d2074c2b283ad11ea0b341208ea717a1074e25f84d5030a14d415781d31f9200a4934865f0cae375c16d863309ca07dc3f680b1078914d625f8fc9005218ec2b985348c7712fc419863b03a63f2401484d1214a18748c192471d2a0a5c00982db281e2602419c35d09a118ee25f8fc9005215145b385150c764774548463b8a8a145c9518b671a4a3f2401492690c762f5449d805127d518ee2a28517184618d431b92a31f9249a431d8dfb19c2004c01193ea8c7742442a284bf24d23f24419802b09aa0614272ca0904810abe964921c83a73f2401484bf24d2228c2b883ad077615cc26884d50302060c0c28a0d228e0abc185938b197a0d4c1af81d30056192c16f80b309ca18ec43e42af855e26ba506c8a30ae60eb42b282af24d23f245068c6304823a9c59c4a0d897e228c26a81850302134473e857324d23f249c5835d08ea0d7c0e9802b0c960b7c12081df1412089c7af48a3897e29da157cfc9005212fc19d88a31d2a00541578657231a375c31b919f202a060c0e69076855f) (ReplayFast.packedGroup 6 0x25442c08f2b0e1606f40f081e31312352404282cb04860a6c4bc8ec124d6095490783fa8257266c0799199010a19dc17586ff0ee21c04397888d1daa26e406b84270fde1fcc4e1845d0afa418c7d29151232610d42a585270a520c5c84d809924aa1c5438989790e42137c315908881e7053c4e088d9010a1d6c11d899a810b021426188d91a5a03cc19780850256270c33c823b046622349608950865f03cc04289f9133504ae11e8467010a266c09591f7059a271416a8ebd12cd0c66428856d09c6286c7a6412b938a112c23380850c4e17dc3af40f39dba02164e289c10256236411f888d010a26ac03e81910fe213ac2258477137626f40a483191372161c2c28ee30ada0c3472f884f26ee40147148b290c860cbc07945858a663ad2275c08513561fc423384eb0b0e1614186913e89d716b42b6938c810b1fc423d84d1010a15b42d3884f26ed117644689c30cf61efc4dc412b938a270409589c3255626ac46c86e11336064c53886fd0e021bfc357872f0ee249cc4de814908ba058c03c84eb0a4a08d4523895110ce26e2275c817046a2542095c9c1138a270c446812b1356150c23d8c87154e26f446c85e5137604ec27591f882571b844cd867b11b21fc435988ff12a2242c693897925de17e429c8625104a04aa485c469137523fe46c807d0dc2266c33d80d51a051ace46c86e11336112c23b89bd02921aca370c8d9034208ec119888d1e3a254416682d901aa262436e81e3137e3c6c62986e108f61a946cd89aa90b320c442bc23312a11f4e8cb910912e11e161fc8afb1dc11d162b881d28d1704cc4b245a9a102502a07ac0f50e59160e3a285bf24a515065f381de81d701b4075453f8a7e0d2c1a48b608a7f381c1a78b3089732b5c56382091599111e1ef818b088d119e34585410b0614fc11f802910ae250c369846709ae13440c1818509721f4c2d48e9507562164008801507ba13a41fd8d2e88cf1e14233892090af215c3e98541106e076c2c185ab165d215e3e981db046e15042c185ab061a460c1e29333017d1a2e1ca868a8b07160c3e9469d806a1a72423d0d921f610cc42345838a7e15042c1873381ba121a251c03f201d127e24f90fb21b21ccc21984a28203473402293212432040479048478c7219c241dc06d10ad20be30f8b411a4a37423fcca43233e008c539923684fb029481d412b8bbe20ec72b40cf8b8209f42f3812b04fa170459c882f0256033c13e85c1036650e43fc90a105b228dc2e0827d019e04ac41794390ff2097432890a106de007416c8653206e23fc510836526aa3b8c1e38f0d04811fe609580cf0ff120be09580cf0b8209f490186530ca2191c0d98b250bce023c3fc91cb04ba3b8481b9353002a008c00e8e9f1be20f145548a211d7e213c2fa93af06d91fe613e85c10bdf179c2fc8b390c4d04ae0678ac50b82194c13e86470ca22d6472b81b3105e20ec0958ec10bde0b344238b251d2a4bdc00a81a9089e1cac23087f912a9211e329864716b209f4562813b1cae033c2e081b3105e20ec0958ec10bde0b3425b89550ff20b6497781d712151fe62fc824125ee297422789350c4e1494742412b82563aaca208fb507f517be2e086470ca2194c13e80cf16b22b1472b85ef0ff206cc72b88410bf2480c5cf80bf1712460c07e818302aa211c58d8fa126b64f1c5494b9f8bf2076c31347f996b2191c5628e570bde17040d9883b108220bc32880cf04fa23fc05f8e890ff24b8c16c93cc8ff3170413e825f002a454a2f7c5c1056a17bc01187f8958b194406785c104fa480c8e590a104ba0ad400a9153158a2e2447f80be971337c405f4ac596b2194c32386510b8209f412e80151d2a42848a9801d019e3b848e5935328060ad49018ac525ee06a46f89232958b194c323865116b2033c13e8ee10b82472c9a990a104ba005474a8cf9096e454c00e9403056a23fc91989ae84531b4c6c840ff9cfa03fc0ef40cf8ca608a47ce8ac5090e170411486531f3a2b140d98b890c8e11fc3018a21107621040aa823f04fa031c830886f1e6204ac06783fa958b08a45c485c104fa480c0478ac518fe37c414f81df0b824dfa562c5c104fa4dfc114808f0ca62e242e0827d03662e7c12f9379002a008c00e85e70ca619443238e5710922b146a283c51d3d2e7e11482b5011e4d845c4865116b2031c56fc1d1127d033e0678f968453194459288ff171209f432986470b820f1c56f8e89002a1cac13e8e89002a17bc00985c1240606cc0e8928915f609049e690e51fae18048288229164e475a56fc27d0ca22b7c2e0825f004623fc32381b3127e07dc2ad941895bf194456f4b8984fa42842e0825d002a454c5c48651056a24fa5c4c5c104fa472c90186511be223fa5acc5c104fa179a592c8ff04fa194c2e081b3164a097c12d9379002a008c2f38e9f158a0f12597ccab1b4a082c5dd4b2584fa39f456fc2b5127e23fe13e86470b822b7c16c8bd504ba2c945c282410c022cbc47f92e4965f2f548b180cb0ca606cc597885d077d2cbe13e8adf17aa0b642e0825d164a2e1415a824114ea458c0658c7f2406194c32382cd077e029c5ac8fbd1712134411c944102ce05049e18b2e971333740ef4b5984fa17040ef8b398a86179a592c5c103662c944178a20964b191c56f916317aa2c948924b2f97ae)) (q (ReplayFast.packedGroup 6 0x193c1688655052e3cdc2ba855507360212402c0b505a2084c32a864f07ea1dfe1258ace87eb0b4486a80270caa193c0768073033a120c240808f099e23147898e1906d245b479b8be515e64fc499142d187ea0b442b686550d5a1924802922f1f56193c01383190ae61dfc3df8297051e45b4805811f20ae0da23dfc1d90ae650723bfc23f102e04ec5f2842ba7de02121fac56d0caa1ab43249005245e169c327823f004e084c1fa90bd177e1dfc2158bb9092e1efa215c263178613dc2d9842b16f620140ec8bb5159610343c4442b84c62f0c0da842b052e45b45da477f847e19543278649217a2f0c1fa856d0d5a401491785a7004e0c6440b8b7b027630e424086b11a821dfc5dc4817900a4a221fac2d1049a36442b686550d5a1924802922f004e0c6415942d18ada19543568649200a48bc0138319045215b432a86ad0c92401491785a70c9e009c18c8573047e084c84e82d1217a2b3c5e18bb5177210344d742d19b023504867863d08f9009e2d58026829f10340bd402787ea19543278817064619248db8817046a0fd432a819d004e36ec225852504261ab43278565029e0b4445481db185613cc2b8855517560a9a454c3bd259d0b462b2852507ea205c013844b0caa067411a814f03b62bca0a7c13b052a30e4931814f0afe46ac0f442958276465c61c414f9322064c35c8997029e37cc46f4027902e0fd432a864f0646009c2bb83f5049a364440b85250caa15940ce8a6f24221ae44c8402787ea09346c888170c9246dc29286550d5a193c9bb88a900e606740ee8a6f24220acc69191171ff641bc2b892b1004e3a5c7ba8f37052a3812013c3671aba10ec1688b191476009c51e48a987ea388440bc54307eb193c32a82130c9246dc2a28607213a0fd461c8d991ada4c5452843f587ea0e5484e82130276098c0ed87b087eb19248db854507ea3ad42d2c5a525410fd632491b70a8a084c3278d910de6052c0d442138c920cec109892106760fd484e84bf0c9249dc045881710ca42c48e384cf086e51149b785870ae90fd619d83f5213a205e5908d9087eb4194109c33b042607741fa85a50676193c8b4909d02964a841ca83b1077a205c19d847f084e489421883e8902f45a419d847f027648941318b6887eb0cec84e8649236e195435693771d6a397c2fb8d910aaa07cc9d042138c9e188c84e83f48297193c84e814b0426188c1fad27726e2022a109c14b213a195432786b110ee12fc32489bf0b56032c3a492a107ea3ad46c88b1923462ed41a581dd1595052e32a8f1d097e1ab40a589bf01962b3c5d986eb16da15d48648fe50312205a0a5d09d0caa3c7432786b110ee12fc356862924b22d0c18c844b099e350445489af062a084c9678bab029526fe32786490caa1ab411f8749183a3ad483949bd8a724fd24ddc13b187126e688e829312e9266e1da8eee93131cdc1b74979809e293217ecc3f05fa35ba4b3d2250f6125461ac92048bab010c2ea403f808200fc8f7493589c21512495ceb5124346dc2a248a391462d8c61281fd1859242e8498d16885f4b6c21748ff97722f0c2518b7a91b31d0495083d891af342c6cb82031ab90ae633882b9233d22361a9830c90cf4ae44cf48518c8616ec50447f38e36021226bc1df046a1fc2126c867188622343f9886706ca214426b81a120e613440c185a722f2076401488d7011a15b442b864906324ddc54e8d39049a2194975900b027620446ae48d7846e223683987f309a24d1442b86290fdd219e4288859951e1342428d07300521fcc1b6836f10a213442d383b726ee147411b92571e6e01a40ef485190a203749504851a0e63c54120885722f2214242bc64f09a1214683987411d4e00a43f98323229624ac9bd88650aae2fe23f9d3450b5641cc86485750fe646442698185102f09040eb83d08fe741cc2d585430fdd1fc67b1843b193d1fbe32786550495151623385448ebf4c7c3af918306ba3b2485380c106c201440ed82bd020a03f497b81d7052606cc91b802d23ca2e2a3dfc3f905211d7e3af8403a61a429a1ffc3ff1c62100c721475f80a22a545ea8f0705ba3adc38a81d7231a30a238ac46704811c4e06080a50142139231fc63f1d691c2e5ea8eb718511b860cc8e7881f3035407c8f7b1fed1ace28a868b88ce437a315c741075a01620a6c2b5231e47a4274825f240600540a68df11d6d161616d8ee88b0300f401b8043158d150656d8ae88a531a2c46b44eb8f3201cc5e244df86b2437a22fc2370e81117657d81cd222d0aa676883390a3a0aa222dc14908b510d686493cc865f01f457e42eb805215cc8a38b851095090e73e92888233169c08c41518c8a19c2095c1cb02a103ce2338540810b04ac4cd88d9010a03cc4de8451137504ae04280f3137a23640958967047622340c8823d138619cc96289ba825746141218b5701e626f404288d908be21644e040f385d608fc44680f313560214095899b1a622362175c12b1336021446c867703260bac07989ab08e6432c4e1412b82564612121c23d138504ae07989ab010a236411e89c310d6215a079c08502562704079899b0eb62362079c23d11b2270c042812b138203cc446847110b104ae7b68475025649bc0c18f3f0302266c0799199010a19dc46c82eb0df23c0c37e86ed1daa26e444687f1046e) (ReplayFast.packedGroup 6 0x116a526c1531fbd143e0d3850e8457087c11544b38bf612ca3f8cf8f0fe1292e0548a7289bf145426f469d80861a7240dc18110350afe0c482be85474f1427941af835e0a8a408c2cd1021043e23d8f6e812b02540874a478d5a3a8a51ec5711de11a0e1798682947706b4a0b4a378022479250dc2cd24f528362748e52938b19ac88f49c38d5a2a5a4e0c06b273526fe5cd8aa2857f060415f49b9950e07a215ccba105420ae2203c9b918ea313c2038c6a93732e742109382932f42c47d182529323001432d4987925a405c32c497988f609324afc4b11b2525461058bb6907b11d412640b38fde0c32012c0250046004c41e808f016512e605292e4840f12e455f820b040e2c8a454cecf1bc1213628285011c91205e6c8841b1871201661c82711acd1f4e0028f9c842f15fc10b47c586764aa23cfc2e91f2621323c4c54306dd07f660381fd1a751dfe0d1818c8ecb17e441447339d7e29fa367cfb11b211ac67be8c7118a2107470545818b02443c576803116fd18fe1e08005078518160ee92588baf17d431345d38b7e41f22e8c3b50b8f155402c85748b6719c47948f3d0c4900860a480208b270d645f74529869a00dc27f86cf1d1a1c343b283050ad645d2281c6930e0e3a2c05d8304801f0bd400744ed8e7e448c97944d78c7e187491d44cf95362e340fd82071751132e6b48d5f0946328224ec37d058d0fd66e983f5181233b21fac20914d10fae2bf80d51cfe3f0410c436ba7c2365a007c03109ea003a09ec05502790c3e30f835d0e660c32168c51512a109d628a8544849746e48288c910ca215c401485d702f649a41778181030606147cf8e1907be0f6c548858d1fde24243a093430496419c24086d3159226cc4a7879f106226d2125d1a9027606040c191ed048205ec77f836882f7092c0bd80290466076c2a1853b122e0c8c72c85570ae21742125c17b05de06140c18f1d0052150c29d8323049619bc41f85bf26721e52125c3dd0427155472c417b82f60bbc0c28029000a084c00c8c30842700a475184ef09960f7a0bdc1d705de060c69481dd005208cc0ed8005122e283454f8ea304e62e1c32d84cb16ba25943cc83bb1b7a488c0fd8ca4817b13b42ba4069847608cc034851b0b2501a6119817b03ae07440de81af00d20bbc0028181017a092c32185bb029e3cc496c89270196084a125cf1d170e196c1398b5d12be25d20a7c5bb0d1102f613a8c8a80d301a4119817b217e075c0ea82d90caa192c1768f3125b2004464b9163017a0c3c0a740bd835e15c42798d3706e21d048d2898680d308cc0bd90bf03ae07540d7806905b219543258f5505da3cc496c8011192e092c168857109e602f469b42d18aea1d24811860508660daa125cf550c9619545538bcb0be6292a034c23302f6075c0e882ef030200140d7824b00d209d62b8868d27123d32034c1af21aa3a8ca13806884970c8c32185bb1e624b644938dcb04272cb400d883282f7073488b857b03aa07440eb81cd039605ec2ab85711afe0ce410981d503ae12ac40c4213819612ac3cc8651029e0c444dc8485201105ee2c981af104a06bc838414fa34a2b3c5db414b8046508c12f40638a862d0a020c481011e0d4c0208dde807b04ec61c80278a5226ba002c2d1004e1954356864f000a15c47a6803d064600f43278027000a15c432a86ad1e9a0edc25f82d10c92023ca1c836909020c9c19085c71a46164c09d8041842a053c0f4403d8c9e009c00285710caa1ab47a684bf24710016109803d000a2b3c85e8bb6800b00f43278027000a36448398324807b193c01380050c520b443a486550d5a1924125808f06de0db49ac8f3709ae3b1a002c655007a09d45d982d1000a3cdc8648ba316f50016327803d04ea2f0c0138bbf09ee052c16882130caa2ed40208bb902f616cc2068c3900c6092c303847b0ba638242608779000a12241f5406389ee023c09d8acb04c61e22020c275007a2ed40a582d1004e084c32a864f0082092c1fa847500c501065e192591c9a125c1fc8c39175e09a4020850280c7130424a8655007a09d45d98073033a0b145d5806284eb052c1688749004e193c065873721ea023c13a8f2f1c9a11d448c42758caa193c065814b21ea4a54646808f033a416c39b844b05a24354013831504ea1ac485d896b06d2000c78f8e4a84eb43d494a8c8d20b61ab425684c1278250a4027897925f905ee5e18bb3176a2ee413a85b316ed052e84e803d004e193c53082d10e92084c32a864f0d62052c4d7817b07372eac042417ba1ea0fec3e2414b8caa3c7432786b10426155477b849d1caa2c5201ec2d1004e084c32a864f016a00f4726877f0296427424386b1099e26ac1cd855526a20e44930917b052e2f944b2414f92320c520a5c64f0caa084c1688027007a39343bf8475011e02d49509377086610dc4628e69017b1d041b4403d804e193c4028b4308960b443a48655095a00f409d80bd08f6052c13490c9024d052e09d8c390fa6067421540bd804e193c0a58a60807b2014327802724b2084c32a8263102e45b424b80bd1ad2357c9fb8d590b6600f40bd40bd8c9e009c4029259102e125c09782631686112c10984ad017a2b3c23d80850176225c4428f7310e502f68b682130caa193c03980b5010a02f468a82011a1234342d9814e902f))) (q (q (ReplayFast.packedGroup 6 0x2f40028f9d0e9201340b98e4d1d36066c2aa924f12bd066e11f804d017a05cc86a81d282e708fc3a480051f3a4d6495081730f8e3b0c4af4173800a3e74240804d011e01cc48c8f3708661cdc7aa8798828308fc39b8741118a1fea092c0031a461202026c04d000a04940cd8141033a0b4c31b865a828308fc0b9899b024a00140cd84ef1e3e1cdc0ce8f9d009a076c292833b0aca36d415380c302762f2462282350281066e11f8125033a1ab4026852500e6159432187bd027615dc41f8f2518720b4c8cb87af24c505ce026813b024a06740028f9d0d7201cc04788c51c3201341698525047e159462281730c861ef48cb92630aee3f320b9c12500e6023c4628e19033a013400282d3188a3e7435c81db0a4a159411f919724c61aa445d8fcd084615fc0f44125800a3e74026808f00e619440b98125118a355c0cd835d06aa321c0b38b8a833705cc039808f024a23146ab82d90c9646dc328804d02760b34002856505ce066c2aa928c824b05cc002823f13363e5c328873705b2013409d864b059a076c04780730aca041407e89e303364b541fb812512ee075c2d287c3149a08bc0b7419b8a4a08fc4dc829518721f449314173809a2aaa0a0c19b047e498c8cb8cc31f9901362a180051f3a023c03982430282144c02686510bc61ab44158571036643d496781db15ee05cc4af41b3918a364c42f84b0809b08fc0a08243000a3e7400186bb05b60adc0ed81b315ee417c1948eef10c212040264329800a3e74173835d00990b9e19d871b07820a9a0d9c003000a0cec0d98ff3263a20ac00a85710aaa3a7c38d82a6856f050400286bb05b6090c001810503b603f415e94008283075c29d80031eaa4e2412180051f3a023c039823f056e23140ed8b2d052e0a3c41a8bdb121e1d248bd814106164a44837907b1bc90ade0018f552712076ca1442438a760adc001800508ba4be43258fbf0bfa090c8a381ad0366417c1494243800a3e7411f8eef0902493c1598242856f00147ce80030ca2190c2f1938908ba1ab48db901f0902493c1599147048712c471b404d809a2e2a0a9c01b22e601ba0a1c64b10ca054c19b80111d2a192c4328153066e3aa485880290caa050c15b8243082637f4065842082a721dc0a942b78c9621947268fa3066e42c41224243866e3ad41e985a522c60f020a9c0290c9621940a18153061a3a541d687451bfa1bc400880151d4e11fc84c8ed70e2a0b649f1825882a700a432588650286054c3468b6f0bee17cc008801d132e3bbc99f41538052192c43281430c4a188c7aa920508fe0f5c2188ed7281206349f192e082870cc45c9814302a649b455e85930c3a0b4490d8515226616ac9b7939909e621dc96f8825042a1734754800516024be454382d9056e07a43bf41438662001412191c7156a01ac28e8f550e3e37340a1903506ae09a461b896a82872ad48e3851d1eaa1f4c0a14243800a0b9c19a91ad0a3a3d540a1871f1f3a3c7413a8df50aca077c4a6824300a6015c1698c3717a10b9e13a8df5048b00444a64143890e050c198815304ea09248048975215e39da0a9c6290de6486a0a1c6ad0c8621947de8c690022006c0a1900d272e18649e988288287190c7de801110ca471c6fa86b3129903fe2898544809b17dc02690732471013602686bb000a1c12026c0ff009a41cc0ee85fb0bee180c0a18f3722ee3a7c9b0801500aa110c3b48ee102a5050e07f804d20e617dc6c88925128a195457340ff809a19bc0ee85ff0bee180c2138395046a03fc12281db20be28f448340ff83ba013446290e3028617dc3378355088603fc7a18861075a1fec96a424586ce35c41f4404d8cde41bc83981dd0bf617dc301866b009a0b9c1b382bd03b6091419481438bfe19bc3568a3d0e0901360a1804d01fa041494d4143a14e19bc837907303ba17ec2fb86030286076c1b38245065303ec953815282870ca404790a70286104c6e088dc887720846f84143a14e023c1b3907309820c840a18187087a10fc734855d1df9050e0ed8df1093211149a985fb02850ca6194865f20e6023c1b7836d1cca47d46f8843d1cd10ca60478988828708d49f182970286096c0a940ff897a25dc83980ff0cd619b4326863124a6297c46c40ff945a12f44bb808f28720db41dc843b065210f44628671000608d47688dad01fd28b625e897720e628b409d897702a7076c88e8152945b12f40018ffb1e6a076c86648d9852209a40a9cab11b21036e0a990e301b634823eac73d08b51b9e6578a908bc3051c3ea86e70bc20a74516919a8f2b264432c463f85da09022acc39501961c6a073c3d914e619541ed81891f0e062c0c280e306764fcc07383950c7e4804a1a40e78196156404240e380521d041ed83d911b20b1c071866f06160edc01480e7005a2be460287950c4a0d743114a73800a13ba34bc23312a9108646e91a30d2d0d460fe88a308420d42534c23d0466498c41891ab12a92976341919294a320fc75a47a398961e8a3e7c54320d90ffe1ff931a8f47334c5a38e3d26361f3c717456fa4b215ba391c7a30e4507f663681fd03fe082c5d3476d9cfa077a251ce7d06dd046612184670b5a046416d8a43253a1db463f823f019615cc25192888edb08fc065824308ce15cc6c644a39cfa1d7c1dc876c88131024251445b88a6) (ReplayFast.packedGroup 6 0x177c00f88288387183c883910081b7076c06d846709be16840e1833b061e0e5418e40db81b600640ed93ce83d7029c81640db81b600640e185a1061e07ac99983c30c3e1d1c052902d2032098c1b1846709be0e544b341eb8032070c187868b0786029430f81eb25ba4dd20f5c01903861684187868b0786036c2198bd5014a40b425f84bd005214ec5f5846709be187c2f18d1f03d64334359cf4504c11a2e21981c3097a459a219c433061e119c26f80190386369c1e342fd85fa30e22d0c5a103b600648f9861f08ce3fa47f180db005220bc3458517126a137c38345a18d16187c3ff44f18afa168206bc0d70afa3c047d2403f807e305a219c5bf0c3e006423380db0052070c21993f917aa4d8c893882b1fd23f8c243443389e216fc00c846701b600a40e186b3172e4d8c21980151d5e0f0c1e3882f0aba20aa359c01908ce070c30f84bd078e0d749238fe90f3113c62df861f0bce119c26f801903863244278856101620e4c6fd84bd05b63ffa278c01901b6070c2789363097a18d41c183bf25ca0f12278c46709be324400c80db038600547578bd516e9139e8178a9081b7070c7e484e7047e137c30f85e71e96406424084f10b7e2be4973818301b5139e273835d0386076c55c44ff872a1ec20e1c4ff0386139e30f868b0a22139c49a8dd11f3a121a27fc1c309fe1a2c2888513144113fe0ed81c30d16187c3ff812d0a22139c49a8dd10a2e1acc27f81dd0e723ac477e8a268e731ce431e84868e73098c1868707096238445a48de706821ce2383cfff09aa120c0c192e71362423414644ff83861a2c30f812d0a22139c49a8dd10a2e1acc2438f1d1ffe2fa438a41c386ba070c27f87070c9e2a12387c23305a51c1e1ae81c300324ea227fc02503860d74573802506b213fc0ed8c91279d13fe01280ed03860d8c1ac835d0676187c9d48b1118ee35b46bd8d971dfa3c1424a84ff00be406486e826327fe280c1458ca68387076c0e1431d87920c720e1c1c307920d641ae833b063b075c6b68d7b194e0c7467945a18ce616820e1c61f00320d8c1ac835d0676365c5888d6d1af600dc27f83050fa21c1c3878d850d96152c3f78d5d16b2350c0ed81d7194e3a34679850f038644323f7c1db0fc3082465347d19d62159468581ff194e081446b8c7f176d14ce11f80290a663afa3dec42515e91a5e4248a20855f0abc4e9889113aa0abc46e83e90cf2237434b84cb0f7a26ba34bc9cf10621a5a3e3c891055e04ec3e389d3139e29a461c47c7855e274c44882af11ba0fa44ea87c7099626ba3e3c67911ba1ef691590030d2d1ebe0028b868e3717e403186230c4a4f8c23f42afa4d20aba370d1690c4a31cc3788f428db711fc6c846a985b20bba301c199101a3e2c42245fd8276498c61c45fb864216961bd8fb88997150c553449993622a1a22ec3b5019511264b8896b095e25ba222c827271110fe19080e6887b250c88241ab834a06ac64e42c982de0b22210c24d08f60c8a059c3b70165104e0359402881f18dc169440b846627aa1f4c9f3240d0f861aa8274865f190c6c442e58ede0b9494b890d065e22ba1c3c6330c6250aa1abccb910290cd609d8ddd18710ca60ee8b108597076465340a9815202c41f041b390ba4af20a0c5cb028100660d98019004a14ec16580291a3e15c406542cb803206cc29d864f058e00940148d1f0aaa0b9a163c019004a00a429d81b30ca2347c2ab8571058b429c79b8798836706cc00cc12d0ca21ab400c41b38a86406423380250ca205ec1628f0703b600a429d84f3126e3c940d942c58276150c9ba8467004a19440bd824103b600a4292883f044616442df85c11e4a0b4c61c932f1abe35642078a1c856f08d499981db047e3bbc49f42a7a5420e1a12dc7ef1bfd090e573822f800a25120f4c0d70afa1b820f2cafb03ca0ab423f818309a907962fc848282331efc08c41d3978240d20cdc4e90aaa0b1a0b9c2dd1e3a246a0a0c4311e9e4262092ce490db6082c5d64047a45a011a089c1f11cba42fa026c83504b5010611390be804b05cc026808f0ae200942cd868d1e9a074c29a86432712219428d836906162532012c23b02e615c40028f9d009a023c03980412872166c1d683bb21c600945c5830b09663b2a020c0051f3a12040898173009a023c020859b10c10106089864b0ca200147ce848102e615c4026808f00e608fc337800320d204ec02083690776438c462844902820b2a089c19b02261ab40028f9d090205cc2b880731da22bec0a0812506a60c9c3e68d9d09e6450c3f08867027631140e884ca828305cc026808f123205044bb419b822600147ce8173009a023c039819b12320b1485483bb061643f41488e7d03670b4c68d419b800a3e7424081130d5a049419392f8824b05cc2b8804d011e0da497383bb21c5044e0028f9d090205cc2b886ad245e109c026808f00e608fc3219389024a04ec2f385bf0b823c941698c451ac635945868d5f1a7e341c019840b022606ac0f4821503ca377c3418d5a82e705cc11f819b009a023c1b7864f06d2190c52792a105fe3e74875419b82e6023c039823f21aa1d2405e80050ca23e7439b88c510be3cdc25888ba82e708fc05e80050e920134047817306da15d49ac836f0aaa08d439b8e9f1e6e231400a81df1f0e0fec64f4173847e)) (q (ReplayFast.packedGroup 6 0x389402f803515fe026436182f721fa38d201dc00702760af4142893f043e45ec16d81f08013001c6b68d9103aa002401d82b301ba3dd201dc44b00aa41b47ba90c306aa04ec14280dd0075046ea1e93ce80771c9409c8ed11012046c08e8405044a08cc3bf40098ffa112c3e78628800f35b42168cf322821ff41b184b307fe10540ef8d9904f6098c6778055194e001c2da8d5303fe082c6828bb102063ada003c44b2012095c28681a70ef21e043bd8e8d0d961a1443e852d001200ec003875d042a079c2a385671a661d1c5fa4415a2821ff4225836309120c3a1ffc4b30ffa112c1b1916d0c524024315841510d20ffc8b58d8f1b262acc6c24415a2da364c13d8d4304c6366428684150b6a3b642ec44b386c6365224fc4f519b1122613d8fae885b35b4244805506c63a2421644899ada0a141b1842d9b221eb48364363a14a04ec1318285051209ec3af8d91212236642168b1109123a4c6538cf30a0a06dc363876b0d861a042828d4306c635ec847879108a63b6a244ccf31622350c1b18d7b194e3a4c86285050d861e4434091f088c319bc96e85a727a2496452780b10c9e0f02221c5130a223d52220cdf51d4e50821f0c02506450f3e05a893e873f476498143758696364208bd04b1fa503c60188505036e1b1434286c30d0202641ca844b18724294836833b06a635ec6ca909b222a17ac3058031036e1b2436286850d361b0c34081a50aca35ec02f8a2f2232426c87690e901e203bc8318149022e1dd21a3d095162102ce2448374802f4ab405983471d2e005c6df434781664ab444690a7010a2d24568839f167a1d049b4811915f902ce79b8ca7002e02cc9568f75214e42ac0da8085068e001422043479d3e004c0ef912d0b8e133a059c347002e00d47ba888d061a0cec01283cf0b2a0f840da8f752106364c91e860701650f860da90831c2e38341f090b4879f00d427d81b521061d34362868521d235ea00bc3cf1d3e005c00a856d0b4e434c87d86351a450f3e74f8017002a43549508846868f14940da92ad1eea021444690a7095a077c2cd83471d3e004400a83cf21aa4a8424f43cf846e169c93390d30c6a4b621a3cd9909f600d40da8c390846345c13b840908861b0c36486c51afa0dc4340869b0d0a0d1c1e78a2e888f0d1c49c4443987223fc204839f1b0d11066d48441073e2fec5b88409181511067168c590812389a21dc029121221441254411852e0a4c16b90a8880b077c11a90be87c31044706436b9b2230e42029292861f18a48048cb712e90be696c802d0096077a15bc2f9055d070e23380c3025a32e20bdc359192104b60ce817a81a315841e840c381b6030c11d8d91005204b478a846701a208cc29d82b703860a8c1908440838700640ed8d97194e070c1048d5c856f364478a82b2838713a4061812d05ba2ce2096c0c308c2119c06881db025a3fa449082330abe0a92061c46101a2119c0e182350186076c49a812d1fd207d415240c38032036c0e1907301a236440618925061e4ea485382b727b50c3e06880db1b2241cc49282b303ba194c35681db06d631dc2238eb10549030e06d81c320e603446c882b3003208d40ee846103ae0c3c32986ad146e076c1528bc503e2030c0b7843a861f036c0e1907301a23644159801908c2110c1f0830b0966179c33080d101b6070c8398d910566118400c8443061612cc2f3826303ae0774588833b1872056c46e841703b60c3a221c1dd1622036c6c88235078e0efc0ed82bd266630e43e4815b063b105c46e41c38386145418e84e90b9e0cec1ca81db01a22adc2f3431d8b9e145422180db03864d1400c802903ba1184068882b0b7e364458882b3096630f418e45cf8386036c9a280d120b1145606883e10886036c0e1934503b6006401484610a2a14ec6c8844109d24b94671893e8a2b036c0e1934503b6006423380d12306250c7f48b3e8887076c00c86530b41070e042802903ba070c32280d11242036c1b5836703b60064230846718ee13642218dd089b3136428c444398ee194c2b082a486d7194c0ed80191d922f120e1c1db003207740e180d101b613446c88b111f2a036c6c880d1126a0cec268846103ae0f847ba8c3902b6021415984430c2e429c131836b061d110e8898443030e2c9c9ef41c381b613443b78019005207740688d910a2a4ea41f08f75088241540e1444181a2036c41585bf08820aca28ac0d112490c3e67a8dab182632b20e1c0d10a8a145406d85cf0a4a36441878b1106c6247c48281c311f9111e23380d101b6183c1b38935254648bc223460f8a2a0c842a245a19aba1f846cb448f854a1d1c5e2446183b600641a2cd97194e4f3c10580a5176d034623380d0861f036c6e040d181a2077406d85e502763702068c5250b42034411d823511ca179446a88cf119a0b5474241e988c22752068c5e50b42187c29c81db0a86006430c852513e600a418788290b6615dc068848f092612b43ba8879234e510c39781e90c1e464c1a288f08c3f16842a180db123a179409d89d524c6118462e45b3909220a22d0c5e50b4216cc0ed88f90c1f033c09d84288b67036c32984d08b4314e40ed80190c32036c1528bc527a216ca26fc8f7089d10ce471813312e1034647580d086c70d146bd431d9b2230e461d815b11b9070e2f681c2861f) (q (ReplayFast.packedGroup 6 0x13540c192e70b7e504206cc0850ae2006406480d906d202240468059004a092c19d86510d5a190c079811709e6347c15185c11d1205ac736870f1f01045e02c824b0ae2194435686430c9e1ffc08b83c1256605a487e8bcc82d3138c0ec879915ee4ccc47786011059045e3ff86430ca21ab432783b517aa0af413e921920763ea430984e300b207643898af720f21aca079cd6d004a0cec2b880190ca21ab4321864f00b2181c2f28c930e8a146c23c813b022e1424529879904822ff41da82af0ba6101a06cc059004a092c2b880190c86425418580f31e62077c28d86430ae20164012824b212a0c2c327865101e63cc4356801903be06ec5c884e301ba0eb422580d91a46206206cc57100b215942bb801f04824714177818f03021fec06c92970336275206cc8e313ca277c4f3899312fe0364339862f02d23c2a0cdc0590aca4a5c59b8d9281e7006432886ad00b213cc68f82a30b76089c4a640c9810a032432784d10ae21944356864301860d94a1b836d07760eb40f3830b03b202242e787991f5244142e08927056617fc36a40c98ca21ab42b8864300b21884a1b864f09a2416202cc57300b203cc18c937d0b0e413c18c9051047e00a40cd85870c6a41c497a40598f7e03cc18c905116a215cc18c80f326fa032402c879881930c642c3937d047e03242ec825281e72b540798497047e00a42b688570c86169c6918415092e16ac2b98319204d03ce24b85ab063215cc81380f3055608fc2b990b68557125c2d5862920120d1c18c823f0af60d9445c8573055629e22bdc57b0ae602122bdc319092e16ac1ca93a2892f03cc0ec80f3212a08fc2bd85810b2a169c2b9864f092e2edc68891a28b2b15ec32780f3212a35b41a390831e1e03cc84a93ac8b0315ec11f90bc8af703cc23390951ada0d1c18c85950af64344021cca71b2a35ec6c98d8500860e5c384457b81e60d1c84a8d6d08ce16540ea89451ad50d1e0798319068e119c84a9276868f16ac18c8ac906760d1a079c0f30632119c19d83472349147634f8b3506862d2a079c57308ce147418c85a701e60db41a340f3802e16ec0798cff0c863cc228ec5ab0ae6147215cc263210632dc139811f0571147611f80cb251235b42c08d95176e0c642ca8ca7162235ec5c780bb0e110c9e6b68d111e1d0c661938573111a14742c3831904a6499c2bd43198a3a161c193823f005201ac1ad84671eee0c643e68bdd090514761938573111a08fc014851d04a601ac1ad90b7138a3ef48d68649038e1fca28ec3271f1e1f348024327847e00a42d5851d049a0c9c18c8b8a8bb33cb48e443278a3a08fc01483270b4e20e228ec5730bd63e8c2d5851d204249e40ef451d8bd63e8c2ec85a70b564a2412989971226104c28e87731e524ddc3698ac1010917ae2d5939720b21344a128d908bb344f419986ef04a515ee11b90be8aa7121c192c3251b210ede1138dd8821f037414c824d06ba4a843a4857521aa0d7c7ba8f370aa6043c191857b03bd0d866fa827503bd0b968368135826a0c8c03990a3130104d6191834705ca428c2e7829304ce00a41b083b70ae23d345b5897512ca25cc2958cd71c7e391c6a88c61084604d21b0c32306190d1e2b9830c85cb0b942e783610646428c4c0909d170e005c851872285cb173c149832304ce0d8400b80dd0ae617640148571075a159438a8ea705ca088ca03853912ea25cc4b4897112c625942be923e85cb176401485cf06c2005c2b883230ae60a4c06e8267068e112c85185650f32204422194070aee25941728a108bb3173c19190a305260774462807304761f0c3cc43618b9e0a4c13383470bb10c8e2e7829304ce0c8c1ae83610bb3370446743238bb2009401485cf0bd60d7c00b83530ae2038c7a683230bf248bc9a781de8bf300942f585cf002e037401485711e9a12022f5c5cf05260c3a2ecc5cf052615cc2d58017061d0d1e03c85cf05260d1c848830e8b9f151c012802915ee194478387990aae2dcc222455f86da1fc40ef45478ca20a3418685470052428c2b8844516e61e622a3d0a300e619443cc42678a7644741338651265d14ee131813a84cf30e41388267193114b634693728a3706b4427873f1d11144e6ca8d7b0686364220ec51316662b7420e8b2a8a2b1ef4993451397362b82288ce0d081a385a267cefb010912ce0ec9284881f0b342078658891304ec61c842d8866274a20acbd726cd101632e840f18890ffe29c861d2731085e0de821686ef3d742ce42f788ca275212bc5390c51089697785f90186189209fc23f120a24748ce89fb14d504e64be813f04160dda08ec07d0c0502666b6803b01e2079c04c8055811e015411a8e9f0cbe01541dc917b121e17744629356813335b401d80f103ce197c02a8099077203745e285dd209a04e48bd811d130e30840d18a4b2535026679b809883cf1ab48b68025027a13bc7ba85730ae2079c664832283cf45b435d80250c460c8a09ecf750ae2436c09e916f0d5a015406181e703be0d7ca1b813b027245ec2f1811d124620ca0f3c14f0ae2146c68f813a825f08ec15740f1a0da35b204cc2a5239e2f1201dcd6d20da00266b68007001200ec09d91411d4a1cdc0eb87fd06be2c441a9805504c609ec04c8ca71d4a1cdc0978017176e03c46c240999c2e336c7238d5517ee) (ReplayFast.packedGroup 6 0x482429890dd000636441b7846b027d000e30380710005023e04f808f077200042928009162203b49239187057a35ec61c80330e3a1fa430384271f3a206204fc08f0772364c0048d91057a30e46e0831c811f00040278e9e800f149411a8001009e08fc80e8d0b000e030405383890aea3a7c00081d119e6002458880ed1ada022c63b9208800f002458880010a4a074467980ed000e35b40459209072a0332038c56b1b2e00943e98486800f00040278e9f04a6365c2a6800107920744679850d034e06b41ca83af1b0a491417a809f0b5e1a3a000c0091622329c0388001067608d40478d9503be166c0458fbb069e508429080751bea364406f8007020a014491a8df6811f001c0048b11194e01c4000808f0696364418092250676030c6cc8035047e03f40828173036e1b1c3b58103072a02f40528c77162643c46c7410386020c2464a93ac817b08fc1ca93a9014b02f4153408f994e01c4000833b1ada460c003407189f6141c28085051b2a35b46cb82c71b31000665380011aba08240fd8d9700e6342a000c007057a000484180cf085100060048b11194e001c0388cf303ae365415e810501fa00d407681b7145e1b246bd869b000237040478d6d06a6460a047cc39060239d46068d990fba4ffa038cca700122c4407681bd07de077c131805b818604aa02ac14d0851010e1a48d6c800f001c5db400982062edc0ec8007808605a2001c009000e000c0ed81d903a203b46cb8b111b2a30e467982c9006613d40cd8d911d0e461c6bd4009800607640048e7d05910026001800921b6001c1428356800f0c64001c00302062edc0b48007047e000c08184eb03ba0024328862310161a32003c003011e040c8108007008701cc4c040078006040c11a893f2666133a001c00700e62604001844b047e001c012907300aa000c00382531ada055411f80030896001c01290730225001e001844b046a002400384eb054a123c07e80a5213e407402187890a860db42af805103be42fc03a81ef1045010e11f8007054a08d427580fd203a0f949e8848f0006112c839823b0086077c0de8df500b614744ff8a49151a29f40c9867d043a40fa021c0070012030c65c40078006112c839823f008601c402a844b047e075c8398dc1000e044c0aac34b1621044e17b8a8c80e3010c001844b001218a402d87fd1b81016e2259073047e015648e81e91281010e0048003089608d42a1836d03be3ca49af8e57217d000e02193cf0006077c6c8804300aa26041668025047e08ec0048253020a03f42e8865509aa4d9445f92770b7a496202ac003008613ac129805b047e00944da4003808600240618003059a1ab415280051831000e02193cf1b22002430e8539008600149dc8f9d0006260411f80c30476380c8418a10808708d400480ed00e6010c07e93d1014a0f9480e805501860bfc0ef8cd3168e38ec71c8b8f0412383c6e181131ec501566c88235008603f49e8810500e606c411d800909ae077c02a807110763d64147840f1ab9015611a851f0011010e03992848013010c11a80ed1b2e0d0c58882bb067600246b682c9068a05a49e782ab194e4b745db933309c2082478f810501fa31dc6ae8ee710363d646798e1302aa343a004c2bb0676010c1a18b111b2e08d4076830100aa05a41a293cf0556329c5db81f109c2082408280fd00a2357415a80091036320c3f28a0119e5015615d833b00860d0c5888d9701da07440ed8cf31b2a13d472080331872450486d80548577010c1a1833f248e365c11a8169068a4f3c1558ca7176e07c492d84e10412041407e805103be1f9415d8d5c8687040c259433f9ada010c11a8b11006e0b240b48345279e2edc96e933324b63c7c63b8d950116077c6fa87091af50b260e881db059233ca021c23f004a01cc18c8d0b194e26040fd8253020635746b691950ba2195404581df1b0a364c021865108820e5c3ec94348633076c0e881d9004a33cc92382c99b2a2c440768d6d011600dc9a042af95ca365a155c34503ea4f3a080c10302010a8e4d2889713ca09f60cb837684a7009485140c58126031211bc029008a3adc164422d80b216b205fc0bf212a0cfa0f3c2b50ff106a622784df08aa06a205fc687017e0d0c5c0419d845a10342128c5a8233119c6ca8237023105ce131812b8276420a08cc173023204aa0b9c52500b244940b987830e8d05ce0ce895102e5079628e8dce833b0464653419b869e056c297418f8ca635720b9c0591b2d05be27d849e82d725ec64041699f0a365a095c059279d045e294912081e7406451d409186ba22a474a8eb50026024206cc16f0cc9024649a81f6805f1bd413c812a8033193c04280c901b2006414c8e95248e41b42a380150b821a240f2891b04b9006606c80c9010a15c400c86510d5a190c327805924ee03cc1258091005e045c1518509048241e40b984870276009c6b6860717fa318208bcc930906121c69184d5003e060c2df92e68123193c3288571003249dc079809122c6016435686431782045c68f85e3282a05cc79894112595045e327865100321ab42228e89004e31146319079090e11843cc40f39f3a067448d813b004e318c62240918ae2006432886ad0c860164125809101e6324c346851b1c02077a079c57100b2194435686430c9e120c691848720f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec2b88107088a0764328938923864b743cc41bb800a07bc0dd90950196163a0ddc1ef00b20c8c3a490d5019606ec1ae8eef0c3e1dcc12d82e6837701642f090c9058a0c8c2f0865100b214540dd818505de09042c1862e83770c8c2f080590aea07bc28890d50c323bbc28a836907ba283421b80091a1e05e400881bb138118462158bb68bc31454335879503de032c00b86550b1f2514042458380b243243a481ef0c2e0394074800927e515e60658bb68a2b0164527451180b24a8227bc33b1ada30e46538e751b310c8e0658322873701642ba855507350e9602c868c86472edc1868d6d06460e9426fc0051b250c8e02c81ef014a0c3404589aa83df032c02c81ef219226020f7c323095207640ed862906de2c3c5db900914f202ec0f743238e6e001425483010132021402c90c9061a3a7c79b87990646005484187490e821cac6438e1f04820acc55893dd0ed112a602c90c91dde193c06587f3058b19441624407854e27f454586dd14710f2602c85df0c861c1c12543438a2a35b2197c511068232fa151c58f05450c66197852885370d6c82840838bee020c26f8479030e195c2548582848f307c7f5840682c70c64715834280ff1e441e4405d8dda0a6c3578147032619dc3c685ed02be058c8ff91df0c221784088805d0066143427b85b500fe1a4c37285790eba091c31686688bab30e465682711ac5162e25f80ca82434d74090403f8baa1a7401f44e7a32e28d462240298052139a066c02901990a8e014858a8003000415140c58002031211bc001046d1a5e014869689cb0004272452d805214b222ec00108b9036601480d88877000421d42f980520be207bc00101ed1e4600088bc8b6700a42d942b780020ada0f5c00103d51e2600092428f0700047d641d38002074a1f4c00107d110860008420887f000421f41b3805206ca3c0c001242d1dfe0008a1884b7000412d433580020cd23bdc0010f8d1b8601486e0865f00a4197438780520e1a073c00101cd1dce0148a50842700a4109476f80524f2a3b2c0291a3d15660008558808f0004023463f800218fa0a1c0010285038e00080e28de300a4378474580521d92399c0290e651276014849c8973000425c44d78052135a39cc00124e11c960148a7e88570004215470b80021c2a38ec02910a1092e000824a8e2b000438a45a9805216a2075c00101d50bae00082ea886b000421a44cd80021332389c0011201048601481208e1300a449747078052282229ac0290a691bd60008b4e8ddf00a448443f380020fca373c02928151b6e00091a28dab00a49b546d380521b9a359c00117fd1ab6014882a8c4300a4310469f80522a62055c0290155041e01481068d1f00a483f468d80022e12345c00120691a1e01494368ccb000497246618052435a324c029288518e601494188c5f0004a09462b8052506a30fc0291ea5186601494268c2f00049e6460f80022a0a305c02910c1180e0148dfc8c0300a4a0345ff80523b1a2fcc00127d90dfe014837e8bd700a45c845d980524f922e9c00115a51746000922c8b7b00045e845ad805233a22d5c029245d169e0148a9c8b470004600459b80022b3a2cac00117a9161e00089f28b0300049a5457b8002458a2b9c029152115b601493ba8abf00a4838455b8052168a2a6c0291a45151e01491468a630004816452f80024afa294c0291e9914760148e5e8a3700046ee45078052245a282c02910c513ee014885e89e700a431c4171805205c2275c02910a9137e0148852896700a4427449f8052212224bc00119e111be0008b1e88c3000443f445580522102227c0012431111600091cc888300045f5440f80023ce2206c02910510fbe014882487cb000475b40cb8002032a120c0010481068e00081a28793000443d439780021eda1c4c0010f650d1e00088a08687000444f433f8002229218cc001114d0bde0008874805b00a401642f1805213ca164c00111010b1e000889c8577000446442af800222d2155c00111650a9e00088b684ff000446042538002224211fc001115908ee00088c2846b0004463421d800222c2100c001115507ee000889483df000445c41e98002220a0d8c001111106b6000889883530004443419b800221ca0b9c00111090556000889a827f000444b41138002222a082c0011195040e00088ae81fb00044474029800200a2078d18f0ab648ea076c2952212122206fc1a90db501ce0398876819b190c49b8a0881830bc47a3846e817b0efc73583c6813f0644482408f823226d2039c0c3144901c699987c2804b030c0ef400f95b20a5a004c4371ecd001e84f82a480070c0404c4001804a01c4180803b0002002400181db1b2a2c440e88cf3176e009403889311b3239f413c8d430b6a001c6cb8235187204440078d8526660aba007c1a7001d01c60038d9700122c44000800303a233cc02e81db176e03b46b6808b25d900960038d97000644a2003c0010012000c0ed8d95047623145888025000e03c47f6914104fe0d3450d8d5c800f00040038025248e0024588800103a233cc02e81db1b2a03b46b693ad2609001e0398d0b0ca2000c5db82011ab9000e0008003000e365c27a8e8e800f000c00082531ada13e4747400381fa0004747800100122c440768525047608d40e88cf300ba001c0478d6d0116) (ReplayFast.packedGroup 6 0x3fb4045814f1b32350c1378c38827b07bc04d8cb705ca35b409e8179029e0164083801d0896077c1b091330b263aa40ce812f099904f604d81bb05ca041c6b68cb7029e0e549938ca50612107c002813c83df026c6fa81d1196e0b940a781d724ed053e00e844b00b215944da8347142e44ec509413d969238441ca82e519aa35b41a08a628137026c00e81ef08ea04f402c842103a2343c180814e83df026c0f781bb027a075c0f9d2591d361bc20f7c1bb072a026c09e833b00b20f840e88cb7194e298c6b6814f807604d209ec12700b2190c00e868f076e053a04dc09b024e04f400e80db03de012432883691aba033602c86430e0e0334792870f278907be04d8025003a049c1ca835b0031049e00e80590d1e293a04dc33b0136049c0248cb703de0e540e5c0cb0c21049e00e812703b60d6404d80590a860f8432a81af072a171c2ac41af996e259a093c09b003a0da40ef8b5f1d120044009800900b2188c1f086550c963d542ff92a126160844250409b803a0d741af876c803b0074020809b024e06bc0dd839503960cec0eb81f303de0d8c09a41f380b2072c0208c8707c1072e04d81cb04ea007409381af03760b940838395008208e40f7ccb70f61073e0f98238839706bc0208c73037645a437841af8136010402c824d03ae3c5412081af268a170a0d7cc7322d21ccc2ab860d07a1049e0ed809b8082026c0d7812700b209040208f150649049e020809b024e010400e830e824f049c02086291cfa3a247f680110396073c9a28552839f03a402c81ef21921d2478a86168397072c09381cf067a00f20e7c041003a0ccc8d686cf0c1609a44b54127824e06be020801d06de39f418741278082026e00e82e68083194404d8f15018606ec00e8059024e041c2b882ef030608cc81581af09c616ec2df93c50b5a092c19b8041048906be04d8f15037615c41778183024e030c343864305e21c1c6f48414824f007409e812701363c540ec80590c86030c0dd801d0ae20bbc3438183046604ec13281af103e36420d7c55b1bbe153204dc6510136059e1698d5c827b194409e8e7d0b9d049e061836e8137030c25485710d0e194400e8f51126e179a00ec059003a026c0dd8e89002a049c2e0930902ce090400f85710edd059e00e809b1d12005409393090b8207d40dd4127813600740ed86291cfa07641b785528137093404d812725de06bc2e58166835f007404d8f1500b23a240028011002a134c12f8183030a06bc2a38434835f4dbc8f081af0559047e00a8023039a212a04dc01d0fbe016427493450ae9007608f809b003a09742e2930904b201643d787131eaa075c124411f8136007412e84e909c64c2408f91690a39047e08f809b003a0974271930904b23b8402c8005170e09040d083e1059a0ad409d8a7504ad0686083854503bd047e04d801d04ba4c242e28625023e09342748ee1189a060c2d68228823f01643a4401d823e00741138ff3023e00740e481cb0ae20bc200ec09b023e072c00e80590482073c3ac84e30341095e02c85651b220dac4ea8a6f0f5201fa0e5c1ef02970014268412382121c5208fc11f002a3a54091811f0ba2007404d8ee103be052c11c803c829709d49a99096823f09340dd811f190e030c321935f0de1047e821824d023e026c77080590aca0f84166814b048236441b582b314de01fc9088c890f51052e04d805907c23b841769237049a08cc39c91d11715026e04d824d0376052c0e581f58ae20bc40e693ab0306048c6cf41cb813609340dd84e30b96180c7608b8a834300143448b868297026c12681bb03420164120868d0b82009400f808d02960baa0d0c059049a1a3457d8c871715026e04d81f50342072a0fac1f50135072e1d281ca83eb001426941cb81362bec09392ef0451059e7608228824f08942a2851701fe0ab40c18059189a435204dc1bb020e059c09383bd076a026c2ab87191a3a05340ef8afb04aa326c13987a30a0a3752093c12702cf041c0b381ba8137041c0dd809b02cf00942e086888137041c04d81bb077a476c0fa81df0396059c6018b8721dd059e0b3841483eb476c08381bb077a016413a919507fa41543d1409b820e06ec1da83bd077602d402c82410d1a4f7453a81df004a01bc64d85250472026c4da82af14f61e9454041278376049c12b8602824f041c09382a103ea08cc19141f58aae01640fa801b00462a22191c5571ed2041c02c8241287a2d9c0d191e28543049c0838059054209048af943d04ea415488242a180b208cc675812d0491049e02c812716ce154a093c2a106460014093898522b623b2191c2a100b209040028127003e1aec9e442a1820e06ec02c9203232a077c150862f05be1a3438984e50c6e182c7af42a185da08cc2e481cd05424dbc17842e783b20c3a162c06b0d15041e162805905ce090416e80470376041c3258621000a194437081d921064cc2173c2c5020e174422282e703aa01640dd864b0c42001432886e114ea40241918ab50a2626da191c107058a06ec32880050dc2182c20a42e78c9606ec2b88f6923d6412411182330c16157c0d18e80858b0b9c0dd810700b20b140ee8571048215b40ec843d008a0f92173c44503b2470c3cc42c5837615c40ec84450466470c0fa879884b701640c280e905de0902083c1dd14c2)) (q (ReplayFast.packedGroup 6 0x1c4c8a0827b0fda17343108431029d000e0258019059a06ec02c82410b2215c400085ab00d2098c1ca833b0192450400187b0819306ec2b8804b003200042d58059048201a404dc0590aca30e46cc84df084616f2034c643243e1d92025c019037601dc00c82dd05de06140dd8059025a14d400280010cb64be41f0863522fa012c15e906d22f64a42025c1bb000a016400c82dd05de061400092f922fa15c40c180692756196c31a804b04c60a448548f6102ae008c2ca8c7b1d9900660dd800100320164120804d0136007419583ef0b221bc438e860b07e500660dd80010ae2013404d832b05e2006400e80c90bbe121a064c1bb000201342b8801901360cac1f7832d0c560074218800507a63b0c1eb82f1087216ac3d7865b0b9a0bb491b818d02ea004c0518c1a813706ec0008005009a0164125809b25f2096c8be409b800206ec02c804d20a2090412587af265600642b885ab003a112c1668f550aee115457c82590422026c726813b0ef614940ed80c905ca05e204dc1bb0002026c00cc5710b560014026801d072a016423c832119120064120843f0bf61ebc1f092b51eaa0bb40738f090daa04a40bb40e383be08cc550408980b20d4c0714001825606ec00081430111039e02c83d507ae039a095c47f000103262b2808f080e161c8e940018112192c00081bb00b2007416e82db048203a42c880c907be054ca0140c980b209042c880e907ba125c1d68c42811300040dd80590112120400e843b025502260dd825b0ae200141e4852925f213bc8354001837600142b8804d0002032402c8089082904ae1f08414819317944de852881130f8403bc64300ed012e0028b870c6e01da000c1bb009a016416682dd000214d435c804b134e022402c89e9103a276a044c05913c9012e02682dd011226944ce804b0aca15f459d8a3e811306ec166804d000214d42b2867b1f261bfc3b8808920c62722044c5650f360a0c8fb4001859a013416e8525037615c432880890192016409589a7026a016409e82e90e021d5c2b289e9000206b491389da827b19dc33e8ac282570b3402682dd0a4a04d40dd85710ca20224064856502560ddc996412b809a0b7429282cd0aca16741bb87750eae49244d240898376013402c82dd048215c422182f1160e149432582cd0aca1884300844b0aee04d4044808f127a2442044c565011204aa09ac0590aca36e4000412b80b204ac8fb821d14b6299c7db8a2a825728c45528235250e2aea044c93d23a6040c52c8a6516fa28a2025c12b0376012c31a8089009a0dec7cf865b1d8605b487240898c6a196c03bc3950bc61c1c00c404b80ee06ec02c86510c6a15c40648135027a0b741208f9b02ce012c7b18865067202243f690091b82239a025c36506da117c025808902e21fea0b3c0770376050e32885710192120209ec481003904d632880770376016409a801d009a0d641bd80e6826b076c03b81bb06760e54131813506aa1ec209ac1bb0ae207740eb81db00ee1ab432880c90c6a04d4149848106c60d9a09ac12b0376172c25283ad1bd503262a1852880ef04ac0dd8059020e03240ed80c303ae04d48ca844309e60e0c09e861d1d6a1dcc5b28143048217e40378109029e172c253818700ee1bea0a7c39505ca06ba0a1c1bb0256032402c8135232a04f42b880c304660b741ff81430b4904f60dd80c900b204d42218603232904d606480c303b604ac09a853925f104d6061810703760e5402c8275025a0904828804d04c60a5c8368966819304ac09a813d03760e5431a85350cb6121c2f18707019104f60dd801d0a5a121209ac135037619442b882dd0a5211f400e413580b209040dd857106321052095c4bd0375047e418840a8137121c00e404d826a0134328812b029e0cec02686550c96026c3288135003a01640e58395027a41e4087811f033a050c3028166833b15c419d8ff30a9a1bc42af8d13125649da09ec14f0676041c04d804d039615c43258135003a04f47f9892b215a0bc209ec56500b204d40a7833b009a072c4b981070ae20b34337930f03be149428382330279053e026864b0136053c0e58571033a0ad46518a430abd0676026814f03960e543288135033a1cdc15e9434833b04d44c0414f809a194409a812a824f0bb40d1411f809a0b3402c8565029d013609a81270136001435d819d0c620fbc31b804d023e097a0cec1270cb5059e6b69277194a075c1848785065d049e04d85c10c86059c09383950031059e3838126826b026c02c8e89002600540e881670aaa44ac63d83b1206e4eac0c3818303163b143548255048204d430b41679cfa2d7c1cd8e7d16be00141e041358aae088c1608708819b13e4348402b80b200aa04dc0cd03b6026c0669247019a0764045809b0079033609d80cd0956026c172813502ce099c0ce41efa4ee0b14045419d803a112c02c84831da24eb40ce413584ce033404d801d08960164002907909aa060c6638135033b133450a4135827604d40b393ac82f307741a14167819a19443278f1d09aa06046108166829f25d44b9813d0a56259209ec1e904fa258a066c09b027a03341728d6d029e1944736414f803a036c083814f234237d401240cd803a04f406d81bb0136041c92386511ada35747f69325029e03348d0413d8136041c09e81db1cfa) (q (ReplayFast.packedGroup 6 0x20c2f282d3080a371420b8dc2802301040088027003a015c9cb8f630049015e0678041032e009c00e85e506da07946e0842911e1010611485df0c360104510804f803e0902020c001004e007407c865d00ae03e4000865d0c6618dc324935d0bca08a40cb8027003a177c09081cd1b9a0994020821f1fce004c0278aa7034607e2027ce9524ee2592008c001004e007407c85df093e004498982ff0c6e013c02b81210152087c7f340578f9a0092027c011004e0074114861b0b66010631784e48023127c0008027003a03e42ef85e51e5219749cb801106de037a008c6710966175c72b8011008237b401240418082068c33884b3000203a436987891d3e49340c68f5b1f060e1425881fc802301040008e95210e004400a8563287a0be2020c01300463a7c1bf8e94804f17947448083002a015c02980270bee186c8728c3a804f009c328804f00ae03e41e38040812f498c219851b106246aa020c0f9009e009c32880570d2e004c51092e9012d009e027805300ae00542ef85e5004e186c020938908aa0132020c0f90026005402b8053009e009c30d865d0c6a01048df80978f1e0212020c0f900ae013c1e3402781f2020c2f280410cba309c25b83a3078e021200ec01d0c36009c20682ff012e07540834097803a009c17f86350c364e2484a80f9012e02f40e3839d0109025e00e81d9004e0bfc31a861b081a4e2484a80f9012e11148df8101078d009e2f2813b01f2177c22a8903003e00740418027048201349ae909505b20124963811d01960d4208ec3c70b2a15ec0d940278bca04ec07c85df08aa01349ae866d003a425406d861b03b204742229277004e470c5b288a2803b063c06185e5003a189c2598f2903ea01148e183e522fd07d607c85e5003a177c2eb81d903ea0c4c85c9027078a3cec00e893e83eb179407c801d078e06f63c98084831f030c9af411d90ca471c9b885b281f3063c07c8083023a04cc2f289ba823b066c08e81f5097e12ec04285df003e11543378653095a179446688db11c21ca41b988d316a61adc0f081bd1ae638640c382ac83eb07d42ef811d1206007c22a8577095a181c47188e5119a236c0cc8679091a40f496b80d5040903e62f280f9119d081694b91b509ea1e7207cc1f50bbe0474481801f08aa194c25685e503d225cc4a38969032208144b884bf097602144b7872906e6258407c8b5300fa07844b284c51ae508162f2883103d107d604185e503ea0814407821b08ca11a42658a16843707d42f288ce840b194c78e84bf03ea177c08e890308aa179410281e912e625a42a78084840b07d42f2896283eb07d42f285df023a240c00f86530106086c116820505aa2352102c44b08ca269473d939f027e25642f78205208108b6472846513c9086e2f285df023a115448181f5027612fc25d808515c6086c4f089cb24c60dcc62b421b897e021425d85df023a007c359845504360b240fd80fd03623fe495b8a6c8437177c08e84550bca04ec041821b0f72236a10dc4bf010a17942a78294840b07846b941f58896047433786530386189a08ec6450ca6020c33882ff0bee047478e8d911b92113423288de823b191433885f70ca607d425985e51cae177c6b9856123762e5c0cb811d05fe193c0418205097e032c61d82199e6e2f12102c5e50c8a19c42fb82ff0106203c6c841f58bca0b4a0cbc5e50275047616a811c810707d404182ff032e19c42fb89cf1b21065e0fa808305fe13440cb822d0ca60b546ae4197842204762f28294810708444cf85e5066a020c2f285df08aa01340fa8197095a1974166890313aa08444e385bd17062f7c1d489af27160212041c5e50bbe115402681f5032e12b432e82cd0422007c48189d512aa15dc35c89d30cf2020c174940504a61be406a8fb31e06081410c40838bbe240c4ea89d30cf2065c2568211003e25542f28455009a08fc59d8a5704363e348c98371062e4bfc041919711ba04745224197848a08442ef890313aa1154129899f138e16f40cb8eeb0cf60ba45c18bdf13a61c044d7872f27163e341d08084848b08b410882d5133d08b62f2896a8453177c4818533045907d62f2896b03ea084611e812e83eb18dc32385e5042207d46ae42118276139a0fac2cf131904b6510812c8377016468c40a580b202920d7c9c30001068602c919481130224001419f8f5e24b204fc197013d067602c8574821f043c0004183884200020bcc0591ddd05de255800082e30164864416780d61e0a0a9c05921a9053e4bc80008287000484a8858827b20f40004037806e140a09ac85b0ce104b67aa85a88257098c2364095833e000201cc039012904a602c8a46824b09dc48541078a6e0bea073c05927a903262a88a0c80d314e43a2404b89d2127200cc8a3084a0492001c24d0003006400081bb00b215c42d5804b0482210c03480030cda0fbc3258637070e2d740e481db1fe2154a001c019037615c400085ab00b2012c1208069000a153432d921f019201640dd804b04821644001810700321ae416687130ae200042d58069000a159407392a30342491c0458c370c1d039e02c81bb0096090400f8577003215c400085ab00d200142b28e4d22d2076c22582930b96055c4ea929713a5032602c81bb009609042b880010a9a001400c85ab00d2196c0018107003e) (ReplayFast.packedGroup 6 0x1ac19b843712862cfa03ac463055d01ae3228265097a004480c82750092064c05880f307660464329864f00d601d47e3823f88fa2f5c59f41938726006c7de40b187a645848d6404984ca0eac024836f04ea004408c80b1047e43ac0a840b18ca6099425e8275075601241d981190c9e004480c80b103263a241e9915c81630dbc0088a2727d2459a024c27504ca0ecc1d584bd0232194c327801100d60d6c13e80491b8602c411982d3011a24ca058c2650766194c13a864f0022191425e83ab04fa02c48b392dd191216ec689823301a101260248a2722ce3224159427d80923b4a13ac27503b209941d984bd0ca6193c0d98a2684eb09941d583b30232194c32783690022179c2e0848715de250c5d242658196030c00882752032194c327827d071e2f1479b8193009209948ea92770b362eda13ec0b10bb909d606585e30ca6191432785dd26d2219479d426f89820466329864f002212ec25f8e550b16046480c839100263a245134119897e12ec32285e302321d9443280aa8233162c25f84bb1caa194c32781190502289a08cc58b251612fc25d8e550ca6193c7a88a2703a2048411d80e10719020e08c808281a30464068426782321392087c119021d099608c84d884bb046415b41838232060a12dc11913a9095e08c877e84ab046431f424d82321e7a125c1190e25092608c86f4812b046404a424782322aba122c1190c1d090608c8b66847f046428c423d8232362a11dc119092d08d608c92ae845b04649514229823225ca10ec1191329086e08c89e4840f046411d4205823208d20fec119043906b608c81ac83f304644724105823204120fac11912b507ce08c89ca83cb04644ed41cd823227a20e3c3ef0ac60bc20e2c01d038a0a047a841c59e4a179a0d9cc9122cd065e131805701bd064e00e80f2831f205c097417d840e0d3c59f40e9802203a20b0c19314da0584155852b08e632120b0cd311359016602c8a75048105766fa92df046104be6b6812b96220764588812b0286329c105834523862eda096c277187104ae58881431b2d03a60a7801d0cae13ac9de40d181d207147539103092e034417882550bd5048608c8240823b4b4c92486670c29038e295867308e6038c3bb878d1a7a2f3a071c6a70d6a366c0be8ce4802f02ec1ca8578802b005c19d801101c60a6483692471d2a005438d93fb0e49038e131829900ad037e0088628804f0d2c94c401781be038c0138017215602146b6830311b9005e01380850676007400b8655061a041e0658ae6802f00443118027010a037c7a180cb002e2512013c011004e119c2b740278d66004401384bf020e14942fe829511f6159447a4107802207cca064027804e037a07cc0110dcd037e0088c7322d21bcc19d80df067604ec071830d11ba004436740df820e037a071c0e300fa0044194862881c7038c013c33b004d038e23b81190676038c30e80f9061a077419d801d048204b4111806f244903e6071861d0232007400884bf01f223d40268f550b22090207cc4bf01c601f419d801d05b603e439181dd03b62bf207cc01d05b6098c06e84bf072a11dc19d8011020215ec15e909703ae076c3738af7194a12641848d6c81c70044071811d024203e429a84bf0c75048600e82df0c6e072c083c011020d047600e801104c60b7c31b80f9020f12fc378865681f3032c5db80bb0109038e0089258815304644d340278d72025c00e82cd004e26cc4d2813f04c6112c471807d05c61bf4357842d02c1009e0008011012e098c47a84ad0d72112c00e82cd1cce26640d884c70ea61d5435786a3004e235403e830702b9025e225801d059a015c04b896323ee25c204bc057089608f41198971010707a44b98831128d015e02b801d05b6010400080110dce020c55681db012e290c49f40978002004406582bd106e1c5c86689770629020e0208011070e3ad427640578896007416e82cd01050106225801d059a010416e80570107274c031d1f7133d015e020801d05b60b7423c844b00020b3400880630a861cfc02785e9095a015c38b86b9010625fc4c989df0be22762041c4c723ee1d4c3a589a10faa268a02bc01d05ba112c16680cb176e1604042404f8022195c275940c8083150c00880410c4617a4000940d095a08f4097897108f225b4467844b0b0e131c3a9873d0022116c0e5871712dd010623c844b003a0b3400880630082009c9e0804f23ee281a027c6b9144623e44368a0e8083000400884ad0dcd009e21691f7232d00760088357070e2642008c0c3003a009c008804125de038c020801101f246449cb80de808300442ef861b00824c4c20682ef1e3a0614027925d0ae5013e02082ff0c664c4c30d936d2712009c07c804f0716015c05e404f803a009c0cb808300824c4c30d840d002203e49c487cb1e3a1cec17f804f08f22ca4284863326da177c303809702421df415240978676368c1a984b10baa091a02bd1671cca1e62027c04105fe18cc00893131e3a03e430d93890f964db40cb8027003a17949b9886f0256013c05e91831891013e18684b1273a2592020c011251608a42ef801f0bca065c2258083012e30e2008c0f90022134402080f90022065c041847b08ee0a6459482fc808308a42ef8041009e0bfa020c0f909a200460208197002203e4000865d0c6e)))) (q (q (ReplayFast.packedGroup 6 0x6040c28089014e01dc16d8dfb08ba032c056838104ce1d92044c0351fc618f416d8dfb015a0a1c49f40778c6a196c32e85e309f601dc895858d10ca0f7a040cc61083638e202fc2cb010230e401481d90006022402f8805188209dc0678e4880bf0b2c02f8079025e0cec366408980f204bc165833b00be020461c820904161b340ff826304d62edc6a18d5d029a342a040c1d9194e017c03c812f067614ec366405f80f204bc18080291b220764001818f0832017c6d98b03196643fc039c20b1785017e03c812f00523644200818f03b2000c19d805f0512098c03c812f178a01cc53190ff195101ce1ca92ce80bf01e4014813b031d00a60ec8029176e00d40b440298052029c8e14029811a00a402f83bd07ca4f3a02fcca700520e541ad835f06764af40008c05009a01161318a631ad900a60658bb706b60d7c01a93f302d1002600583bf014e002427485e30b7e0e4c4388b5f1d320b7c15240098016030c1b480110242007c00480cf0c8e15ec1548134801300442f38035024201cc04085e3003e036c00e865d0ce200a402f808900120f0c1af830b008a0394059404581b6112c5db86b903be03646ae8699047a262c10693908013002c2bd870b001201141b44089806a048403980810cba00a4030c0cb00c102062f1801f01b600741f786330392169c24040738242178c00f80db006a3f8c039866b0c8a0fbc26a81c90a4606141a98231017a02c40de4073806a197425f80cb0232018604282191df5017e00f8bd9043e071a01ac001005700d478e802b0306000c09e864f0c86048408784d5030a015403b817903763a9c6874055809a164431c402b8056052c000402b821e000401a8f1d00aa048410a805f1ada01840ec81db03a200ac2aa8d951af62c440028cf30ab20332030c055000200d478e812120a2017c00e806124ee036c2e18b0901fe248404a8249141501860008f1d04c635743d880050dd60e54057855880bf015400080351e3a0134828812080ab000401a8f1d0242015475383d30aaa016410981af03390166290871f0475015600e804d066203240158361238e2ad40b381530e3a0a5a015c0011e3a07640ce802b202a12fc03b818504ce4be201ac177024200d419d8003027a053c32880550536414475383d301a20224015805903a2192c70d82b9064d01560878035027a0cec0908d0f009a0b3402a91410135015613180010caa13540c284ff037500d60908001006a015402f81db03ba04240d080a505320134039839504c601bc4b3405f8ca2015401a8121059a159408780610116017c0378431086e3d542c88d110489017e01a810f00c2022c02f83950b4615e202fc12120a201341318035021e01840458d6d042a2c44531805e80c30764080898080bf36c46538d7b03a21a446794055a2f2000201ac02b006a19442ab81dd0a5100d6015814303b219442229173056a32dc08081a11ada08bc65387b1061207bc9d6402b800200ac0b8400d801635b406d85651b2a35ec2cb910d04124f3c1318d5d057a0152005c093212a00340058ca7006a2c42006c7371b2e24c46ae805104060f94685400b8016329c39b80991ab9002e85383af1b0a031404980cf214e01442278429194e06948c0909501860ebc39b82f500162d345a58b35160a14042a586950a161b2c36085af0b722d143fd859507f5002e04980cf194e03148c1833b00a2460406190a7072a0ee439b80b50852017c006800b021636540b7874d13ee1b0c36486c50d021c4434d868501020644030923d2232426c87483cd0796109c33990e51de6353c62d8e9d0916317a030cc550222353202fcd7b05ea069405a805f1b2a1d3451784470d860644340867f00c2426c04e81490d79031618087370076168204cc2091b2d024e6cc90a7075e0ee4028873701260af40e88e7d04c6100c81c91871276365c6a184fd0b6a442c3bc8d851af633cc2a5850e81270c0404c8092816729342404093a14e0ee4028873701260f943e4409380a21cdc04983e515d5024e85383af072a014439b84230126213413b8d170d861b1c388876b02364fe40628e2301663912062c42304b6345c06286c30e2207fc09285670b5e0f942ca88931a55046e2048d8e8127429c1d783951d42333c2a5811b19a2333424587350e420de4049866482374fe466b90a71d420ebc028844f0846096c667854b05ea13f406e87fb12ee44740d58e63012e1e5c3bc875d0a4e275a059c25b09b6176c3da86730c1213742d88d530e6225dc2be80b281e30484078811b018600941b4943d0392089c0288e65089e0a940d9c0cf0f86178c0e3411b857a046a0c9ccf71aee1a446c1411b824203c427b835d023503c619d80010e6e032c1da8369072a0ef40ed8c05156e0132058d0011ffe03c2035c21502410086099845300410126235825a80531914329864f0022046413283b3009201ac01480b106fa1bbc2a6823e8163193c3298265076600a425e9167144d00a613283b3097a194c327802922ce1772014c04905160a042f182650c8a0df437787650a9a219486781b9005101ae32786530c8a046413283b30092030c1d584bd00d621941b481b303b2289a035c5e30eca3cec2ae8a27002207641b490eb06dd01260618265002240643ff83b3097a0464329864f04ea0124058815101e6) (ReplayFast.packedGroup 6 0x98c090803500ae161415180691fe6068c98e89cd0b2a292c49f40a3996204b46d940a1800e077a04ec121042a14340e04099936e001c0ef803501861b9a036c0351b2d001e002800700da087c09082d90455001e00381d100022f12036c0010145001e06580a1014a001c03680990ca60272052c0350242087c051c1d1279d0286050807d226a02840e88f1d00020a92050c0350242087c0e882a4800f074439b80a1000e048410f82a4800f028439b81d100fa08cc00340a180da002c39b80c303a2028403e8f150456028c0ea80a525de2d6476882b3191d029600590bf1bf1028e11980a180da0264090824b0392087c028844f0e6e06ca036c1d100da0af4041406d800a074403681210002087c9e7406d83aa075c0e88233057a01f4176809b014606240c5806d01d6028428f80a5014e0f5c2c4866524ee0da42ec932b09064cdc4d740a783a20af404d82ed1fe616546cf40a580fa1f5c2ca931c8147074415e809b05da01f411980a3031a0a7c3eb8e608147074415e809b05da48dc03e80a302ea032c25e80cb0146199404c809d877e41e4000409b8526447401b409983a200d460893ce812b0a4401b4017802e0212049ca870421023601481008113420c01b407780ee1202041cbe5052e00da03ec00505b218dc000865d0c6e0b640cf857b018608dc11982ef0302132470c92a50a5e1d1c0a881df09c224a203bc37b064242141ec83ed08a9005e00b819a80b30014000805880df118c0cd81f900de200446a406f83f2066c4188233119900de002803680ab3ca40618c72806f00dc114404d8332404c8fd403783d2015400e8489006e207c418804d11d208cc4fc8294809b122402a801d006e207c65d87530e7a20c4037897500ee15ac03e875b052a27b40268093010633f418b823300aa007440f806f00f2000412b88190096076c2474083846627c2026c055003a122401b881f106201dc65d87550d4600048088481010500de0378055003a25d403b856b0ad212242138089197620c43a787550e4e1a8c3b8804d00fa1d6c03d829513da0234049919320224e3c27886f70416426c3408037196a39f43684093846627ba046c23300aa000412b83210096324424791b90a621772026c831033225d4474804d11e632245aa88f0809b20c44748cbb0eaa1a8c9c791f70099022602a801d156101be02a801d1562015400e897500ee1224000806f05ee1d6c8fd8163052a1d3c7818089012602340f08203131e076458e409380de015400e897509120bdc8fd87530d5e06547d3833e8113015400e897509120bdc8fd874f1e061d6c14a816300ee022458e82030902023611982c7042e2bea044c02903aa1aaa037c055003a25d403b8489000220c407a80b5041a020c8fb8b1d052a076401481dd00de0fd2041c0b5041a2cfc0ec8e7d03b6074458e8db71b8e339c67d40778002365a037c48912ea3754295811e80c3025c06f405986f63e7c38b84bd1d8605b42fd90e480ab08a40f48055059a0b644b0805900c225ba02cc05505b2258403b806f08563f0c02c4077891206640f4406f800201bc038c0110e2d01be02a8489156208cc04140618dba0166119894680ab0b34244829505be3f3c02a844909120a547e784ad208e1c043978f9706e207a41148f8d12d101561668489052a3f3c25682df08923e640e5404d84660a52015d0db0049007e02f8b1080132d7432c4005800a037425f802b078e0efc053801f202a06049a29269001229dc16f81eb2386036c06782c3287a01c200fc005202a061425f92690012007c32f84ef009a06bc02c83de803f002400284bf268a49a400e87ff07de197402a8120800b007c0028f37194e032c93f401f800a041c042400d94aa0e9c6b640058012001426a804d003e003400e401f8012013400284d5001a039c094400d8b8e3a9c12a4009806a00240068077003e09bc3298060803f002403b801f0cb20b3416d82dd010a1acc065806f02423a9c11d8e5515bd01be5db80bb036203f452081ac803f007c006864d0c6218cc3358009019601dc042806f1e6e003a037cefb198202aa00fc00d0c9a00240658077003e0c3478e80851df6126c72a8122803f0034326866b0012032c03b801f22f60c448df84ce803f007c0ec8296803f0a5c93c808b01962b9c4d5400d89a20024065800d08ea0c340de400d89a203e4241907909aa06140068009019606042688077003e46340908adf0461007e06585e3172e02143c98e9f06a6048413380130ae6007c59381c6801b002406584d100ee098c72a806f0052003406d8bb7010a02ec77d8f3706a64ff43e093e6801b197c32b8de1165245ec065800c80df03e424184d0801b2edc0ab86da801349a406e84bf268a40541df83c7030a029c004801108f611dc8fe91e722620f7c03781208013037425f83bf078e029c80a8185268a49a415e859503d6470c044800d011a178ca0a86d3001102266fd82db0161003603b934501ba12fc1e382bd0b2a0efc0f5808908ea029c8e19015030a060493486130126178c06d8095051a3b4416686470132153409a837d24ee0bf46538b11001a091204cc4552361025650f826120021a7c8be9060812749a406e84bf078e0af42ca83bf03d602368fe8f430cae0a4c1248f60811325dc9b1829280ef39c425d863d09aa)) (q (ReplayFast.packedGroup 6 0x30e40ac8cf31b2a35ec6cb817f034e1bdc27a82f30072114404e4087800a04fa036c00500da274c036844b00c501b6002806d0176021405c80b708de02d40908013089600d4045808713f202a44ce8cbb0cf215f43b3939120661d4c3a7849309ea159c1b8873d0e4e464c1e2850b0fc60cec25684bd1346024c21384790d0626a40a281311ee1024e3f387e3089612044d0860702920f9c8144087800a022c04389c8811704840098029000e29d40bd81de810f001403689a5043604840098029000e0b848a8406d8242004c036807580520282036c0b50242004c19d8215006a001c1ac835d0186007c5738c3513ea064c105831b25d901a61108053050a049c75940558446014600d8043806a4a72011c1db00260854011401b8036004c10a81db0016008e00f8035000e35b46cb8cf3022e365200dc1db03b2004c1b782bd1b22004c00f8c3902b6005c1dc831d1b25004e00981db03b2010c02a8b111b220d2c1a792471ae9004e0218d910026014402a8035000e077c03c812f06922fca009c051006a24fc028801320da07740218055006a484c4a89158802701a400a8607126a030c12081dd00860154003809b056a07dc009801b0046098457d8e950f89014603480150c0e01b449a80c300a20af48c782b50135014603680150c0e001c03a8051045a1c2a03ac06d021207740218055047215ec899406d8202010c02a8b0f00aa040425c80a480d301a40ec8101011901a602a804300d22c3c02a804300d2460c01a80af00da491c1fa406d806a029a034c03503b62f140ed80690186103c0414069806a0a92032c035194a2edc105922880b70a1c012402f8fea00bc07085ea80ab08cc02a405785ba00da02ac06d133201541068015000a26cc9a491f680ab2664002808f0ad60054303805700aa12b477689b280af021c90a40559332001400a808f0ce6015402b809f0f423f2c0b0891480af0054153807513f101564cc8ea70226023c00286b914da1c043528015136615ac400875b274a3e445db80d31cca12d46b64043800a00f68598015800a019401e8035000e015c00a81df02020c4c0218bf2802b015c225806500aa048404c803d0186077429c9169002a048c034815d057a08e4841875f006d005604c8057089601540ee80c3015a00f402d834b0116024c13d80b31b8200540cd40b380ae00f48a7805a8127030c02b803d00b60d2c032803501360af40498c348117019401b808b223a41b4136409380ca030c836809a80b700d403281dd2236077402b844b01860194056803d006a0af42a0809b006e44bc3af89f5007e3be4909844b083a06dc363876b0612136c599405780ca02b404c803500ae016c06181dd0a72024c15e8541006e1d7c05980bd09ae0594578841d16560e6418440bd83ba019401a87508167019402a8121006a088c3a8409380b6077402b8065012300d488d405b80b6065c04c405b80ca015409080ad0132001c02d81df0202111403482231bc2022c04d82ff1b21022e02a915f0159016e0328007008e077a02bc065000e01e40ef8057006e019402d406980ca260202bc065013200d4131806900ae323a034c00700aa01e4032809903be02b4045827b00d1022e003806500f20264012838700aa0264003806500f2009404d82bd0242088c0ef8eb5006a2cba032d24700c9019e0d891f7027d01960ed808a80ab02b404c803d05da019403380551b42436c02981db1d36393493b8f791d65015602a8065057a260202ac06700ca02b41768099007a001c04880c30126015431381df159217dc20940938512186c5b28bd300263aca048c067013200f4048862324b239342f985f51e762de493b409180ce02b41768099007a0774048861d16ca4b6c168922481230264379916900ce00f41199333039d019e83680658126491c04980ad05da026403380650136079c15a8a4b14863984a17809123b5019603280b1800e0092033c0650126026400380250136260403e800b0c5245a48ed875f1b99019605682ed012600f401a81d903ba1e0485c810100ce01941198f59017d024e04c80110162076c04c8005000e024c57d847f23b5024e056809b013202cc16b80b105da00f401a841104ba02f40c582d1139a398452181dd04660c7c11a80cb07b60ecc04940bd846602b404d8099016202cc208825d0c3a0bb42178035017a3c442ca893e817b02c405682ed013202f40c6825d013600142748ff3048e0f5c61940bd813202cc0038187018e104418a8210816702c40ed8088816302b41768099007a3a6c7268623168617cc045809b01f6430493b408b807a076404540af806a204c502820d0a7e2d6a04ac269012902b600e80988057001c01540ab851e351c01b40a7a48e05f2052c03514661d4449f834d069e35b40058c8e8133001491c408d806a2f1201ec005136e004401e81dd03b226dc01a8629011a02640e9809b0106065c8af893e813300f44db81dd0c5202340ec8233006a00740cb8099127d00f64db803d03b600443b1403d936e00d405080c3007a08cc0e182550b3224b401b809913020af42ca911d0e36096204cc037006a24b412a87f9196d00f64db801d024202844db80c3013212b401a8007059a00f4131806920da015c31286f30e4a17cc0708cdf088204e44e982af1dd62912034c0c30136) (q (ReplayFast.packedGroup 6 0xd46b6800d067600640da801d003e014c2a080a31b22001c10591b30fee2e52013c12d1af100360da800d006a30e4051827700e5003601a800d1ada011c027802700a7007c366404f8d9e0c22023c019083a3bd4184400d806a011c6b68a630d9a00343c94047806e00640da8029002624fc16b82ed073e0192016c019036a0282006cefb2676003200fc9bf04161ac200cc05f0202007c00c8046803f006401b801f003200d40da8445005208cc49f82ed03ce07c440d9230803f30e41388d5c803301e400f81d300be001400c81b5019600b40464019803201e40954019888a470c00c80530ba20774131839500020f1c1e18487188e35b4184804f14c500662228263036a0a5c080802904660b5c0f88395000206d46b680190611014e3038014809f02041a4927c809b08cc018403b8106103c15240398466003a018c00511c600740fc819b001e161c33c883120063c6425680e927ae239a011cd9102b6007a007c00f000a2562007c00f0023181c0088015003a321a00bc5430016037a007c95d0592003c23881f501c6253c00e8d90801f01bc4aa40038602030c0ed8023006e000c01d800e800700c4061830103b6008c01b875f06ba42440eb8543000a000c1aa85251b82020c00b819b03f2239c166867300721c5482888db01ae13c41b88777078a1c0c2568be1229a243201cc09b01060b5c46e89b106d500c692380c320da020c1808023006e00b616e80288047008c139402980260482011c03b210500864e9846b13cd007600e800b0242085401a802900420d641ae80c320a203c44fa8023005a00c401a80071ada2edc105816b0d22332a018c02900160074010835901e20242016c03513ea048410a80070326446a011c03518f1008603a801d805a002c0ed80350896001400e86e7032e12b4076401d8016013c016801d000a0b3400580230d66048400d81b50086078410786d90dae1d5c37f8021049a2692010c021089600c465d81f8803b00140d1812100aa076c01a8007003a02543828039009a00dc16a939500622352026c6370372462c128824f0b3e20b43f582bf162e148c1784039804204842258038805b002c090805503b6001c014844b000a0044010802d090200747f8805305021d9466280398d3208f40268679041a00e407b898a80a7002c008812100aa03ca027c0530016048400d904d009e002c01a80050346274494d8c2114961772027d04d00a604841428137000a0b7c0348d56809b1ae4090844b0072262c34c939104790076011801c805b048402a800700b603ca00ec12100362eca005c02d00ba130c240805900ba130c016803500c60134108801d012e0b74027813b0016019c1ae8e7d168649646e6809a80cf007416e813b042200d418a83f9223a19040388495099d002e09d80350016032c2ca807107ee0c52031c05d098600b40088480809b0174261804c80bb00140268543032e122202cc2d90039013601684808097007415d402d889611e423a805d0096274c4f3802d009a08cc4ac404d843619cc403813f07d2001c2bf80d515f625fc0a385ed0fb62c2c75d81bf0ec237bc3c58115056215242db85690dd100b623a804b0466256401681e103c6018c4c9402d88ea012c09f8479089601741f4821b13ce08cc4ac8029000e149406a86730afe1eac042802d1392013405c80b70dc6464c40189d3084e3c6c1f586df0d061abc098814502bd013609f821b1fba3f0c35089931e063f6c031404b889611e423a805d000e00a419d8067009607340d6804d0a4a00b404287a7046607d2026c479039a06b41908427000e00a419d844b009a00b404280cb01761e9c5f186f7173101360d68479039a00d40bd8c8903ea076c1e7804c8097112c19d847908ea017403383e9000e00a433c805904a6055411982c9241a021403b81fb095e174c3a98787005a14949f191df02e500b619091b900963f1c0f6836906160bc433083f100590166225833b08f211d402e8067191220c419084270676016401a80071a021bdc70a40599062255465d874f0e860c842b5808500b232444ab8063095e252c822849106e20f8c842406787d208cc03392490e9e3c0c393806d12a620c407e406d80f620c4036895c80f70b248ab92f103c2018c0d4406d884e001c41891930dee1afc57d894880cf07d40e681f3035a1cb43a78f0322ae4bc40f0806304390176119805c80c700d403e892d05b20714513405d919a01060fc819b1062238a010c021033500e60038bec806300842258031100200e4090801327d2267201cc021089600c433c86b901ee4e441068022806300c405440218242004c010820503fa00e43ad81048073081433e844b08f2096c10380410266198a010c121002600e4081805d08f2274c13f8021012d017601c810307120e5c09080130676112c00382bb14e21bf438186ed09022bec100805d053900e60d88031889627e2011c0230062001447140318046112c8fb88d48047008c261844b00ce008c26181a30242004c036801f0062076c23780b5089602dc03189f9008602a43f18295044232ec0cb81b90e9e12044d4929b0e4e109c644811d187226740988a5c804701b42378087004600e400289a48047008c090403985c61c040908013003e01ec07781db0676085401a80071cfa0d4c1318d5d2282) (ReplayFast.packedGroup 5 0x1e0034002800b000200440828d910092005a000c00f000a002c78a800f000a004c02f800b002e006401582bd0002002401c8d91001a00d400382010006010c496803a8027003c002800b1e2a003c002800b001a017c6c88017003200ac64380370575001e0078005001600340038afb044a1182002c005001a06b2002c005001a066c006801507d2044c5aa813e801b003c009800b1e2a003c009800b001a006c10d8009002d006e007800d0026002c00b801b1b210036007800d0026002c0008017001200fa00bc04d001d003600780130016000401c8031002e006415e80330007003c02f833b006a001c000802f004e00740ef85670ad2069c0df8003178a24fc0068c3505da011406085b50059005e0078013007200c4003801713ce260c4188afb13b9005e00780170025007602f80250045006e0e6821b099611640f24013801e006c0098f1480370054303801c802700142258012801311c46c84001800a000400d81db0186075c0078057003e24b4004401b8036008401480610336364401bc46500fd00a6007806100ae012c0cd8d9108d601fa010c00f003600e4030802900623644010847124bd00866c88021006100a6030801d9286004e00780390026010200dc00f001600f2009c0d5002a004c41886751e92023a009c9b310d6086a007c005000200a400d801303b60074035800f2725006e02f8028801f006c0074031842a00c2004c009006d011613181e6807f098c244403b842a098c879403384c63fb2006c00d16f500be0068cb0805b003464c4027801a31f2011c00d1965007600e80130946004c0e8812105b60a1413c802f000a1ae406f81211622364461c80190066066c0fc80510a5e37ec7538bb711ce23543dd88e311b6234405b80ef08ae454429e810d0d0500660118c388027329c006c0191622004c006802700750036006802706ea35b2006c00d0027011c15e802704850036013803b0676004c016800d036a036c055803f024100ee022803a804f06d40134047836a006400680b1013500fe16e803b827600346418036801b06d4006802780060064050400d805a030c0068035036a00ec5e2401f85de1c1498c400d801a09ec09d400d819e009c00681b5006a007c01b814d187209dc60a401f836a00d44fa8019007e098c0db86c90e1a35b400f8304804f011c00c81b5009e00dc2a08375004d013e023800d04c6032c1ca804f1ad9011e00680471ada00b4029807d003a005430380cb0b2a09041ca8f7f04bd014e00e8028808f06d40448263003200346b6802d003e0c241a181410629007e1ca80ca801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33085 : (runProg 6 (evenMask 217) (s33085,get4 s33085 0) p33085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h22 h28 h40 h76 h78 h84 h86 h88 h92 h104 h106 h114 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s33085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4172 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1084 22),(R Z5490 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2138,Z7028,Z2138,Z2138⟩,⟨(R u127 Z3062 127),Z7763,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4753 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1323,(R Z5770 u106 106),Z1323,Z1323⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7181 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3318⟩,⟨⟨Z390,(R (R Z4995 u76 76) u106 106),Z390,Z390⟩,⟨Z1712,Z6790,Z1712,Z1712⟩,⟨(R u49 Z2548 49),(R (R Z7381 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618⟩,⟨⟨(R u79 Z742 79),(R (R Z5124 u14 14) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z6908,Z1905,Z1905⟩,⟨(R u63 Z2826 63),(R (R Z7657 u28 28) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),(R Z5569 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,Z7049,Z2154,Z2154⟩,⟨(R Z3118 u128 128),(R (R Z7799 u40 40) u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5821 u106 106),Z1382,Z1382⟩,⟨Z2339,(R (R Z7227 u28 28) u92 92),Z2339,Z2339⟩,Z3392⟩,⟨⟨(R u65 Z441 65),(R (R Z5022 u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1796,Z6836,Z1796,Z1796⟩,⟨(R u113 Z2636 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨(R u79 Z794 79),(R (R Z5142 u14 14) u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1934,Z6937,Z1934,Z1934⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7678 u28 28) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4560,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5705,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2236 u111 111),(R (R Z7116 u28 28) u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3166 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z277,Z4890,Z277,Z277⟩,⟨Z1491,Z5866,Z1491,Z1491⟩,⟨(R (R Z2396 u78 78) u106 106),Z7251,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3467⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5051 u76 76),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,⟨(R u84 Z2692 84),(R (R Z7568 u28 28) u92 92),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3722⟩,⟨⟨(R Z940 u20 20),(R (R Z5161 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u104 104),(R (R Z6980 u28 28) u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7712 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4666 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1287,(R Z5734 u106 106),Z1287,Z1287⟩,⟨Z2253,(R (R Z7155 u40 40) u104 104),Z2253,Z2253⟩,⟨(R u63 Z3233 63),Z7850,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4916 u14 14) u76 76) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1606,Z6743,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z7281,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3542⟩,⟨⟨(R Z589 u28 28),(R (R Z5103 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1860,Z6881,Z1860,Z1860⟩,⟨(R u113 Z2745 113),(R (R Z7638 u28 28) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨Z1023,(R (R Z5184 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z2029 u111 111),Z7004,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2995,Z7746,Z2995,Z2995⟩,(R (R Z4144 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4176 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1094 22),(R Z5514 u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2142,Z7034,Z2142,Z2142⟩,⟨Z3073,Z7767,Z3073,Z3073⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4757 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1333,Z5777,Z1333,Z1333⟩,⟨Z2295,Z7194,Z2295,Z2295⟩,Z3323⟩,⟨⟨(R Z401 u104 104),(R Z5006 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1737,Z6815,Z1737,Z1737⟩,⟨Z2594,(R (R Z7424 u28 28) u92 92),Z2594,Z2594⟩,Z3633⟩,⟨⟨(R u79 Z748 79),(R (R Z5129 u14 14) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z6912,Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R (R Z7662 u28 28) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4444 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1165 88),Z5604,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2197,(R (R Z7070 u28 28) u92 92),Z2197,Z2197⟩,⟨(R (R Z3123 u92 92) u128 128),Z7810,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z4823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5839 u106 106),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2345 u111 111),(R (R Z7232 u28 28) u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3412⟩,⟨⟨(R u65 Z450 65),(R (R Z5029 u76 76) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1800,Z6842,Z1800,Z1800⟩,⟨Z2658,Z7459,Z2658,Z2658⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5146 u14 14) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,Z6943,Z1944,Z1944⟩,⟨(R u88 Z2892 88),(R (R Z7682 u28 28) u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4576,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1262,Z5714,Z1262,Z1262⟩,⟨(R Z2241 u111 111),Z7131,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3211 126),(R (R Z7832 u40 40) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4899,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1497 u95 95),Z6716,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2477 u47 47),Z7256,(R Z2477 u47 47),(R Z2477 u47 47)⟩,Z3495⟩,⟨⟨(R u15 Z519 15),(R (R Z5089 u14 14) u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1832,(R (R Z6865 u40 40) u104 104),Z1832,Z1832⟩,⟨(R u49 Z2705 49),(R (R Z7581 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3742⟩,⟨⟨(R u84 Z950 84),(R (R Z5168 u14 14) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z6988,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z7716 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1295,Z5741,Z1295,Z1295⟩,⟨Z2257,Z7159,Z2257,Z2257⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u79 Z346 79),(R Z4952 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z6752 u28 28) u92 92),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2534 113),Z7286,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3561⟩,⟨⟨(R u15 Z634 15),(R (R Z5107 u14 14) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1867 u104 104),Z6891,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u22 Z2766 22),(R (R Z7642 u28 28) u92 92),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3799⟩,⟨⟨Z1063,(R (R Z5190 u14 14) u78 78),Z1063,Z1063⟩,⟨Z2107,Z7012,Z2107,Z2107⟩,⟨Z3018,(R (R Z7751 u40 40) u104 104),Z3018,Z3018⟩,(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4184 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z5539,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2146,Z7040,Z2146,Z2146⟩,⟨(R Z3094 u28 28),(R (R Z7778 u40 40) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4761 u14 14) u78 78) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1337 u92 92),(R Z5796 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2318 u47 47),Z7198,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),(R Z5010 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1761 u114 114),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2621 113),(R (R Z7431 u28 28) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3642⟩,⟨⟨(R u15 Z763 15),(R (R Z5133 u14 14) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1922,Z6916,Z1922,Z1922⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1181 u95 95),Z5647,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2217,(R (R Z7100 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7819 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4856,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1466,(R Z5844 u106 106),Z1466,Z1466⟩,⟨Z2350,(R (R Z7236 u28 28) u92 92),Z2350,Z2350⟩,Z3436⟩,⟨⟨Z463,(R (R Z5036 u76 76) u106 106),Z463,Z463⟩,⟨Z1812,Z6846,Z1812,Z1812⟩,⟨(R Z2671 u20 20),(R (R Z7471 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5152 u14 14) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1958,(R (R Z6964 u40 40) u104 104),Z1958,Z1958⟩,⟨(R u49 Z2917 49),(R (R Z7686 u28 28) u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4624 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1268,Z5719,Z1268,Z1268⟩,⟨Z2245,Z7135,Z2245,Z2245⟩,⟨(R u126 Z3221 126),Z7837,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z300,(R (R (R Z4908 u14 14) u76 76) u78 78),Z300,Z300⟩,⟨(R u22 Z1502 22),(R (R Z6724 u40 40) u104 104),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z7272 u40 40) u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3506⟩,⟨⟨(R u79 Z555 79),(R (R Z5093 u14 14) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1843 u40 40),Z6869,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2727 113),(R (R Z7615 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3759⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6994 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2981,Z7725,Z2981,Z2981⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1305,Z5750,Z1305,Z1305⟩,⟨Z2261,Z7165,Z2261,Z2261⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,⟨⟨Z364,(R Z4969 u76 76),Z364,Z364⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6759,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z7302,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩,⟨⟨(R u79 Z659 79),(R (R Z5111 u14 14) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,⟨(R u126 Z2787 126),(R (R Z7647 u28 28) u92 92),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3829⟩,⟨⟨(R Z1070 u86 86),Z5425,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,(R (R Z7018 u40 40) u104 104),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z7755,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4344 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5548,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2150,Z7044,Z2150,Z2150⟩,⟨Z3099,Z7788,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4765 u14 14) u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1361,Z5805,Z1361,Z1361⟩,⟨Z2328,(R (R Z7215 u28 28) u92 92),Z2328,Z2328⟩,Z3355⟩,⟨⟨(R u1 Z426 1),(R Z5015 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1770,(R (R Z6828 u28 28) u92 92),Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z7439,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3651⟩,⟨⟨(R u15 Z767 15),(R (R Z5138 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,Z6929,Z1930,Z1930⟩,⟨(R Z2880 u40 40),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),Z5668,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R (R Z7824 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u22 Z259 22),Z4866,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1480,(R Z5850 u106 106),Z1480,Z1480⟩,⟨Z2376,Z7244,Z2376,Z2376⟩,Z3462⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5043 u76 76),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1817,Z6853,Z1817,Z1817⟩,⟨(R u84 Z2682 84),Z7481,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3716⟩,⟨⟨(R u84 Z904 84),(R (R Z5157 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1968,(R (R Z6976 u28 28) u92 92),Z1968,Z1968⟩,⟨(R u49 Z2932 49),Z7694,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4036⟩⟩,⟨⟨⟨Z87,Z4640,Z87,Z87⟩,⟨Z1282,Z5728,Z1282,Z1282⟩,⟨Z2249,Z7149,Z2249,Z2249⟩,⟨(R (R u126 Z3225 126) u128 128),Z7844,(R (R u126 Z3225 126) u128 128),(R (R u126 Z3225 126) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4912 u14 14) u76 76) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u126 Z1530 126),Z6731,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2509 49),(R (R Z7276 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3533⟩,⟨⟨Z567,(R (R Z5098 u14 14) u78 78),Z567,Z567⟩,⟨Z1852,Z6875,Z1852,Z1852⟩,⟨(R u113 Z2738 113),(R (R Z7633 u28 28) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5179 u14 14) u78 78),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6998,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2989,Z7736,Z2989,Z2989⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4741 u76 76),Z141,Z141⟩,⟨Z1319,Z5759,Z1319,Z1319⟩,⟨Z2276,Z7172,Z2276,Z2276⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4975 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6777,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z7343,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨(R u15 Z728 15),(R (R Z5118 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,Z6902,Z1896,Z1896⟩,⟨(R u63 Z2808 63),(R (R Z7651 u28 28) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3842⟩,⟨⟨Z1075,Z5461,Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z7022,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),Z7759,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4160 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4173 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1085 22),Z5503,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2139,Z7029,Z2139,Z2139⟩,⟨(R u127 Z3063 127),Z7764,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4754 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1324,(R Z5771 u106 106),Z1324,Z1324⟩,⟨(R (R Z2292 u76 76) u106 106),Z7191,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3319⟩,⟨⟨(R u88 Z391 88),(R Z4998 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1723,Z6791,Z1723,Z1723⟩,⟨(R u49 Z2549 49),Z7390,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩,⟨⟨(R u79 Z743 79),(R (R Z5125 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,Z6909,Z1906,Z1906⟩,⟨(R u127 Z2834 127),(R (R Z7658 u28 28) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4408,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),Z5573,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,Z7050,Z2155,Z2155⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7801 u40 40) u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4819 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,Z5826,Z1383,Z1383⟩,⟨Z2340,(R (R Z7228 u28 28) u92 92),Z2340,Z2340⟩,Z3395⟩,⟨⟨(R u65 Z446 65),(R Z5023 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1797,Z6837,Z1797,Z1797⟩,⟨Z2645,Z7448,Z2645,Z2645⟩,Z3666⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5143 u14 14) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1941,(R (R Z6939 u40 40) u104 104),Z1941,Z1941⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7679 u28 28) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4564 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5708,Z1235,Z1235⟩,⟨(R Z2237 u111 111),(R (R Z7117 u28 28) u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3208 126),(R (R Z7829 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z286,Z4891,Z286,Z286⟩,⟨(R Z1494 u95 95),Z5869,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2454,Z7252,Z2454,Z2454⟩,Z3488⟩,⟨⟨Z512,(R Z5052 u76 76),Z512,Z512⟩,⟨Z1826,Z6861,Z1826,Z1826⟩,⟨(R u84 Z2693 84),(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3733⟩,⟨⟨(R Z941 u20 20),(R (R Z5162 u14 14) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1973 u104 104),(R (R Z6981 u28 28) u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7713 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4668 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1288,(R Z5736 u106 106),Z1288,Z1288⟩,⟨Z2254,(R (R Z7156 u40 40) u104 104),Z2254,Z2254⟩,⟨(R u63 Z3234 63),Z7852,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4917 u14 14) u76 76) u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z6745,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2531 113),Z7282,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3543⟩,⟨⟨(R Z590 u28 28),(R (R Z5104 u14 14) u78 78),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1864,Z6884,Z1864,Z1864⟩,⟨Z2750,(R (R Z7639 u28 28) u92 92),Z2750,Z2750⟩,Z3774⟩,⟨⟨(R u22 Z1025 22),(R (R Z5185 u14 14) u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2083,Z7006,Z2083,Z2083⟩,⟨(R u126 Z2998 126),(R (R Z7748 u40 40) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩,(R (R Z4145 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4178 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1095 22),(R Z5525 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2143,Z7035,Z2143,Z2143⟩,⟨Z3082,Z7768,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4758 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1334,Z5779,Z1334,Z1334⟩,⟨Z2300,(R (R Z7195 u40 40) u104 104),Z2300,Z2300⟩,Z3324⟩,⟨⟨Z406,(R Z5007 u76 76),Z406,Z406⟩,⟨Z1751,Z6816,Z1751,Z1751⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),(R (R Z5130 u14 14) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,Z6913,Z1918,Z1918⟩,⟨(R u127 Z2847 127),(R (R Z7663 u28 28) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z5605,Z1167,Z1167⟩,⟨Z2198,(R (R Z7075 u40 40) u104 104),Z2198,Z2198⟩,⟨(R u63 Z3136 63),Z7813,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4834,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5840 u106 106),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2347 u111 111),(R (R Z7233 u28 28) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3418⟩,⟨⟨(R u65 Z452 65),(R Z5030 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1808,Z6843,Z1808,Z1808⟩,⟨Z2664,(R (R Z7461 u40 40) u104 104),Z2664,Z2664⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5148 u14 14) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,Z6944,Z1955,Z1955⟩,⟨(R u88 Z2898 88),(R (R Z7683 u28 28) u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4580,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1264,Z5715,Z1264,Z1264⟩,⟨Z2242,Z7132,Z2242,Z2242⟩,⟨(R u126 Z3212 126),Z7833,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4901,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1499 u95 95),(R (R Z6719 u28 28) u92 92),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7258 u40 40) u104 104),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3496⟩,⟨⟨(R u15 Z531 15),(R (R Z5090 u14 14) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1833,(R (R Z6866 u40 40) u104 104),Z1833,Z1833⟩,⟨(R u49 Z2706 49),Z7587,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3746⟩,⟨⟨(R u84 Z951 84),(R (R Z5169 u14 14) u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1989,Z6989,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R (R Z7717 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1296,Z5745,Z1296,Z1296⟩,⟨Z2258,Z7160,Z2258,Z2258⟩,(R u127 Z3253 127)⟩,⟨⟨Z349,(R Z4958 u76 76),Z349,Z349⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z6753,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2535 113),Z7288,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3572⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1868,(R (R Z6894 u40 40) u104 104),Z1868,Z1868⟩,⟨(R u22 Z2769 22),(R (R Z7644 u28 28) u92 92),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3823⟩,⟨⟨Z1064,Z5421,Z1064,Z1064⟩,⟨Z2108,Z7014,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R (R Z7752 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4150 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5543,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2147,(R (R Z7041 u28 28) u92 92),Z2147,Z2147⟩,⟨(R Z3095 u28 28),(R (R Z7779 u40 40) u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z194,(R (R Z4762 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1338 u92 92),(R Z5797 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2319 u47 47),Z7199,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3351⟩,⟨⟨(R u1 Z415 1),(R Z5012 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z6824 u28 28) u92 92),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2622 113),(R (R Z7432 u28 28) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3644⟩,⟨⟨(R u15 Z764 15),(R (R Z5134 u14 14) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6917,Z1923,Z1923⟩,⟨Z2855,(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),Z2855,Z2855⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5654,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,Z7106,Z2218,Z2218⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7821 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z244,Z4860,Z244,Z244⟩,⟨(R Z1471 u31 31),(R Z5845 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2353,(R (R Z7237 u28 28) u92 92),Z2353,Z2353⟩,Z3437⟩,⟨⟨Z475,(R (R Z5038 u76 76) u106 106),Z475,Z475⟩,⟨Z1813,Z6847,Z1813,Z1813⟩,⟨Z2678,(R (R Z7472 u40 40) u104 104),Z2678,Z2678⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5153 u14 14) u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1959,(R (R Z6971 u28 28) u92 92),Z1959,Z1959⟩,⟨(R u49 Z2920 49),(R (R Z7687 u28 28) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4033⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4628,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1273,Z5722,Z1273,Z1273⟩,⟨Z2246,Z7136,Z2246,Z2246⟩,⟨(R u126 Z3222 126),Z7839,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4909 u14 14) u76 76) u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u22 Z1505 22),Z6726,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7273 u40 40) u104 104),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3527⟩,⟨⟨(R u79 Z556 79),(R (R Z5094 u14 14) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1846,Z6870,Z1846,Z1846⟩,⟨(R u113 Z2731 113),(R (R Z7616 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2015,Z6995,Z2015,Z2015⟩,⟨(R Z2986 u62 62),Z7730,(R Z2986 u62 62),(R Z2986 u62 62)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4733 u14 14) u76 76) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1306,(R Z5754 u106 106),Z1306,Z1306⟩,⟨Z2262,Z7166,Z2262,Z2262⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z374 u24 24),(R Z4971 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6761,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3591⟩,⟨⟨(R u79 Z660 79),(R (R Z5112 u14 14) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,Z6899,Z1873,Z1873⟩,⟨(R u126 Z2793 126),(R (R Z7648 u28 28) u92 92),(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3830⟩,⟨⟨(R Z1071 u86 86),Z5428,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,(R (R Z7019 u40 40) u104 104),Z2128,Z2128⟩,⟨(R u127 Z3045 127),Z7756,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4348,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5556,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2151,Z7045,Z2151,Z2151⟩,⟨Z3100,Z7789,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4766 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5812,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2329,Z7216,Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R Z5017 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1787,Z6829,Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z7440,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3658⟩,⟨⟨(R u15 Z768 15),(R (R Z5139 u14 14) u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,(R (R Z6934 u28 28) u92 92),Z1931,Z1931⟩,⟨(R Z2881 u24 24),(R (R Z7673 u28 28) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4538,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5680 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2229,(R (R Z7112 u28 28) u92 92),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z7825 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4884 u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1481,Z5857,Z1481,Z1481⟩,⟨(R u126 Z2377 126),Z7245,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3463⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5044 u76 76),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1818,Z6854,Z1818,Z1818⟩,⟨(R u84 Z2683 84),Z7484,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3718⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R (R Z5158 u14 14) u78 78) u106 106),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1969,(R (R Z6977 u28 28) u92 92),Z1969,Z1969⟩,⟨(R u113 Z2940 113),Z7695,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R (R Z4049 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4652 u106 106),Z88,Z88⟩,⟨Z1283,Z5729,Z1283,Z1283⟩,⟨Z2250,(R (R Z7152 u40 40) u104 104),Z2250,Z2250⟩,⟨(R (R u126 Z3226 126) u128 128),Z7845,(R (R u126 Z3226 126) u128 128),(R (R u126 Z3226 126) u128 128)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4913 u14 14) u76 76) u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u126 Z1533 126),(R (R Z6736 u28 28) u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2511 49),(R (R Z7277 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3536⟩,⟨⟨Z580,(R (R Z5099 u14 14) u78 78),Z580,Z580⟩,⟨Z1853,Z6876,Z1853,Z1853⟩,⟨(R u113 Z2739 113),(R (R Z7634 u28 28) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5180 u14 14) u78 78),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6999,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2990 u62 62),Z7738,(R Z2990 u62 62),(R Z2990 u62 62)⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z4744 u76 76) u106 106),Z146,Z146⟩,⟨Z1320,(R Z5761 u106 106),Z1320,Z1320⟩,⟨Z2285,Z7173,Z2285,Z2285⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4980 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6781 u28 28) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),Z7348,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3615⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1899,(R (R Z6905 u28 28) u92 92),Z1899,Z1899⟩,⟨(R u63 Z2811 63),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3843⟩,⟨⟨(R u22 Z1081 22),Z5465,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2134 u106 106),Z7024,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z7760,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4164 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4174 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1086 22),Z5506,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2140,Z7030,Z2140,Z2140⟩,⟨Z3068,Z7765,Z3068,Z3068⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4755 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1331,(R Z5772 u106 106),Z1331,Z1331⟩,⟨(R Z2293 u76 76),Z7192,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3320⟩,⟨⟨(R u88 Z393 88),(R Z5002 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1735,(R (R Z6811 u40 40) u104 104),Z1735,Z1735⟩,⟨(R u49 Z2550 49),(R (R Z7416 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3620⟩,⟨⟨(R u79 Z744 79),(R (R Z5127 u14 14) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R Z6910 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4432,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),Z5581,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2156,Z7051,Z2156,Z2156⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7802 u40 40) u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z4820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1387,Z5832,Z1387,Z1387⟩,⟨(R Z2342 u111 111),(R (R Z7229 u28 28) u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3397⟩,⟨⟨(R u65 Z447 65),(R Z5025 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1798,Z6839,Z1798,Z1798⟩,⟨Z2647,Z7451,Z2647,Z2647⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5144 u14 14) u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,Z6941,Z1942,Z1942⟩,⟨Z2886,(R (R Z7680 u28 28) u92 92),Z2886,Z2886⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1239,(R Z5710 u106 106),Z1239,Z1239⟩,⟨(R Z2238 u111 111),(R (R Z7121 u40 40) u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3209 126),(R (R Z7830 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4892,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1495 u95 95),Z6713,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2475 u40 40) u47 47),Z7253,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,Z3489⟩,⟨⟨(R u15 Z513 15),(R Z5054 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1827,(R (R Z6863 u40 40) u104 104),Z1827,Z1827⟩,⟨(R Z2694 u114 114),(R (R Z7576 u28 28) u92 92),(R Z2694 u114 114),(R Z2694 u114 114)⟩,Z3735⟩,⟨⟨(R u84 Z948 84),(R (R Z5163 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1974 u104 104),(R (R Z6985 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7714 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1293,Z5739,Z1293,Z1293⟩,⟨Z2255,(R (R Z7157 u40 40) u104 104),Z2255,Z2255⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4918 u14 14) u76 76) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z6746,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2532 113),Z7284,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3553⟩,⟨⟨(R Z591 u28 28),(R (R Z5105 u14 14) u78 78),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1865 u104 104),Z6886,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2753,(R (R Z7640 u28 28) u92 92),Z2753,Z2753⟩,Z3793⟩,⟨⟨(R u22 Z1026 22),(R (R Z5187 u14 14) u78 78),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2084,Z7007,Z2084,Z2084⟩,⟨(R u126 Z3004 126),(R (R Z7749 u40 40) u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩,(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4180 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1096 22),(R Z5535 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2144,Z7036,Z2144,Z2144⟩,⟨Z3085,(R (R Z7776 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4759 u14 14) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1335 u92 92),Z5783,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2303,Z7196,Z2303,Z2303⟩,Z3325⟩,⟨⟨(R u1 Z408 1),(R Z5008 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z6818 u28 28) u92 92),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u49 Z2598 49),(R (R Z7428 u28 28) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3639⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z5131 u14 14) u78 78) u106 106),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1919,Z6914,Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R (R Z7665 u28 28) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,Z5611,Z1168,Z1168⟩,⟨(R Z2212 u47 47),Z7080,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3139 63),Z7816,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4852 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5841 u106 106),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2348,(R (R Z7234 u28 28) u92 92),Z2348,Z2348⟩,Z3432⟩,⟨⟨Z455,(R Z5032 u76 76),Z455,Z455⟩,⟨Z1809,Z6844,Z1809,Z1809⟩,⟨(R Z2669 u20 20),(R (R Z7469 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5149 u14 14) u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1956,Z6945,Z1956,Z1956⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7684 u28 28) u92 92),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4584,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1265,Z5717,Z1265,Z1265⟩,⟨Z2243,Z7133,Z2243,Z2243⟩,⟨(R u126 Z3213 126),Z7835,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4906 u14 14) u76 76) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1500,Z6720,Z1500,Z1500⟩,⟨(R (R Z2479 u40 40) u47 47),Z7263,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,Z3498⟩,⟨⟨(R u79 Z550 79),(R (R Z5091 u14 14) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1834,(R (R Z6867 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R (R Z7598 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩,⟨⟨(R u84 Z952 84),(R (R Z5170 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1990,Z6991,Z1990,Z1990⟩,⟨Z2961,Z7721,Z2961,Z2961⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1297,Z5747,Z1297,Z1297⟩,⟨Z2259,Z7162,Z2259,Z2259⟩,(R u127 Z3254 127)⟩,⟨⟨Z353,(R Z4962 u76 76),Z353,Z353⟩,⟨(R u88 Z1646 88),Z6754,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2536 113),Z7290,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩,⟨⟨(R u79 Z657 79),(R (R Z5109 u14 14) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1869 u104 104),Z6895,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2781 126),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3826⟩,⟨⟨Z1065,Z5422,Z1065,Z1065⟩,⟨Z2121,Z7015,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5544 u106 106),Z1129,Z1129⟩,⟨Z2148,Z7042,Z2148,Z2148⟩,⟨(R Z3096 u28 28),(R (R Z7780 u40 40) u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4763 u14 14) u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1339,(R Z5798 u106 106),Z1339,Z1339⟩,⟨Z2326,Z7200,Z2326,Z2326⟩,Z3352⟩,⟨⟨(R u1 Z423 1),(R Z5013 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z6826 u28 28) u92 92),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2623 113),(R (R Z7433 u28 28) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3645⟩,⟨⟨(R u15 Z765 15),(R (R Z5135 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1924,(R (R Z6920 u28 28) u92 92),Z1924,Z1924⟩,⟨Z2859,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),Z2859,Z2859⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4482,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5656 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,(R (R Z7107 u28 28) u92 92),Z2219,Z2219⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7822 u40 40) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z247,(R Z4861 u106 106),Z247,Z247⟩,⟨Z1478,(R Z5847 u106 106),Z1478,Z1478⟩,⟨Z2359,(R (R Z7241 u40 40) u104 104),Z2359,Z2359⟩,Z3439⟩,⟨⟨(R Z484 u14 14),(R (R Z5039 u76 76) u106 106),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1814,(R (R Z6849 u40 40) u104 104),Z1814,Z1814⟩,⟨(R u84 Z2680 84),(R (R Z7473 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3701⟩,⟨⟨Z864,(R (R Z5154 u14 14) u78 78),Z864,Z864⟩,⟨Z1960,(R (R Z6972 u28 28) u92 92),Z1960,Z1960⟩,⟨(R u49 Z2921 49),(R (R Z7690 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4634,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,Z5723,Z1274,Z1274⟩,⟨Z2247,(R (R Z7138 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u126 Z3223 126),Z7841,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4910 u14 14) u76 76) u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1511 22),Z6728,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z7274 u40 40) u104 104),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3528⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1847,Z6873,Z1847,Z1847⟩,⟨(R u113 Z2732 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2019,Z6996,Z2019,Z2019⟩,⟨(R Z2987 u62 62),(R (R Z7734 u40 40) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4737 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5757,Z1307,Z1307⟩,⟨Z2273,Z7167,Z2273,Z2273⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4972 u76 76) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6762,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z7339 u28 28) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3595⟩,⟨⟨(R Z669 u78 78),(R (R Z5113 u14 14) u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1892,Z6900,Z1892,Z1892⟩,⟨(R (R Z2802 u86 86) u114 114),(R (R Z7649 u28 28) u92 92),(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,Z3831⟩,⟨⟨(R Z1072 u86 86),Z5455,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z7020 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),Z7757,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4356,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1155 u31 31),(R Z5559 u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2152,(R (R Z7046 u40 40) u104 104),Z2152,Z2152⟩,⟨Z3105,(R (R Z7797 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z212 1),Z4799,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5818 u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2330,(R (R Z7220 u40 40) u104 104),Z2330,Z2330⟩,Z3359⟩,⟨⟨(R u65 Z437 65),(R Z5018 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1788,(R (R Z6832 u40 40) u104 104),Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z7441,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩,⟨⟨(R u79 Z792 79),(R (R Z5140 u14 14) u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1932,Z6935,Z1932,Z1932⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7674 u28 28) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4554,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5689 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2230,(R (R Z7113 u28 28) u92 92),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u22 Z266 22),(R Z4885 u106 106),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1482,Z5858,Z1482,Z1482⟩,⟨(R u126 Z2382 126),Z7247,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3464⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5045 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1820,(R (R Z6856 u40 40) u104 104),Z1820,Z1820⟩,⟨Z2690,Z7486,Z2690,Z2690⟩,Z3719⟩,⟨⟨Z917,(R (R Z5159 u14 14) u78 78),Z917,Z917⟩,⟨Z1970,(R (R Z6978 u28 28) u92 92),Z1970,Z1970⟩,⟨(R u113 Z2943 113),(R (R Z7698 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R (R Z4052 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4660 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1285,(R Z5732 u106 106),Z1285,Z1285⟩,⟨Z2251,(R (R Z7153 u40 40) u104 104),Z2251,Z2251⟩,⟨(R (R u126 Z3227 126) u128 128),Z7846,(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z4914 u14 14) u76 76) u78 78) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u126 Z1539 126),Z6738,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 Z2518 49),Z7278,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3538⟩,⟨⟨Z587,(R (R Z5100 u14 14) u78 78),Z587,Z587⟩,⟨Z1858,Z6877,Z1858,Z1858⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5181 u14 14) u78 78),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7000,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2991 u62 62),(R (R Z7741 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R Z4747 u76 76),Z159,Z159⟩,⟨Z1321,Z5765,Z1321,Z1321⟩,⟨(R Z2289 u106 106),(R (R Z7176 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u88 Z382 88),(R Z4981 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6786 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z7365,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨(R u15 Z735 15),(R (R Z5122 u14 14) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1900,Z6906,Z1900,Z1900⟩,⟨(R u63 Z2814 63),(R (R Z7654 u28 28) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨(R u22 Z1082 22),Z5469,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2135,Z7026,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z7761,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4168 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4175 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1093 22),Z5510,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2141,Z7032,Z2141,Z2141⟩,⟨Z3071,Z7766,Z3071,Z3071⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4756 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1332,Z5775,Z1332,Z1332⟩,⟨(R (R Z2294 u76 76) u106 106),Z7193,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3321⟩,⟨⟨(R u88 Z396 88),(R (R Z5005 u76 76) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1736,Z6813,Z1736,Z1736⟩,⟨(R u49 Z2551 49),(R (R Z7423 u28 28) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3632⟩,⟨⟨(R u79 Z747 79),(R (R Z5128 u14 14) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z6911,Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R (R Z7661 u28 28) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4440,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),Z5599,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z7052,Z2189,Z2189⟩,⟨(R (R Z3122 u92 92) u128 128),Z7805,(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z4822,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5833,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3399⟩,⟨⟨(R u65 Z449 65),(R Z5027 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1799,(R (R Z6841 u40 40) u104 104),Z1799,Z1799⟩,⟨Z2652,(R (R Z7454 u40 40) u104 104),Z2652,Z2652⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5145 u14 14) u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z6942,Z1943,Z1943⟩,⟨(R u88 Z2889 88),(R (R Z7681 u28 28) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1260,Z5713,Z1260,Z1260⟩,⟨(R Z2240 u111 111),Z7127,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3210 126),(R (R Z7831 u40 40) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4898,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1496 u95 95),Z6714,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2476 u40 40) u47 47),Z7255,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3493⟩,⟨⟨(R u15 Z518 15),(R (R Z5088 u14 14) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1828,(R (R Z6864 u40 40) u104 104),Z1828,Z1828⟩,⟨Z2700,(R (R Z7577 u28 28) u92 92),Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u84 Z949 84),(R (R (R Z5165 u14 14) u78 78) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1976 u104 104),Z6987,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7715 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4094 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1294,Z5740,Z1294,Z1294⟩,⟨Z2256,Z7158,Z2256,Z2256⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1629 u28 28) u31 31),Z6749,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u113 Z2533 113),Z7285,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3555⟩,⟨⟨Z618,(R (R Z5106 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1866 u104 104),(R (R Z6889 u28 28) u92 92),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u22 Z2757 22),(R (R Z7641 u28 28) u92 92),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3794⟩,⟨⟨(R u22 Z1027 22),(R (R Z5188 u14 14) u78 78),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2095,(R (R Z7009 u40 40) u104 104),Z2095,Z2095⟩,⟨(R (R Z3015 u106 106) u114 114),(R (R Z7750 u40 40) u104 104),(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩,(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4182 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5538,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2145,Z7038,Z2145,Z2145⟩,⟨(R Z3093 u28 28),(R (R Z7777 u40 40) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4760 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1336 u92 92),Z5784,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2304,Z7197,Z2304,Z2304⟩,Z3326⟩,⟨⟨(R u1 Z411 1),(R Z5009 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1760 u106 106),(R (R Z6819 u28 28) u92 92),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2610 49),(R (R Z7429 u28 28) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3641⟩,⟨⟨Z758,(R (R Z5132 u14 14) u78 78),Z758,Z758⟩,⟨Z1920,Z6915,Z1920,Z1920⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4456,Z35,Z35⟩,⟨Z1171,Z5622,Z1171,Z1171⟩,⟨(R Z2214 u47 47),Z7096,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4855,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1393 u95 95),(R Z5843 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2349,(R (R Z7235 u28 28) u92 92),Z2349,Z2349⟩,Z3434⟩,⟨⟨Z459,(R Z5034 u76 76),Z459,Z459⟩,⟨Z1810,Z6845,Z1810,Z1810⟩,⟨(R Z2670 u20 20),(R (R Z7470 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1957,(R (R Z6959 u28 28) u92 92),Z1957,Z1957⟩,⟨Z2912,(R (R Z7685 u28 28) u92 92),Z2912,Z2912⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4596 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1267,(R Z5718 u106 106),Z1267,Z1267⟩,⟨Z2244,Z7134,Z2244,Z2244⟩,⟨(R u126 Z3220 126),Z7836,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4907 u14 14) u76 76) u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1501,Z6721,Z1501,Z1501⟩,⟨Z2493,(R (R Z7265 u40 40) u104 104),Z2493,Z2493⟩,Z3505⟩,⟨⟨(R u79 Z551 79),(R (R Z5092 u14 14) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1838,(R (R Z6868 u40 40) u104 104),Z1838,Z1838⟩,⟨(R u49 Z2719 49),(R (R Z7612 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨Z969,(R (R (R Z5172 u14 14) u78 78) u106 106),Z969,Z969⟩,⟨(R (R Z2001 u40 40) u47 47),Z6993,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2965,Z7724,Z2965,Z2965⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1298,Z5748,Z1298,Z1298⟩,⟨Z2260,Z7163,Z2260,Z2260⟩,(R u127 Z3257 127)⟩,⟨⟨Z354,(R Z4968 u76 76),Z354,Z354⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z6757 u40 40) u104 104),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2537 113),Z7292,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3578⟩,⟨⟨(R u79 Z658 79),(R (R Z5110 u14 14) u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1870 u104 104),Z6896,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2782,(R (R Z7646 u28 28) u92 92),Z2782,Z2782⟩,Z3828⟩,⟨⟨Z1069,Z5423,Z1069,Z1069⟩,⟨Z2122,(R (R Z7017 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u63 Z3030 63),Z7754,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4153 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5547,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2149,Z7043,Z2149,Z2149⟩,⟨(R Z3097 u28 28),(R (R Z7781 u40 40) u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4764 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1340 u92 92),(R Z5800 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2327,Z7201,Z2327,Z2327⟩,Z3353⟩,⟨⟨(R u1 Z424 1),(R (R Z5014 u76 76) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1765,(R (R Z6827 u28 28) u92 92),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z7437 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3649⟩,⟨⟨(R u15 Z766 15),(R (R Z5136 u14 14) u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,Z6927,Z1929,Z1929⟩,⟨Z2860,(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),Z2860,Z2860⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5659,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2223,(R (R Z7108 u28 28) u92 92),Z2223,Z2223⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7823 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4864,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1479,(R Z5848 u106 106),Z1479,Z1479⟩,⟨(R (R Z2373 u14 14) u62 62),Z7243,(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,Z3460⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5040 u76 76) u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1815,Z6851,Z1815,Z1815⟩,⟨Z2681,Z7477,Z2681,Z2681⟩,Z3703⟩,⟨⟨(R Z888 u20 20),(R (R Z5155 u14 14) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1967,(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),Z1967,Z1967⟩,⟨(R u49 Z2930 49),Z7692,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4636,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1280,(R Z5725 u106 106),Z1280,Z1280⟩,⟨Z2248,(R (R Z7145 u40 40) u104 104),Z2248,Z2248⟩,⟨(R (R u126 Z3224 126) u128 128),Z7842,(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4911 u14 14) u76 76) u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1527,Z6729,Z1527,Z1527⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z7275 u40 40) u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3531⟩,⟨⟨(R Z562 u76 76),(R (R Z5097 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1848,Z6874,Z1848,Z1848⟩,⟨(R u113 Z2733 113),Z7625,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2022,Z6997,Z2022,Z2022⟩,⟨(R Z2988 u62 62),Z7735,(R Z2988 u62 62),(R Z2988 u62 62)⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4740 u76 76),Z139,Z139⟩,⟨Z1308,Z5758,Z1308,Z1308⟩,⟨Z2274,Z7169,Z2274,Z2274⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4973 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z7341 u28 28) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613⟩,⟨⟨(R u15 Z727 15),(R (R Z5116 u14 14) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1894,Z6901,Z1894,Z1894⟩,⟨Z2806,(R (R Z7650 u28 28) u92 92),Z2806,Z2806⟩,Z3832⟩,⟨⟨(R Z1074 u86 86),Z5460,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),(R (R Z7021 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),Z7758,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4158 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4360,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R Z5568 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2153,Z7047,Z2153,Z2153⟩,⟨Z3111,(R (R Z7798 u40 40) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z213 1),Z4813,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,(R Z5819 u106 106),Z1381,Z1381⟩,⟨Z2338,Z7226,Z2338,Z2338⟩,Z3375⟩,⟨⟨(R u65 Z440 65),(R Z5019 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1789,Z6834,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z7443,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3663⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1933,Z6936,Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7677 u28 28) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4556,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5702,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2235,(R (R Z7114 u28 28) u92 92),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4887 u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1490,Z5860,Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R (R Z7250 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3465⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5047 u76 76),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1821,Z6858,Z1821,Z1821⟩,⟨(R u84 Z2691 84),(R (R Z7567 u28 28) u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3721⟩,⟨⟨Z935,(R (R Z5160 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1971 u104 104),(R (R Z6979 u28 28) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4664 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1286,(R Z5733 u106 106),Z1286,Z1286⟩,⟨Z2252,(R (R Z7154 u40 40) u104 104),Z2252,Z2252⟩,⟨(R (R u126 Z3229 126) u128 128),Z7848,(R (R u126 Z3229 126) u128 128),(R (R u126 Z3229 126) u128 128)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4915 u14 14) u76 76) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z6741 u40 40) u104 104),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2524 49),Z7279,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3539⟩,⟨⟨(R Z588 u28 28),(R (R Z5102 u14 14) u78 78),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1859,Z6880,Z1859,Z1859⟩,⟨(R u113 Z2744 113),(R (R Z7637 u28 28) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3767⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z5183 u14 14) u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7002 u40 40) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u126 Z2992 126),Z7744,(R u126 Z2992 126),(R u126 Z2992 126)⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4749 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1322,(R Z5768 u106 106),Z1322,Z1322⟩,⟨(R (R Z2290 u76 76) u106 106),Z7179,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3317⟩,⟨⟨(R u88 Z385 88),(R Z4991 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6788,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z7380 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3617⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5123 u14 14) u78 78),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1901,Z6907,Z1901,Z1901⟩,⟨(R u63 Z2815 63),(R (R Z7655 u28 28) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨(R u22 Z1083 22),Z5470,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2137,Z7027,Z2137,Z2137⟩,⟨(R u127 Z3061 127),Z7762,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4170 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33085 ok33085)
