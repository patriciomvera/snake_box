import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 11611218053) (lf 783712101364776988) (lf 11611218053) (lf 11611218053)) (node (lf 5033730061) (lf 100063074910262) (lf 5033730061) (lf 5033730061)) (node (lf 7449960527) (lf 127555697705016) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885804043) (lf 8322089027) (lf 2885804043) (lf 2885804043)) (node (lf 12684992653) (lf 981877083783725096) (lf 12684992653) (lf 12684992653)) (node (lf 133605361361107) (lf 117656066375752) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150697582724241866934) (lf 8707746009480191049784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936836693155233928) (lf 954842291477479440) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558569) (lf 7822239236948668891180) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321755) (lf 8707773004689676255240) (lf 6510321755) (lf 6510321755)) (node (lf 8658034801) (lf 120959567364166) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 954863182198259736) (lf 14698111123) (lf 14698111123)) (node (lf 12685099164) (lf 981880383795314734) (lf 12685099164) (lf 12685099164)) (node (lf 1941733) (lf 97866467393556) (lf 1941733) (lf 1941733)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531660455) (lf 837755296893321244) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12249124504285802430476) (lf 1008908577555415098) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13577380161132188991568) (lf 1605700) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1946296333) (lf 1116971880478343184) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 92366493450280) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 1008919573745631310) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302812360888) (lf 7453367414664683094076) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 819740897712504856) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 8265096202707324796972) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369885) (lf 103363488743436) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 120960372670546) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 123151745351704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 102259413696564) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 115458653700116) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 4764803079) (lf 94561490010147) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 1116978477548503068) (lf 12416524425) (lf 12416524425)) (node (lf 6510223439) (lf 8322089024) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 1704016) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 9150341744470226436112) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 8265096200508301541416) (lf 33538661834773) (lf 33538661834773)) (node (lf 990909030104334484) (lf 136347764326512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1130536563082215610) (lf 120958896275516) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 116558702747780) (lf 1116985074618007576) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393259) (lf 95665028235310) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890896033) (lf 8707709956493916209164) (lf 123709890896033) (lf 123709890896033)) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 1117015860944044056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 116553870278708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080077480) (lf 134151559610406) (lf 136355080077480) (lf 136355080077480)) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 116561319460928) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053937981860438154) (lf 7822194198753371848744) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53331750363153) (lf 1117015860944044096) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 8117414167024857743410) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 79172353818640) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 1116985074887098408) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 6936804508817045258248) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 9002947964452679057476) (lf 1007735) (lf 1007735))) (node (node (lf 10330320810210796666888) (lf 954858784151683096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860077) (lf 1008901980485582894) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 134149814779916) (lf 1925315) (lf 1925315)) (lf 3244331)) (node (node (lf 2214830105) (lf 756690507627036700) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 1117012562409111604) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 107764085456946) (lf 7584194661) (lf 7584194661)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869667460) (lf 783712105391308828) (lf 125355869667460) (lf 125355869667460)) (node (lf 6241787973) (lf 927841586313281590) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 108864268189756) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 783705503086870544) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877763674252) (lf 92367298658344) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953375891) (lf 119855089664072) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 8117477220718175928376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 7822347307946563190800) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 837764097012875308) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 120955406614536) (lf 8389369947) (lf 8389369947)) (node (lf 8657969217) (lf 114362765934666) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 100063880069144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187618913452064) (lf 1008901982364893230) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7449944167) (lf 101165002326036) (lf 7449944167) (lf 7449944167)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 837755300114546716) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758518798) (lf 954865383100809274) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8255332403) (lf 134153572876356) (lf 8255332403) (lf 8255332403))) (node (node (lf 95117487743115) (lf 6420169578360718196752) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 954855485617012776) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200348022960848916) (lf 8265123246295321624660) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410180968632) (lf 8560172059089269456956) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 29139004497941) (lf 1008892084880637976) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513960) (lf 963864885774172204) (lf 16644513960) (lf 16644513960)) (node (lf 123709890928797) (lf 129751768203276) (lf 123709890928797) (lf 123709890928797)) (node (lf 3440913) (lf 129757136912476) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230797) (lf 954876376337989656) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259650) (lf 1116994970222805044) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642341) (lf 134150351650836) (lf 66528037642341) (lf 66528037642341)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 107214061174830) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 113258019799104) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528305913909) (lf 1720402) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 783705504295010320) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 8265105207707556298792) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653250196) (lf 93467615510536) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329366077) (lf 8707854098070271393852) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 94562295316504) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 819750797209681966) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1153045214430625952) (lf 8117450174931155845132) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522845)) (node (node (lf 270351) (lf 136347764326424) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 8322089012) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 107763548586026) (lf 7181262891) (lf 7181262891)) (lf 3473751))) (node (node (node (lf 79791760605869319544422404) (lf 13087146048) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898317) (lf 783718698434543656) (lf 33538124898317) (lf 33538124898317)) (node (lf 15034097870) (lf 136347764326464) (lf 15034097870) (lf 15034097870)) (node (lf 7986896951) (lf 103366441533496) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512712200) (lf 8264961079325340647440) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418983) (lf 837764092583641132) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 103363220307976) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 120959433146436) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345582600) (lf 95665833492504) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 954858784151896110) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 101165002326036) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 2214797329) (lf 774704902110019612) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 136347495825460) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389500973) (lf 1458226) (lf 8389500973) (lf 8389500973)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 954848888547082268) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315529741) (lf 1008906379606097974) (lf 7315529741) (lf 7315529741)) (node (lf 1076488969238724782) (lf 1540156) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476885643) (lf 79169132363792) (lf 11476885643) (lf 11476885643)) (node (lf 1360147563759845390) (lf 9150404808059149271080) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8929206034056095482002) (lf 136347495825480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 8707800052675719594040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 954842294161932304) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 94565516705836) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057749) (lf 8707854069482969071624) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 8707854105766852788298) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 4832362520) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253865271328) (lf 100059853537332) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16040927463) (lf 103364025614356) (lf 16040927463) (lf 16040927463)) (lf 3408193))) (node (node (node (lf 1155205) (lf 3506559) (lf 1155205) (lf 1155205)) (node (lf 57728185999369) (lf 1008892084880932892) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 1116994970223247418) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 127556637229126) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293082253) (lf 756683905725431824) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266796662930) (lf 92366493515816) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470319301) (lf 1117009263874408532) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615707) (lf 8560181066288524214332) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840614172431630340) (lf 819747494782369816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439015923739) (lf 1116987273641852972) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510666338460) (lf 7231952416195958210572) (lf 121510666338460) (lf 121510666338460)) (node (lf 3391763) (lf 9003074078436385194076) (lf 3391763) (lf 3391763))) (node (node (lf 103914386137229) (lf 981901273039798296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 116553870213172) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 97867675353126) (lf 66527500509225) (lf 66527500509225)) (lf 3408201))) (node (node (node (lf 11208417415) (lf 13086818356) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 8265123215508996046876) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 116555749425216) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320661) (lf 1933420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892722831) (lf 783705507516235792) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 981877085260431400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540295949585793046) (lf 107761266884616) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 114852675792889672658419772) (lf 8560181070686570725444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 981879282806915096) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8264979110216524578862) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 111060070252556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 1288047087359016974) (lf 756690504137375772) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 57729796874309) (lf 1117005965339246644) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1392682) (lf 15906726059) (lf 15906726059)) (lf 3473755))) (node (node (node (lf 92918464454789) (lf 116561319460936) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351112876580225036) (lf 9150368779262130241576) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 15034097808) (lf 113257214492744) (lf 15034097808) (lf 15034097808)) (node (lf 16712130791) (lf 9002857885863061717048) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520417976457) (lf 837748703044780048) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986675685277846) (lf 954857684640104492) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 107761266884616) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 8707854102468317904964) (lf 2056431) (lf 2056431))) (node (node (lf 6107127827) (lf 4832264216) (lf 6107127827) (lf 6107127827)) (node (lf 33538661785629) (lf 7822347324439237607470) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693637) (lf 111060607123476) (lf 7315693637) (lf 7315693637)) (lf 3195187)) (node (node (lf 6509830161) (lf 7895981168451274506268) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 954863182198341686) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906717868) (lf 103366441533496) (lf 15906717868) (lf 15906717868)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 1116978477548339228) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315628045) (lf 1008908577555349562) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242088) (lf 134153036005436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 963849490866044944) (lf 1155085) (lf 1155085)) (node (lf 130853629149350) (lf 954855485616947240) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995624981) (lf 954876378217087054) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 9003002001051137835064) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 1116971880747565072) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 1008900880974020652) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 8707529812508821061644) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 127557308317776) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 136347495432216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 100063074762804) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 107762072190996) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 1613957) (lf 13086752792) (lf 1613957) (lf 1613957)) (node (lf 11342766217) (lf 954848888547246108) (lf 11342766217) (lf 11342766217)) (node (lf 1071971074416623758) (lf 119852807815232) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846315731) (lf 1654858) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907479523466) (lf 7895963147455695224848) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1089973376620322962) (lf 8265069178910537269288) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510330671253) (lf 1008926171620704346) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 114361826410556) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 954855485616750616) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446281242) (lf 95661807009838) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1585337444088905760) (lf 8117396131735627300876) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3408153)) (node (node (lf 6936696433977169445004) (lf 116556554731544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821732469624815622) (lf 7516717108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 114360350015526) (lf 136904835899561) (lf 136904835899561)) (lf 3359055))) (node (node (node (lf 1122313) (lf 107214866481210) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 774711498374479912) (lf 129205167038635) (lf 129205167038635)) (node (lf 7584096337) (lf 1008926169741606976) (lf 7584096337) (lf 7584096337)) (node (lf 136355885498580) (lf 129757942218856) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892706439) (lf 837748699420852240) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 9150593959243499175976) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211594469526) (lf 120955406614536) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852675792886373586534460) (lf 8707773037675025088580) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 94566321848344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 95662343979054) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 8707800028486463782924) (lf 1876163) (lf 1876163)) (lf 3309863)) (node (node (lf 1269911) (lf 8043537106642709839900) (lf 1269911) (lf 1269911)) (node (lf 12101424440460528091144) (lf 116556554731572) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15772246187) (lf 7674647268860702900266) (lf 15772246187) (lf 15772246187)) (lf 3408225))) (node (node (node (lf 92368641532038) (lf 7516782659) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906218155) (lf 92363808997416) (lf 15906218155) (lf 15906218155)) (node (lf 63228026183699) (lf 116555749425224) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 7748515317645549535288) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 1008885487811166224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558581) (lf 94565516607532) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 7674737322161552801800) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067577) (lf 9003074065242245660740) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 136347495333912) (lf 10537361547) (lf 10537361547)) (node (lf 95509714816837451367415836) (lf 9150539919346505515054) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638241477) (lf 127553281785876) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 15100813457) (lf 9150359765465805717532) (lf 15100813457) (lf 15100813457)) (node (lf 7315529803) (lf 100063880151094) (lf 7315529803) (lf 7315529803)) (node (lf 7584211051) (lf 114361557975096) (lf 7584211051) (lf 7584211051)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 15369347241) (lf 783712101901647900) (lf 15369347241) (lf 15369347241)) (node (lf 7315628107) (lf 100063880216630) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 129754720993336) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 702640708586242064) (lf 2885902347) (lf 2885902347)) (node (lf 15906349229) (lf 1008898681950601256) (lf 15906349229) (lf 15906349229)) (node (lf 120410819158163) (lf 1008926169741606984) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 9002893914660080746552) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155217544) (lf 1008885487811231760) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558553) (lf 819749697698054188) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 114358336749576) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 127556637229126) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 1008906378532012056) (lf 12550627467) (lf 12550627467)) (node (lf 103916332482716) (lf 9150566940944269787182) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443547845) (lf 6936804515414115024916) (lf 16443547845) (lf 16443547845)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583082487942) (lf 837755297430192156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 102262098165818) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 120959433146436) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 79173158895632) (lf 3020038157) (lf 3020038157)) (node (lf 32439284441139) (lf 1116985074618204200) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 113258020077646) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284664) (lf 7674728343549600366652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 85766202163224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630952) (lf 954857686519414828) (lf 12416630952) (lf 12416630952)) (node (lf 123709890978005) (lf 107761535320076) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293449) (lf 129756465823826) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 7516782616) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 954865381221548084) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 8117513229723985657876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 94562496708652) (lf 4765048839) (lf 4765048839)) (node (lf 15637881001) (lf 85770229055516) (lf 15637881001) (lf 15637881001)) (node (lf 7583965263) (lf 954876376337989696) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867123) (lf 127557308317776) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 756683910557270032) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 954855487496159272) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 7231754255613330292744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732084845) (lf 127555966140476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 92367298560024) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1116988373152989230) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589652176) (lf 7453367388276404027404) (lf 140752589652176) (lf 140752589652176)) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 123153624596504) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 123151745351732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 101166210285606) (lf 1925227) (lf 1925227)) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 117660831105088) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944578930204810) (lf 8264916056523206393896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 62127843385361) (lf 123153624596544) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147507) (lf 9002857882564526833714) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035389073414974177288) (lf 1116971880478572560) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 783720896652492844) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694811) (lf 7231952413996934955016) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007727) (lf 115461874925636) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 1008901980485435416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 95665028333614) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 8707854071681992327180) (lf 1990851) (lf 1990851)) (lf 3260715)) (node (node (lf 2214830097) (lf 6420241642551826022428) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 123152819290164) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 108863597101106) (lf 8389533805) (lf 8389533805)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 15302197380) (lf 837755296490618908) (lf 15302197380) (lf 15302197380)) (node (lf 7315529797) (lf 8265096208204882935862) (lf 7315529797) (lf 7315529797)) (node (lf 16040911055) (lf 111063291478076) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 79168327057424) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 819747495453573160) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 123152819290184) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872496543863466164280) (lf 8707773031077955321912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570256915) (lf 8265069165716397735952) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 94562832351276) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 127552476479496) (lf 6241869853) (lf 6241869853)) (node (lf 8657838145) (lf 8117504252211544850506) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 102258876825624) (lf 1286173) (lf 1286173)) (node (lf 1441222253865304120) (lf 1116988373153480750) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7047274567) (lf 8117396136133673811988) (lf 7047274567) (lf 7047274567)) (lf 3277117))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 31338833174537) (lf 837755300919853084) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 954865383906115642) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 114362497499206) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293049483) (lf 702640710196887568) (lf 95118293049483) (lf 95118293049483)) (node (lf 133603213631667) (lf 963862685005971496) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509764628) (lf 981901274516242516) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056315) (lf 8707746011679214305340) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 85769423388696) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 981879284283686956) (lf 1531963) (lf 1531963)) (node (lf 123160135155924) (lf 134149814779916) (lf 123160135155924) (lf 123160135155924)) (node (lf 3457297) (lf 134155183489116) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 1008919572671741976) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 102262903357492) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642313) (lf 8707854076080038838292) (lf 66528037642313) (lf 66528037642313)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 13086752820) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 8265096193911231774748) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523123217) (lf 963886874261880896) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329169461) (lf 134154512400466) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 783705504831881232) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 963862686750916648) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 97865662087176) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 9003074060844199149628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 94562832187416) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 837765192497971246) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589553824) (lf 8707745985290935238668) (lf 140752589553824) (lf 140752589553824)) (lf 3359007)) (node (node (lf 221207) (lf 6346436651858344083484) (lf 221207) (lf 221207)) (node (lf 57729796874311) (lf 954876376337989684) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 108863060230186) (lf 16040960235) (lf 16040960235)) (lf 3490135))) (node (node (node (lf 79791760605869320014209030) (lf 136352529055808) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59927477723179) (lf 783718698971414568) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027440272) (lf 954876376337989704) (lf 14027440272) (lf 14027440272)) (node (lf 7986798679) (lf 8117414170323392626744) (lf 7986798679) (lf 7986798679))) (node (node (lf 79724190736521) (lf 819734304535265296) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418967) (lf 94562295382060) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 7305793433487435923464) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 127556503011396) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 100059182432280) (lf 1946378251) (lf 1946378251)) (node (lf 35738221912093) (lf 1008901980485648430) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 103364025614356) (lf 7852597349) (lf 7852597349)) (lf 3408175)) (node (node (lf 4362346521) (lf 774704902646890524) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 8322416692) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906717924) (lf 120958225186866) (lf 15906717924) (lf 15906717924)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 981870486713958428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628101) (lf 1116992771468492854) (lf 7315628101) (lf 7315628101)) (node (lf 62129856946281) (lf 120958896275516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 79169669234704) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 837761893963087912) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 8322416712) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 9002956965054864048184) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 1008885488885170192) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 1116987273641459756) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555767837) (lf 81373255860236) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 9003074068540780544074) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569877) (lf 116553870213144) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 100060390408244) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 8707709960891962720276) (lf 16577798375) (lf 16577798375)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 85769423683612) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071971074416656582) (lf 102262903799866) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443662515) (lf 129755660517446) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 756683906530738192) (lf 95118293049477) (lf 95118293049477)) (node (lf 133053390700723) (lf 1116985074618269736) (lf 133053390700723) (lf 133053390700723)) (node (lf 117112149942421) (lf 116556554960980) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 111063291478076) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371454885892) (lf 92363272028184) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924949035) (lf 94566322405420) (lf 67623924949035) (lf 67623924949035)) (node (lf 123160135106716) (lf 7453313345080875483148) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178773) (lf 9003074085033454960744) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 1008922871206674456) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 117653516058676) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 101166210285606) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457353))) (node (node (node (lf 13355901063) (lf 136352529055796) (lf 13355901063) (lf 13355901063)) (node (lf 96218878664843) (lf 981870488995971100) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510223433) (lf 1117009263874179136) (lf 6510223433) (lf 6510223433)) (node (lf 136905641205973) (lf 1998964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222795) (lf 9150368766067990708240) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530132) (lf 9150566937645734903848) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 7674755369545411149892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 1008900880973791256) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 837765195719196718) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 8117477196528920117260) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 1319067) (lf 7600815248872875294748) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 1008922871206674484) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 120957688315946) (lf 16040943819) (lf 16040943819)) (lf 3490139))) (node (node (node (lf 756683911430455428) (lf 117660831105096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351139265865949196) (lf 783718702461075496) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1728595) (lf 1117005965339246664) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7305793459875714990136) (lf 16712130775) (lf 16712130775))) (node (node (lf 114908697043081) (lf 837748703850086416) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685179542) (lf 963864884029063212) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 8117450172732132589576) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 9003002007648207601732) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 116553870114840) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 8043735274921919152174) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 114359142055956) (lf 7852564549) (lf 7852564549)) (lf 3227955)) (node (node (lf 6510092321) (lf 8043555121041219354652) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1008906378532094006) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307833233580) (lf 107764488110136) (lf 130307833233580) (lf 130307833233580)) (lf 3211631)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 85770228891676) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249052440094292082700) (lf 102262098100282) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13577312605488510992464) (lf 108864805060676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559947) (lf 981863889643962384) (lf 15944059559947) (lf 15944059559947)) (node (lf 130853629149326) (lf 963862685005905960) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327135158341) (lf 954876379022393422) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 9003056044246666379320) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 756690501989793816) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 94565516771372) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 93467883945996) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 129756331606096) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 8322023448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 1116992771199516724) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 8117450179329202356244) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 1105927) (lf 13086818328) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 981870486714122268) (lf 15637749927) (lf 15637749927)) (node (lf 1071970524325265550) (lf 123151745351744) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315699) (lf 120959835799626) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907278172292) (lf 8043537100045640073232) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286643) (lf 927833889731887144) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 1117012562409291866) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 8117504244514963456060) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747794) (lf 981877083783626776) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104750433446215706) (lf 95662343880750) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976316379168) (lf 8707691942095406694412) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 1008926169741606936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 136347495432244) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093924) (lf 1359910) (lf 136355080093924) (lf 136355080093924)) (lf 3457359))) (node (node (node (lf 13745036271623) (lf 107214866546746) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816082649227) (lf 6862963506918730334248) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223377) (lf 119854284357696) (lf 6510223377) (lf 6510223377)) (node (lf 1117027414004498644) (lf 134155988795496) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892968591) (lf 79169132593168) (lf 13892968591) (lf 13892968591)) (node (lf 11437512781245968695318) (lf 1008898683830009896) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135254360342678) (lf 127552476479496) (lf 135254360342678) (lf 135254360342678)) (node (lf 1056891) (lf 114362363281476) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 95661001654296) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504365) (lf 954858784151830574) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 120955675049996) (lf 1925351) (lf 1925351)) (lf 3424553)) (node (node (lf 1269903) (lf 8264898035527627112476) (lf 1269903) (lf 1269903)) (node (lf 12101532530700077023240) (lf 117655261069364) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9224444023324234301610) (lf 8117504234619358806058) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993))) (node (node (node (lf 92368641532036) (lf 13087146056) (lf 92368641532036) (lf 92368641532036)) (node (lf 103915460059277) (lf 927833887449972776) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020455122562727954) (lf 1117009263874179144) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 107764488110136) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674566190327676371080) (lf 79172353916944) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772813353) (lf 1116987273641361452) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820175514) (lf 108860778528776) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067569) (lf 8707773038774536716358) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 8321925144) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 954858786836348974) (lf 103916399599773) (lf 103916399599773)) (node (lf 1908965) (lf 129752305074196) (lf 1908965) (lf 1908965)) (lf 3359031)) (node (node (lf 319523) (lf 774704906136551452) (lf 319523) (lf 319523)) (node (lf 5436432397) (lf 927841584031531062) (lf 5436432397) (lf 5436432397)) (node (lf 7584211047) (lf 115461069619256) (lf 7584211047) (lf 7584211047)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 286725) (lf 286725)) (node (lf 11544100996) (lf 7822203199355556839452) (lf 11544100996) (lf 11544100996)) (node (lf 6241738765) (lf 7822347328837284118582) (lf 6241738765) (lf 6241738765)) (node (lf 110620845065368920025317422) (lf 134152767569976) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5033517067) (lf 756683904919994384) (lf 5033517067) (lf 5033517067)) (node (lf 15906218125) (lf 92366493351976) (lf 15906218125) (lf 15906218125)) (node (lf 133604958691475) (lf 119854284357704) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528306077753) (lf 8560181064089500958776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 79172353982480) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 837764092986343468) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869909) (lf 8560226073697495678984) (lf 6241869909) (lf 6241869909)) (node (lf 8658034753) (lf 129755660517446) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 100063074762776) (lf 14698111115) (lf 14698111115)) (node (lf 12684984476) (lf 1008901981559586862) (lf 12684984476) (lf 12684984476)) (node (lf 2007269) (lf 7231952420594004721684) (lf 2007269) (lf 2007269)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981128999046) (lf 7822257242551085383708) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535523139655) (lf 1116994970222919738) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 127556503011396) (lf 7852679251) (lf 7852679251))) (node (node (lf 3020136461) (lf 6198808649475800924176) (lf 3020136461) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 92367298756648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 1117005965608026190) (lf 64327672045589) (lf 64327672045589)) (node (lf 1121531563521933496) (lf 107764756545596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220629) (lf 85766739034136) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 9150539918246993887276) (lf 16644513974) (lf 16644513974)) (node (lf 123709890977949) (lf 1146892) (lf 123709890977949) (lf 123709890977949)) (node (lf 3375377) (lf 134154512400466) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 136347495497752) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704851525) (lf 1008908577555300404) (lf 5704851525) (lf 5704851525)) (node (lf 1908841) (lf 9002956945263654748180) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 107213926957100) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 7822347314543632957468) (lf 15637749897) (lf 15637749897)) (node (lf 5436465169) (lf 1008919572671742016) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 129756331606096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723147) (lf 774698308261478416) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 9150539916047970631720) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 8117197971152999383048) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926889558125) (lf 129754989428796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910035) (lf 94561490010136) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109979) (lf 95665833541678) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709823778976) (lf 7674728317161321299980) (lf 123709823778976) (lf 123709823778976)) (lf 3391773)) (node (node (lf 270363) (lf 136347495825432) (lf 270363) (lf 270363)) (node (lf 44535120453701) (lf 7516782644) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 101166478721066) (lf 7449976939) (lf 7449976939)) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 119859854393408) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422538) (lf 774711502401011752) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62128917192721) (lf 136347495825472) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 8117504239017405317170) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728588) (lf 79173159125008) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 7822203208151649861676) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 7305739390291907379208) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 974959) (lf 8117513256112264724548) (lf 974959) (lf 974959))) (node (node (lf 10330428896601853558792) (lf 95665028186136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977645) (lf 1116988373153087534) (lf 35738221977645) (lf 35738221977645)) (node (lf 1089999768121016514) (lf 93468420816916) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391789)) (node (node (lf 4362346525) (lf 774704901304713244) (lf 4362346525) (lf 4362346525)) (node (lf 58829979607051) (lf 1117015860944044084) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930605) (lf 114361155321906) (lf 68727060930605) (lf 68727060930605)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 15302230148) (lf 85766202359836) (lf 15302230148) (lf 15302230148)) (node (lf 5436383245) (lf 954863184077553718) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 114361826410556) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 819734300642705424) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 819747495990444072) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 1117015860944044104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259417144) (lf 114361557975096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 8265096187314162008080) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 954857684640202796) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 129751499767816) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018081) (lf 8707800062571324244042) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537051025429) (lf 102259413696536) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664571351072) (lf 95665834033198) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 85766739329052) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 1008908578629353530) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 115462009143366) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 702640711002193936) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 981877083783888936) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785989) (lf 1008922872280514644) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615731) (lf 7674737350748855124028) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801155093) (lf 774711497837576216) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 1008900882047959084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197329564) (lf 6936777489418304241676) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490065) (lf 129757942218856) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638221) (lf 113257214492696) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357547602052) (lf 4832362548) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642281) (lf 9003001981259928535060) (lf 66528037642281) (lf 66528037642281)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 4832264227) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 954848890426392604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 981901273039798336) (lf 62128917192783) (lf 62128917192783)) (node (lf 112434528969722038816768052) (lf 1802332) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 7822203192758487072784) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 963862687556223016) (lf 64325524299797) (lf 64325524299797)) (node (lf 1540278906820018198) (lf 101164197019656) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 68726792364093) (lf 7674737355146901635140) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 927836086473162776) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486385306) (lf 837765193034842158) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 827427) (lf 108861046964236) (lf 827427) (lf 827427)) (lf 3473695)) (node (node (lf 221199) (lf 756690502795198492) (lf 221199) (lf 221199)) (node (lf 44535120453641) (lf 1008919572671742004) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 114360618450986) (lf 16846266603) (lf 16846266603)) (lf 3359067))) (node (node (node (lf 79791760605869320014209028) (lf 13087244352) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964941) (lf 7822203205952626606120) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159329751184) (lf 981897974504865864) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986667575) (lf 8560136028093227171896) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059469) (lf 9150404794865009737744) (lf 114908697059469) (lf 114908697059469)) (node (lf 828762948696850582) (lf 94562832252972) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 7453367386077380771848) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 129755526299716) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 102258474123288) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 1116988373153153070) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 107762072190996) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 6509830169) (lf 7600833263271384809500) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 136347764326452) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130307833233580) (lf 127555295051826) (lf 130307833233580) (lf 130307833233580)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1008892084880834588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 102259413745722) (lf 6241689613) (lf 6241689613)) (node (lf 62129722695761) (lf 127555966140476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 927820693310210064) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 837761897989619752) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 136347764326472) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 129754720993336) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 1008885489690476560) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 94566322012204) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389402717) (lf 6789068428839538032652) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 8117513262709334491216) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 123151745286168) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 954863182198259764) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 9002857866071852417044) (lf 15638257863) (lf 15638257863)) (lf 3473729))) (node (node (node (lf 1220741) (lf 13086818339) (lf 1220741) (lf 1220741)) (node (lf 1333122668064743432) (lf 85770228989980) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 936862535504150670) (lf 113254932742208) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880275) (lf 134153707094086) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 756683907067609104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053122240658) (lf 92367298822184) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470319253) (lf 1117010363386036310) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 8117477222917199183932) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 92363808899096) (lf 117108525670547) (lf 117108525670547)) (node (lf 67623924883483) (lf 1116987273910353964) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843297) (lf 7674674273965792755724) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 121508719730837) (lf 116555749425176) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687948871) (lf 119852807749684) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 103365233573926) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 107214598045750) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 1008892086760243228) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965257) (lf 116556554731584) (lf 7583965257) (lf 7583965257)) (node (lf 1117027414004498644) (lf 129757136912476) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706443) (lf 783705508321542160) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 981877086065737768) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 114358336749576) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 111063828348996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 94565516541976) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 9150422825756193669166) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 8707773006888699510796) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 1319063) (lf 7822176177757792567324) (lf 1319063) (lf 1319063)) (node (lf 57729259970569) (lf 116555749425204) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 127554758180906) (lf 16846250187) (lf 16846250187)) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 119859854393416) (lf 79174032212100) (lf 79174032212100)) (node (lf 12684992683) (lf 819747494782468136) (lf 12684992683) (lf 12684992683)) (node (lf 50033618231379) (lf 113258019799112) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 7453367412465659838520) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817677) (lf 79169669562384) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107986125593821334) (lf 981879282806980652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020867820241098) (lf 8560172030501967134728) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140754267586798) (lf 8707908145663846449220) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 85232590957988797898440714) (lf 123151745187864) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 8265096203806836424750) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906709733) (lf 1212436) (lf 15906709733) (lf 15906709733)) (lf 3309875)) (node (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 5436432453) (lf 100063074844726) (lf 5436432453) (lf 5436432453)) (node (lf 15906668716) (lf 108863999754296) (lf 15906668716) (lf 15906668716)) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 819740898383806492) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124504285802479628) (lf 102262903406650) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577380161132323242064) (lf 111063828348996) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140957189) (lf 1008885487810838544) (lf 1140957189) (lf 1140957189)) (node (lf 130853629116558) (lf 981877083783823400) (lf 130853629116558) (lf 130853629116558)) (node (lf 46734814781461) (lf 963883578277150798) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 9003074058645175894072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 774704900767711256) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 94566322077740) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 97865930522636) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 134154378182736) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 113254932742168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 100063880069172) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 9002893894868871446548) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 1006706695) (lf 107212853215260) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 1008892084880998428) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 7516782656) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 127556905664586) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907479523460) (lf 8264898028930557345808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339638579221) (lf 9150512894450206359592) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1117015860944175200) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 8560226102284798001212) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 1008898681950502936) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 954858784151732270) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088807456) (lf 7231970430594467725324) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3473689)) (node (node (lf 8117414157133615939732) (lf 119855089664024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 8322023476) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108541542568) (lf 120957419880486) (lf 128108541542568) (lf 128108541542568)) (lf 3490127))) (node (node (node (lf 13745036271621) (lf 13086818368) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 774711499179786280) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 119855089664064) (lf 7583965201) (lf 7583965201)) (node (lf 134706416615636) (lf 134156257230956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1187857) (lf 79169669464080) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968597014) (lf 1116985074618597416) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135254360244374) (lf 129751499767816) (lf 135254360244374) (lf 135254360244374)) (node (lf 1056887) (lf 8560226106682844512324) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 837765192095219736) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 963865983540789294) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 1237135) (lf 756690506821730332) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1008926169741606964) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 101167015591986) (lf 1941613) (lf 1941613)) (lf 3473761))) (node (node (node (lf 2885787659) (lf 136352529055816) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884139) (lf 954855485616848936) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410953392339) (lf 116556554731592) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 8117450199120411656248) (lf 16577781943) (lf 16577781943))) (node (node (lf 936828446616682632) (lf 1116971880478670864) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 94566321913900) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020317460381850) (lf 8560181037701221892104) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067553) (lf 114362497499206) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 100059853537304) (lf 14698127515) (lf 14698127515)) (node (lf 103916332482716) (lf 963865985285799982) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 352291) (lf 783712100559470620) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 954863182198407222) (lf 6241738821) (lf 6241738821)) (node (lf 7584211023) (lf 1507384) (lf 7584211023) (lf 7584211023)) (lf 3482023))))) (node (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 15302230184) (lf 783712104586002460) (lf 15302230184) (lf 15302230184)) (node (lf 7315480589) (lf 8265069186607118663734) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 107764756545596) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 774698303697911824) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 1116985074618105896) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605361377491) (lf 1117012562409111624) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 7674755362948341383224) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 79173159288848) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 7822257251347178405932) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605909) (lf 115457848393736) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969249) (lf 8707854103567829532742) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 1116992771199516696) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010401) (lf 9150593962542034059310) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876165) (lf 7748461254658811691028) (lf 1876165) (lf 1876165)) (lf 3440955))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 8264979100320919928860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920481182758551566) (lf 102262903472186) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852679219) (lf 129755526299716) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 6346382602065745772560) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 927833887450136616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 963886876006727764) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315186360) (lf 8117450201319434911804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29138736029715) (lf 954848888546885656) (lf 29138736029715) (lf 29138736029715)) (node (lf 136351858475176) (lf 954857687324721196) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 120955675049996) (lf 121510733455517) (lf 121510733455517)) (node (lf 3408145) (lf 9003002015344788996178) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186381) (lf 8322088984) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 102262098051124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 129752305074196) (lf 66528037642343) (lf 66528037642343)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 107213927022636) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 927827292662120476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412361) (lf 113257214492736) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 134154378182736) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301723143) (lf 6862972500923845558288) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286613) (lf 954855488301465640) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 8707493781512778776584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366109) (lf 134153036005436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910023) (lf 819749693805658136) (lf 1677910023) (lf 1677910023)) (node (lf 846779546229620890) (lf 819750793988456494) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589652128) (lf 107761535320076) (lf 140752589652128) (lf 140752589652128)) (lf 3490077)) (node (node (lf 270359) (lf 8322416664) (lf 270359) (lf 270359)) (node (lf 57729259987013) (lf 136347495497780) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 103365502009386) (lf 7315742763) (lf 7315742763)) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 123158389325888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 774711503206318120) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 8322416704) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147447) (lf 134152364916786) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512728584) (lf 819734301314039824) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 819749693805723692) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388745191309338) (lf 8560117987306438590472) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1720445434587955310) (lf 9002956971651933814852) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 10330428900450345598984) (lf 1116988373152940056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977629) (lf 95665833639982) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 97866467393556) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 6509830173) (lf 6715389547731715719196) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 123153624596532) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 115460666966066) (lf 7584194605) (lf 7584194605)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 85766739230748) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 9150539923744552026166) (lf 7315628113) (lf 7315628113)) (node (lf 16040714415) (lf 115461338054716) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 837748699420622864) (lf 13624270987) (lf 13624270987)) (node (lf 1360147563759878158) (lf 819747498674798632) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8929206032956583854226) (lf 123153624596552) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710125199416) (lf 8117504242315940200504) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 82814444134824463330082835) (lf 954842293356625936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 1008900880973955116) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 129755928952906) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 102262903357464) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441222253865304096) (lf 1116988373421981742) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 6912794663) (lf 7674692292762348781588) (lf 6912794663) (lf 6912794663)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 954848888547180572) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 1008908579434659898) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 1622086) (lf 16846332147) (lf 16846332147))) (node (node (lf 95117487743109) (lf 702640715028725776) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213598867) (lf 1008898681950765096) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 1008922873085821012) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 108864268189756) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801187861) (lf 92362466721816) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064422427) (lf 1008900882853265452) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160135155868) (lf 6936804511016068513804) (lf 123160135155868) (lf 123160135155868)) (node (lf 3522833) (lf 134156257230956) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682637) (lf 113258019799064) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 113254932676660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 93469628776486) (lf 62129453998121) (lf 62129453998121)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 4832387124) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 954848891231698972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 1008922871206674496) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676543674628493180980) (lf 1900648) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745239183) (lf 8264925050528321617936) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 8265123222106065813544) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1540295949585891350) (lf 103363220307976) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 114852675792889672658419804) (lf 108864805060676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 954857684640038936) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 8043618181331607306286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876611) (lf 7674755338759085572108) (lf 876611) (lf 876611)) (lf 3490079)) (node (node (lf 188431) (lf 756690503600504860) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 113257214492724) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 115460130095146) (lf 15906726091) (lf 15906726091)) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 113262784528456) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 8264925063722461151272) (lf 59927477723149) (lf 59927477723149)) (node (lf 123159329751184) (lf 1008919572671742024) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130803) (lf 8707709980683172020280) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697059465) (lf 819734305340571664) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675685277862) (lf 927836086473228332) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139083) (lf 7674728314962298044424) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 134153572876356) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 4295393304) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 95665833705518) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 108861583835156) (lf 7852630117) (lf 7852630117)) (lf 3162419)) (node (node (lf 4362346513) (lf 7822194192156302082076) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 100060390490166) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307833233580) (lf 129754318340146) (lf 130307833233580) (lf 130307833233580)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 85769423585308) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315431437) (lf 954865381221597242) (lf 7315431437) (lf 7315431437)) (node (lf 111225898279995991999184976) (lf 129754989428796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7453250302387237781643) (lf 954842291477086224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218677297294) (lf 92363809095720) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327672045651) (lf 8265096221399022469198) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283625) (lf 8707854095871248138296) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 79173159616528) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 954857684640268332) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321693) (lf 81373255860236) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 120960238452816) (lf 3227907) (lf 3227907))) (node (node (lf 85835946946058649289785356) (lf 7516717080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 1008906378532012084) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 7748515297854340235284) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 107212047908880) (lf 13221666949) (lf 13221666949)) (node (lf 12416524455) (lf 927827290380369948) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416656526) (lf 116553870278720) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880243) (lf 114362765934666) (lf 16577880243) (lf 16577880243))) (node (node (lf 774698310208405636) (lf 7822176171160722800656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133053390676114) (lf 7822347321140702724136) (lf 133053390676114) (lf 133053390676114)) (node (lf 134705007206597) (lf 1117010363654537302) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 8707773033276978577468) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525670533) (lf 927833887449874456) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584825526706189451290) (lf 837765192095268910) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585337444088905808) (lf 101164465455116) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3326229)) (node (node (lf 121508719730829) (lf 1117009263874179096) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217785703672605851654) (lf 123151745286196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 111061815083046) (lf 136904835915945) (lf 136904835915945)) (lf 3490125))) (node (node (node (lf 7305658333200028598407) (lf 107214598111286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 1116978477548830748) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436416017) (lf 117656066375744) (lf 5436416017) (lf 5436416017)) (node (lf 136355885498596) (lf 134155183489116) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745222791) (lf 819734300642934800) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 1008898683024703528) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254360342726) (lf 1114120) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852565098911132447113276) (lf 8117477227315245695044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429905047) (lf 1116987273641295896) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 837765196524503086) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885)) (lf 3227943)) (node (node (lf 1319055) (lf 7895963154052764991516) (lf 1319055) (lf 1319055)) (node (lf 57729796874249) (lf 1117009263874179124) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155)) (lf 3375457))) (node (node (node (lf 92368171745412) (lf 7516782627) (lf 92368171745412) (lf 92368171745412)) (node (lf 11611234445) (lf 92363272126504) (lf 11611234445) (lf 11611234445)) (node (lf 50033618214931) (lf 1008922871206674504) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 7674728341350577111096) (lf 16577880279) (lf 16577880279))) (node (node (lf 114909770817673) (lf 954842291477413904) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515577) (lf 1008900880973856812) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 8707745983091911983112) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105473) (lf 9003056050843736145988) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 7516618776) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 954858786031042606) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 120956211920916) (lf 16443580645) (lf 16443580645)) (lf 3326259)) (node (node (lf 15100813469) (lf 774704905331245084) (lf 15100813469) (lf 15100813469)) (node (lf 6241787979) (lf 1116992771199598646) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 111063023042616) (lf 1957999) (lf 1957999)) (lf 3375473)))) (node (node (node (node (lf 873778601320824964) (lf 3391869) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 100617059360903) (lf 819740898920677404) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285399777292) (lf 954865381221662778) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 13577380161132323209296) (lf 114362363281476) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740957921293) (lf 79172353589264) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 1008898681950699560) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 981897975981359182) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284712) (lf 7305793462074738245692) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 783712100156669976) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 7822347323339725979692) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 101164465455116) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 8707854109065387671632) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 116553870278680) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 102258876825652) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 114359142055956) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 107212853280796) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 85769423749148) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465225) (lf 136347495497792) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 129755928952906) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 756683909751963664) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 8043735271623384268840) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 123153624727648) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846119099) (lf 9002947960054632546364) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 92366493253656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 1008901980485484590) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474257) (lf 7453331359479384997900) (lf 141302345474257) (lf 141302345474257)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 123152819290136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 113254932742196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093864) (lf 129753513033766) (lf 136355080093864) (lf 136355080093864)) (lf 3162451))) (node (node (node (lf 22541666230281) (lf 113262784528448) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199746654346) (lf 774711499716657192) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192777) (lf 123152819290176) (lf 62128917192777) (lf 62128917192777)) (node (lf 136355885383892) (lf 6936804531906789441586) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 10035172900632860393480) (lf 1008885487811067920) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 92367299149864) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 134149546344456) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056879) (lf 8707800059272789360708) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 95661806960664) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860085) (lf 981880382318706734) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 87971266216078) (lf 9150341751067296202780) (lf 87971266216078) (lf 87971266216078)) (node (lf 6107553867) (lf 119854284357684) (lf 6107553867) (lf 6107553867)) (node (lf 68727060930667) (lf 103366038880306) (lf 68727060930667) (lf 68727060930667)) (lf 3490145))) (node (node (node (lf 5033271307) (lf 8322088995) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 963862685005807656) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211795902611) (lf 117655261069384) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 8560172056890246201400) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233932) (lf 79173159223312) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136309) (lf 819749694476828716) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 111059801817096) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 8560226107782356140102) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 100060390408216) (lf 12550627475) (lf 12550627475)) (node (lf 12685099180) (lf 9150548926545760272430) (lf 12685099180) (lf 12685099180)) (node (lf 15906676933) (lf 6936777493816350752788) (lf 15906676933) (lf 15906676933)) (lf 3506487)) (node (node (lf 417827) (lf 6862972507520915324956) (lf 417827) (lf 417827)) (node (lf 7315480645) (lf 1008906378532159542) (lf 7315480645) (lf 7315480645)) (node (lf 7584210991) (lf 120958627840056) (lf 7584210991) (lf 7584210991)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p25425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35621d6c39b07593e3e1cd8f8ea0730e7c79c43ab87360eaa1d7c39b075d0ea61cd83a887e70e7c1f943ed873e0fb21f5c39f07d5122e1d0848a89230e8424843c1873a0f021e1c39d07850efe1ce83be87770e741dd43bd873a0ef21f7c39f07dd0fc61cf83f0891f0e842474f4d873e3d3280ec39d203908262c08208a06f16147e24f7180663dc27b5c0371ed540d62bb8656a06704040268222a063058c817c7db0e77204439d502d804a0e9a815c55d0cad1d6e408875a8f971f843e5477d90221df2814c251068d409e0bd81b8900f19341d387a3100d40960838a90a0471cd440350218b3e165c350501f8dea0a540ef501d80aa16841e1501b81ae034c00f43a7872a0e9a80cc70b0a71401e6bb8e13031e349a6d0cda1093e126c6cc4da19b42129c7714a8da032401c49a83031519401e18c9006a03326445f78307152d12361d0848c9dcb127c7725017830a032c0ef47498f361d22807c1f3201d1ad60b986b508ea139280ac7db101f20444074f279e4e405449983051261405618e830b15153c9e18f8309063625f2779cdad1de612747934a91872a00940988737074d123631e848c930f2a444c3501387420e6c262501182f202ac0dc4e4b9c5235f424e8e4a891b0484246500f8e1614e47d2838e97ef0e7c2ec8564841300c4142820880e700ac024807295232fdc18c830315212fde551830717ed261e4c3894106022662806c59f0b361bd2805c25106910a960ff82a4a0130e84246500792fe0c044c847f18b1601042da80690f4f1fc4391c7d50e451da63d38768a00b0304148500382f606fa800c5d9012a098a7ffc6f90c8e1b4a7fec1f5016203fa7fdc5850419346e68d8d2104d634a27fcc56d0b693fde14c8f538c1a18242b24eeb83fa01f41274d539aa63bac1e78ece9aa70f541e48f029a93354c7a98d4907fe358a7a9cd531ea60ff46a54ff587aa15b41d34ff3846e0bc41134f538806354e6aa8d530826350a5cdcf531fe63fd45c8831d17353fd6181830b17753fce7a9897912d60c144b74ff1806a04e27f7c6ef0dd21a9a7f6c6fb0da53fae3178633069d3fa620284011de13f9e317863306913f960fe8085049d3f8e14087a48f471f543d14fe18b0e00e41054fdf8b0a195a39ac7d50e693f7601882049fb70c7c32647a58062083239bc7a50f1a1cda7ecc413082a331a7adc5a11eb53f5e23380d1086d3f562ff80c1051d3f4e37d86b10bc6142436a861d1fa3207c41087f89f9f0db41c74fcd8bfe179430e4fcb8dfe0e327e4c70708ca14ea79dc0b101563cec026801e9f8f348c1408e06817b07e405e469d8d2a1a7437a424d810a09323b7c8190edd040e2f385e3165d03f608181d701f93f1601a820a81f7034407d4fc3824212427e0c7210f3d3efe1ce804f01b60f0a6ecc1fd03fe37627dec4131e2d0ab600f8f61055a0bc27ddc03104113ee604683ec9f6f05f40bc83ec9f6b17d400f817703bd3ece3c78f0d905a1da276fc7d91da720843a24e378f4e1ee205ec0cf020102e605c800d0179356604683ee9a9f39141ff8e369a8b353c76f8d451da5353e6a7840107fe35626a7cf0d082e353a7d8c1cd01c93ebe0b784e69a8b101c1ff8d449eff036c7bf4fad811a0fc27d5c5750b9e17ba7d4c1f31f463e9e29d8fa58f2e1f7e3f087de9f4707cc1c84fa1805e3e0400f4f9f8d6a05cc19c4f9d8a52151a1d6c03707593e6e31e81210569070e31685650ce2196a0e0c1c103a6070a099c2c5094e041c099472190361c82354c02f02711a9635486eb0d4920161178dc28e331c64402864e9f3319fc0ab82f09f2f004c00680749f2b127c08481329f2719fc0ab84da9f231a4434b86f49f1f00cc1d64f8d829619940b38f8b8d1a3e2639f87e110293e1e0eb81d5053a1bcc17941418292199c16e868d0ef620b4405413b8af6081a03dc141001e04ea03cc07b001601e27c1c39f1f053e167c081389f07176404a83ee9ef71af41a440058aca184431786f4800700140018f7a9f03044c08881de9eeb16d43a9cf750ea53dfe30784369efb183c21d4f3b834606ac05581df022202d400f81a303563cea7bdc62705493de62018e1c9eef1d643d6c7d50f591e9e41687f68e231c443d34f7590321fb27b5c39b1ed51d7640c875c9ee7100c71147c18e321f023f7c58b076d1c5638a87ee9ee315e47b447a98e2a1ea23b8c58704191d563aa881b0ee13dbe37d861e9edb206c3aa4f6b8b0612f41d74f6987360eb27b3c7010d113d9640c87528ee71dcc3b0c8090ec13d8e3ee872b8ffa1caa2fac15102aa007a2f8c5f50aaa17c27b0c153029e007a7afc17d09f13d7606080e69eb701541124f598f0620b440e4f57822a0ad27aac06f00e2007a32fc2530535196632f85570cb13d4e7a98f55062e0bfc4be4f559ea62fdc17e89989ea70c4417c830f130d3d461ad8c169e9f045431982b49e9b05e40be83f09e973d2c74584171ce93d2e20384011d013d2620b8ea09e8f0f1c1ea8cfa8557157415582269e8b1ba40bd834a9e87045400f8563056d3d0670b86151c2937be6f786151bd9242e637890b1e7f322c22d89049217114c22b843f121531be22a8459088631ba79ec04d1e7701440ef4f3980660eba79bc02f027d09be137826b1a35356e6ad8d5f082a3ca26adc4170826356a79ac1f30719) (q (ReplayFast.packedGroup 6 0x43b40af90290bc61b7c86c8ba906b242a470b80c304fe413a36fc0bf01b61b7c415502982be214c690902921cd440647190ed04562fa40af84711776410c0fb8853013240a487fcba917da1c240af85e30d660d6483a84ff0a1220c2814c17b205243640dc8115006a406a87ec23b206d43ee2008e26a1f319dc37a50f787be180c21350f58d720d2c879c6370de943c6301828ea1df00d410650d982f64362876c1ef177508ae4718b4301822fa45dd870904562bec87680e521c642b4392826b1e1a3f52876c0a311c508ae5f48b4317761c24471822b21c643ae2f18bec84572d0c04c8bed17d2057c5dd87090bfe238c06090430bc618743ff87f710021cb4786879901ce3f54802838f072208ac1248359150e0a245d4820302f617ac874c6bd0699439e1ac8ba8906320c40df50e58c3a09242ee8288a1c703042ff882aa0872864471904317d143861b786ff071d410e82190df1775410e8218bbaa1bf0dbc5f650dd8182039286dc5190dfa14ea86cc2512142435e378834ca1771acc19d508183e61c2c29e507f8dfe41d61c78f5d8daa2f5e3f4879082bf2fa483b8be917761c241a88bed0bc6057c83f861c82bf2fa45f685e302be238c83a8f5d0bfa2f4423380d11c8a3ff42f8415f92f2057c0308bc682bf3d7483a8bbb03de0d445f4906f0f261e5c3968bed0bc61e543f586fb0c3a17f45e887910fd21b8c36a84ff0a362f5c2848be102fa17fc5a180db03ee077c4bc81430e76420442980e90132028c0dd8afb024a04dc85d815ea1ab0184073507597d22f9422c8bed17ca14545dd81f320e9415682a861ca1a707c403090d18a7a40bc0b350cf80660eaa866c709213d432e14b829d0c12098a864c73b0e51431e0e690a8a18b3d8c29e50c39e1a1c92860c0cf040242ea85fc38d217b414c0b350bb85ee2e6c10b8297053a094c37990b99ec20bca85bc0c9085141d61a89066a08741d43cb872d03ca410c5e3806112f142d635f84fca16702bc054801ea16313f427d847d0a6541962fe9064a15f030c21483cf0c3d42b606090a8a15700bc05a50a9871e41b407250a78d7205fc157834ea14b17fc84f50a3819e4286128829a9ebb3d745f4507b850e39127aecbed0bc61bec50c852120f60d445dd9075213e1e443718f5ca13f41d484ed05d0c3941e62f186fb0a4205bc35883df0daa41e4273509b830e13ea414c6d50e931d244145099819e3ff284bc0490445425637e85150bd2424e7f9853a9f633ec40ce50918afe0ea2847d06d071d42360a58166a11705f427d50898bfa109a843c5a1078142160b7850d21071ac42735081950e2fa45dd8bed0bc60d4483d8bc70b5e186c83fc8010f3241bc83ec1eb12f141ee83b8be8a0f31e34413507788aa2f1a36fc5fd17a118860c386bf09f5186e31086df0c3541d60f2906ea0d741ac839c7970fbe14f2838c1ed12f141be384838ea0db1cb43cb4767819e0a6a139c38f04e61d9c3ca506b8e160e3a834c02b0415419e3858fa7071d41960618426a0c71fac30f5061811a02ea82fc5fd076610a282ec7991001416e0fc8546a0b300ac4c3505783f2152a82ad0490a79414e39f8796a0a307dc2a35043887a410a827c29b0c1e2f42826c5fd0c3d412e29d90498fbe1ffa823c82101cd4116307829aa08702840744e4b8c060a426d0cda11c9541061408fdca07f15e41d4503d81ce208430f4ff58d6213927f9c6d51fd31fa43ec4fcd9ec6039a7aec7e90da93cee3cb87df20313c9e01a89878af6082a419ce031be6105c68f483182fa2f82417c045008e077a416c71b0e951f960e887e49057039430e88218e5e2002403c573100d207e3588fae9037030c073481980560812408c5190a712026090863d056d1ff63f486d88ff700bc79d47f59fe6088a3f9c57d0bd51fc61e787f08fdf1bec7e64141861605023f0c4071fd11f560118ff48b933c9c4c3424d8b9209323e9c3970fdd04ce0128132849f07f4127479b83de3d721dcc397077108560fd8214842707ec10942a783fe0a9a1dbc397076d1cc63cd87308f331e6c3cc47818f361e023a0c79b0e811cbe3cd872e83a31f840e847478fc21d1a3dbc7e10f6d1ef63f087bc8f1b1f843e9472d8fc21cb239fc7e10e7d00263c680088eef1e343bb471b8faa1c6a3f5c7fd0ff51eee3fe87ba8f671ff43d9476d8ffa1db23b3c7fd0ecd1de640887788f8f20443e3410f9042043a3f4c821103d1f3e41087ce8f8720843e147b590421ed23c2c8210f091d9641087648ea320b43a8471d905a1c723e6c82d0f991f1641687c48f7320b43dc4783905a1e0a3bdc82d0ef51e2e3fa878a82eb20240ba4605903618123a7c8190e9d1c3e40c870e8f7f20643df46e790661b9a3f3c82f0dcd1f9641886e68ea320ac37346058fe618122a8c7e70aa11d3e3f285508e9b1fac2a8474b8fd215420e8c74f03a11d0e3a681d08e631d440e8471d8e9607420bac74302e9043e398810e80131c74004471b8e36002238bc71700111c4e38980088e1f1c3c004474583ce14ec3ec88210e8a05b40cd881f0d661b4c3eb882d0f060b1419c503b806e12e41d7447b873211ea80cc1f3203101ce11c80729e730e6c79c4fc983e23f227d1c70b1f453f962e48fe49f6f0e7c7db4fb9873e3ee27e1c63d1f853eb61cf8fac9f3b07dc7ce4d59873e) (ReplayFast.packedGroup 6 0x17ba8e7c5d907e147362958533239705f427e51c98b160f3c02083b6a343162c1e791a09dd7171c1368eeaa38f0f3c78251c58b1a444a8e1c58b079e16d28e0c3d70c2a16ca8dfc5e318f1137e33f84dea37b004c1f751bb84ae060c1a351b9803202ea8dbc7770d1146d60f28b42800f001c15351b386b22baa8d8c7050d120e443bbc799102d1d363bb874ca35f1c141c851ad802602da8bfc02722fd46ae0078019016946a62ba85baa34f178c41551a1808246828d2c58b0c2a0f2c2d951a38f4e16ca8d0c425076d467e2c585b29f8306c405d47ad80460e9c7e080668e971eb43a5519d8aa61e9285ec6272179466e2ad85ea8f931eec3e446558afa19542af85eaa333052c87d916b9f12058a53ad16b14e94096253902480d3010403451978abe195a8cac493074d464e00580150279464600a8226a31f176404a8264a31b42f42da518b8ab60fba8bad1750b69462606481d0a30f1ea43895185911a0c1444851838b42015411351818af20eb28bfc0752047004c05a4fdb89d23eb279cc04b07811cd62c184b71e7119362e785ea861305743f841318c4e041c18482a50eea1dbc39a88031fb604c2184c307061204c4811864ca2fb160414287a4a2f70d5c5d55179897606cc03d5177803204f2505ca0d14160d6450d51758d060c921dcc3cf0b1601041dc4ff9878e162c7fc51738b2a0f028b8c4b522df045c09e516d972625c41818bac805b00b47b4516ba2d60c04183896ea2d724bc1818a76a2d300ac8b3c585041545962ff861ca2c70da47e551618d661d428afd15f175a0d645d0515f86be0da460a50a98e1207bc85450f38c7643ca8aec6b30da9197e00f901b0cbd456e2c18f8ea2b30a6c14e8255043615928abc5ff08c6187a8aac6ed0a95366620b8d98a2a719940a584d0a20b07c406191050a7945460c386bf09f1453e38686a2a29b032c066801ea29714a48a4c70d20a1451e8368390a28b1c34235854aa28707c4230853ca28319b40a682dca27f052c33284ce905314841b18828a27b1a3437286168f0314f489c87810fc544ee2fa84dc9f43022c7d05137811602ea081d13702062cb289cc30b0292199c16e5137820617a465f51358b562b82826c5ad2099137e0ab84dea2671ac484950fb8cca1a2276bcd490fc23b5c20b8f108237047c08d81de9abf3c3c87d8d5e966b179c2f18b3494a7145428b850114a544c64ac85e312a944be2f485e7138d44b621d8468a257145428b850f149d43460f690d0a253002c00980baa24f1ac42838feca24707ac891512583ee14a42a2512386d21bfc187838ca24305ec0ef511f82f60d3288ec06120790b9e288900e85570aac173511b8c1e036c21c50e3829a438a88cc6330cb5445e0f78fd50e123c343c783908b83078c37d80a1143116fe2df85530b813ec60f1872d0e8e3ec27b1cf6301c943160f890c501cd2ea60f1812900c22ea40b4511588fa136a884d10903020ac2889c03f0429439630790e4a22301840b351099f364424159510f8bae098a886c12903c2066a885c6b10da9442631d84f8a20f053c1765105884e440e3dd87dca20305dc09a81ba9f3f0a8c7cf50ff822a0ac2876c15709b9424e37e9092a1d7406c14e50e787420e7c27b50e581b60a72871c66d05b540067bf90012089437e00a8138a1831bac37690ba833b1d240ce482982da1acc414819c8e8b14643a250bd8e2a154284fc21705320a5c379909ea177085c14e909f83ba0bca84dc251208b036c822507d80b2083c2d28246a0ef1bfc85e8390a0e31af412c834ca0cf00a4417801ea09f3b1c6c884a71d493fa67f48538a087076c0805003805a0eaa5f4c73b0f260e420afcbe920ee057a70fc17d0a4a06fa6a7c1f320cd2fb608a813c97cb032c07f4be19a9e387a0afc15f1c812f462aa855f0cb5081e2c28206978f098412f85d9213508ae12b822a97771f1c3ed4b43871e2bee0ce8a878e8e1e5a50cc5e321c509fe37890a0845b1f143eb853c84570aa400f415f977641f45f48bbb02be09fc1158a871686033c5dd822d03f22fa40af8afb143202c486c90fe95f72fa45dd8709045608b42338bd10bfa43ac86f909e950f2fa45dd8709045608b42338bd1178e07e40af80c917ca2a1c57d8a1901622f8480190fe97cb2fa40af827e82f305dc0bc8f54950f03242fe87970f2a2a1c3de87eb01e610a430f83cf19ad2bee5dd90e117d92a1e06485fd0f1e1e5478687eb21ca43c2429c0ad1f6920c60b6904e845b2f948388be91776057c116827f84fe2bea116c22b17d22f9485d8a1903ea2eec3838853016220c47d4822d168643048218a8692f305dc0bc801e845b1c1c29d87dd0fd61f6c39d822b016207d40af88530bfe08b405f81cf01f2187c02c8bc70b5e2a1c4bc8161024a06e480881771ea920c60af8830845b17fc383822b0a763ea43eb87dd1e1a1fac30e861f0bba08b285dcbbb0a2e437c833422d8b4a0bdc0af828f05220924107822d05122a1c0798246906313fc2808830a09f0d8c85d5043863225e281ec14902cd0b9e17382b497c317fc2928be117da43dc2f187b90fee1872814c5af00c640f25d4d0c901cd238e0bb813503791b7e29e902f02d108ae1158be915f6057c5dd827f97da17c42f3836d1c2d08ae238904311c607dc5dd8be921da08ac8808bed0e12))) (q (q (ReplayFast.packedGroup 6 0x119c82b52c38cce0c2c346521583d604a41b3921502c93d2e08e81de8ffb1ff43c84ae7861e0c0c5734e999e9634ec69883ff1a6533fe36686c91d31331e67f8d010802331a67fc3ff19fd4b0677e83c91db54afe0c3817f091d471e68691c71e594af60ab82f28427163c10952a783ca0dbc7e5515581f24a9c07e47cf8f9e1e42782c11b091d06760b7819d221520566868eed07923c120e3c1f922a907162f18ec4833f067c0e281a082d31a3c40a873f02cb05a40e38164a1b7072c0cd4edf8a32436c76f81a08e8b1bf43a24fbfa03a3efc14b52bb877e035c14b52b9844601543078cfca56f06dc1c251858e0a42fa476c8ed230a0c2c18b88d691db23b40af82fd11414ad618b88b0a5670c3c54250bf83d642fa40cc24110314ac60c3834ea51b17a4649422380aa088a172cc47088e317a028c05105c93e2e3338f8b22391d4e069928c8b671d4c2d952af83d6484e1c687770d19475e32391d70a7943ee32390fa9e8f191c90947179a163d1c678417582ea1c5a1bec1b706f94ab60f6866702921c0c29e87db25571cec3be880f2482058c1628688a55307d42348100a54f07e423452a58dda1bcc35352a38df2191c34452a1801a004c03b529f8cce05243f240498092011c17a529d8e064a6e0f6853c86fb0d3c1be5299861e297294bcaed12972c2c187894aa52b052486842e585ca0892949c5e316394a4637686f30d3e0c92409c43100aa0efa3d9c7b310254a3e2f18afca51b022c14b528b825240c6818853ca5130ecc268528782c6072c0cb528383e64a0a937d26f10254a160ee80f8a03340647d28f34a5071c2c8398f34a5031e9c033422d845a2bca93fc11b092149f637686f30d3d49ee10b82f2a4f32bac18b8948a4ef04b44f75015a02a14f2533c5e314cd49d60678296a4e70da457c52718fba49be3f58616a36746cc9378311061e2712937c15f24db0c744bb51b398ca2ee418b89969a7f0da45994b1395f20c3c4aa4b09a3662c16582836906a62c22582cb0506be2c524abcb1302be0c3c4ab4a5b94ba299c1ac8a5a9a7b34fc1ff8d3ca4d7033c934c1f50201499e2008d40a4cb022c05b526383a6076c07c51b395fa46cc574526183ea06e292fca650bd22b7a92ec42d1ab1496e5528361152549660a590d0a4af299c52c836914b9495602583bea4a7192c57c52518c4e041c1534205806a0812927c1f501f10a9608382a49f93118c7e451599ea6456236fc1ed0dbd47062e983f0855b158c15651338ad24702882c5032265113e227910485570144155511d83d244722e0c45d0b81429638490a4a15b07bc85650d388c2434a3a2c35f0e8934162c88d049ec707c47b151a58ad2469287bc0c921ed43661bd90d8a1bb07bc86e505f8892417a67ac15319e9471611791c4a1c307948704e1f83ee387a86dc1e721b51f561ca87d4849b07f41264f358e163cd2926c1d303b603fa925c37f24930e140bd834ea0c300cc83052478b0e3f8a922c4e907e104fe7c0813ea1db19fc87652438b22164c37a52378a4e48da920c66705b548fe2bd8246a47b0dec91dc25123b148e60458087053548de23e8f5e9dff006400780f5035e02d2767c1f70a893b3602983bc99f733ec1e983cd1d9d33ee67d83c519e134162e585750ac933f62cc83be99f3013c0ef491388a6115c22a891299eb08741794cef83ea03340ef4ceb99d633bc68283cf19f933be6758cf919de0f2c67a4ceb9d9a33aa768c24100f13b366828ecd19f933ae67c8cea9d9b34141eb8ecc99fb33f476e4d0587a60f541e48efe99fb0f5c1e68ed099f333f468283c719f133f61e883c519f941661229058a46b43cc15b523381a2077a75ac1eb02c53a9e0f281ef03d6220a750cea108260ffc75a4ea19d4e100c7505231a46248cc5d88129132548ce097812b12dd48c64918a0d025a28ba857c35306ae28527e4c5fd01861e5c3ca872d0f7a1fac85780e69ec703042328f631f913ea63858fa8a45f179437d861ca45b030c22885fd085148ae045826286131c0c87d41318ad61a140988308854b189c152422d8e0607b4116913ea45318cc32b52278f8a202a912c585046e082a911cc99195a113c4875221848201da90fc6a102bd44e601283a70f3a1dbc08382a522722a4290ec08b04c1486e2bf8f8ea4330c3c90bc163242b414c1c652138c9232ca908c019027d483e00c8138a41b045409c520b8b0e0ea279dc1f30e163cec1c850c5889e030c8625209805208f40248076a093412430e52078c66481608a82b6a4071614015820ca403010c2c783b6a3ff405434651fd829607b437e91fba06214e23d0c28123e91c6638c87a0a3f3157c24840c78c660ada062c0c5018e1c3a8fbcbd70da147d62c287a4867b0cf41bf51f3867a0df28f8c2f5064943c606490f0a3df0bcc15951ed806a3fea8f5c1090c4a20b2831d063072147a6824861ea3cf1c241c55063a0c61e528f2cbd70da5478e08a8ff09f870e847e151e18b0241a28efc58121dd173e2e783eaa3bb012c1de50c78dfa1b625a1c52108ba02840f186fb06de431c5a151db8cca052c382831d07221e4c39d87c7101e059c26883cf0d19476635f8187069941d637f86b120e9421e02a9086a3af405434442138086084a8eac595077d17463df873284fb174413e85f2a3a7099c2f851d18ba2) (ReplayFast.packedGroup 6 0x368c24d8d9a85cb0b9461d939918790b96172845f18894e9e3848390a74b349471084011c713006384861c97f730042268bfaa747393471083fd1c714e861e583d11c354e7e6088303137d41ce8398fa2a73b37f49cdce4f0d0a394a9ccc44d18694e5e3839054a72b30f42298c5ea0d707cc385906a8c331c2430c5367a0ba41ba98fcec70d0a3b0a920c12109891396358816f0a1a13928ebc17f26fa0d3a31fc1170c7d40560c093668ffb0da43fe931e9daf1c0c8eb43098e0640541844d498ba610b41f54339a482072c19c433785420cda3f0cd491dae1f8420c84151db1414629290508eef191c3bb9122a72748c46c447fd8a421ff23bbc7770d154e4647f837511b5010e021821498370da460d48118df220427acc5e322b920c67ac883086bb0d741af8a34a1171494845538f9f1e1c5a9a8c12926a106860f0812906ea14840d09122a5f34be4951538d83d607844564c1b86be306a9c5d37d003d47fe38191fea71346ac3545381a70226429c3c121091d22be457938711fa0c5c4485387861e0c4445048af82be236c18e888a804f009c03a48ab915e0da41b788aa915f22bc1b388e4a50f07840949286a70b178c5b35383822e12fa9c0c3171759408e0059022a5cf4e0497389a0a703117c22489aaa6ff0d7460a537d82323d2a9bdc1f901a2119c07f53798e120e329bbc24104720bca9bac2f1047a0bd29b9c11d1ea94dc6382838c983328c460c836318c54dbe2f18f30a6db16641e15367a6ce13f29b5c5e321254da60688434a4271c14909536789f6120c2995365819a015a9b1d1e306f64812957c705255d28ce5148a32a5f70c5c97d52c183e6079c0f689229a073b0c75283d519d133ee67d92c11a053c666818edb07aa3c629b0c57726254d7e2bc9312a6bb07d405880f8a6b7416c23453598b320eea942c1d525094d5e066815300ad4d2e2a9934aa633004c005821d1ec2015a519cc6714660d8c60d51999ce2360c1628e5ea2771c140f59198855b33d415650afa60644ea515c35306ce0da45154ba583aa4c62513d0af185e289c1ba8ba4925307ac0f281f312514d564ca81e11461485e0a59216a6a70c7418889709f0f18cc7c34f179e123b6c1fe8f16a6a30d9c98f81a1950e06829a7c289069609929a4c11526914d3637886ed24864c4c9a5c5550c214d269a4914c832f07941b3931f150e065a242c6f10de6158c31f8485003d4d262b182b493fb27f41b78b44945328a450b8357174d28a61b3835314514d1e1b3836914114d161a78380a687174c1f7530983ca4c229a0c0d108d14cfe3198fdea67b022404381de809f013c1df4d178112345a99dd00d044d4ce60d180baa66f24a40978974a087074c82153358ba63562999c4c1099218c432b4f879f0e1312998c31714ed4cbe37c85150a714c5e0ea9316a65b0c7498d4f599eb24572995c7cb0f2d4ca60a58665062e19228b5c665029645ac34652e98c8a4ba2973c44d133912062938480a557052433392aaa3ff4b9c33291fea64f0bf457f51fb8dfa47ea992c7bd0f2d4c8e1878af89027166440953218b2216f298fc1e506ce0e3298ec55d0abe18427ffc1eb0e0a458c28d8369236e1e4437087e91ffd058e094836703c2058c1c64aef95de0f7c57a531b825607ac1b7851f1f96058e3c987970e761d1c0b152e98292199c974518982da462298cc1dd02014c5e0ee80fea36f0c748918647236d066e28f819aa5f71be497d526f8e02191c2f1926f0d0d4bee0f392faa62b01ec6c851fb83da04b428891fa8eeb11cc89f472380ce1c8c3ba52fb86ea4bea86dc8091f25058e86d8162a5f7146432392fb0a714c4e2c885baa62327dc1b78b32a61f1be43228688a05f40bc0b052679d6e499c755530d861e485a985c37513d112062408f5e9f133e2475a53098a3a1c0432285e306de1b645eb838c92a3256483c8950a42f07ac90b4649825a1924974528b829207b417e928aa60f085c19092bca42f04a41b39216a60b136c26b8155077d4c0e1d0839d09ad3e1e1d0863d0ac9366610b8f869a2f06a405d46dda4ee25144a7812f12391a3e6cc8d168d171a3c36e868aa603199434652fd8dfa4bf297fc6450da54bf628a8536a5f71f6c3ec880f0fd21a2497cc6e11ffd4bde187815e8e43137439084d69dfb325463e864917911d2678c8edb078e3bf20cdc6d30e92066a97ac64b02bd4b8e40787e925c54bce28d864b0db14b2e05292caa5c7191c97144ab8a360e94096864b0956058a978c6fd21a149e637c912306d2191c3fe5097a4f20c741888944a067425c81952ef8b0e161477c4421874a1082976c14b02c112ae25587c30e713e9e38581eb0a2a3e9c89152eb8256067a974d16b0d113b7e0948edea5cf1c0c29e50c782ae0bd276fc3751dbd3fa67f490c6829b053426750cb8ea6432a972d2e725ca285a973c12902562f52972c12d149949de972927713c94b96094812b15e14b8e36886e10d114b861948dfca5bf074c27c52dd829242fa96dc1f524654b660968af88e430544247471380ce1c8438952d786ca4a0a96ac70b1f4e3cd23c0c7030f014b4e8298eb4a5a30ecc33284d0901b1fa4406478183da1e02967c7070a79354e38385368e2f354c38b52cd9f962f5c88552cb8252067a964c0412502467a963cf8102b131162248c44a58b)) (q (ReplayFast.packedGroup 6 0x35346a383fb1da935361e2840d1a99358677e8d611dde103478e45cf8ac215642f544398b9e193406884390aa60f02a35c1f7287a4dec07f80cb07da4e825f2d37b17ca0fb2a34c55b0aaa16eaa33c3bd07823f5c2ad83f09e97053c7a594658cea0bc27c4c70502963e2498054639f0200a409e4f239b4e3bb424e8f22a8c307ac0f7889c9833306468981931a4150ee01c943a9f8300bc7e0545f88b214ea971c6ff06223f2c3c992e30f213fa637e8fe8a8bb042424f862508f5202e2bf864c8ef724fc4ee812915090ce617f82a30cce1acc19c880b25450ce63bd87830671516e0be81f70a4a06f235ac5070d6951660308160a8af00bc5f646538ce6135a328c6530ca21592306c60d0de951560fa80b1037d06162ca83ba830306140c054538abe1972a28c1f90a89513e5eb838e97a704a45e9544d947a2f0c09489a0a897061c35f834aa6a30c3c9a853058b060ea28dfd1bf18f906060c0801ea41f00349074487890e19dc982544983ea03ea7c5c30b1f153d767ae838ca88f00b407e50b5830e42d235bc6b70d761592a22c0d1087148460069210a887164c33b8564a88300c410545438e1a150a910c02b244150fe3869410a87b1494767543b8b0e3da2a1cc087011a10da3b8c0390ee12eee9678bbb09a114ee383853aa5ab07cc96a54378cea1bd28e7c6610de60b74107829c8b4302548e7405580aa1682a1ac0d10dda10e2a19cf3d044d35766a38d4d078e3572458c8b100c224baa18c97100be23722d0c5a1077d443e03280631115137633d84dc86830d04887542fa1e60aca77ecefd25ea2f043238c7aa5eb191497a4d279caa38ec2038d26a85b18e431a86f4a85715fc7b45429848604eaa13c62f0c5a1bd2a12c5850cb9508e7d686bd0bb20d32a10c6b10a0e1b3aa0fc1ef1f9d392e0648e4aa83b1b94346541b8ce219bc2b2541988c61c243cd882122ad505e1c881cf0f261cec888511d83de0c0c5f4911ca82b13fc2a454138bfa114430e514783de451aa08c6730d3d503e0f7805f228f451c073540d8296199438283910f261cec3e3880f1d6a44fc24f8688a22307a48885053a0a64e9aa03c707280d502e1f4843aa8131b9430f540783e2119429e5405863a3e8a036c0d124d101ae33984dc800301b4000806aa42b0c3c90a47218aa6155c9828721091e00541df540399ae393c1ea8e20a80317f484e53eda7da2aa29ffc3bb26b24ff62ce86f4a7e3457c9f853fba10e0a743079358a7f31c342a353f78b562a129fac35f06d2305a9f9c1ef071d4fc66208353184d4e663809398a11f451c072480d901a1b4206fc1ef211e037a7a8c5950b752c1e7a893f115e20d4c58353f186ca0d545d14f51961a3d445d853bba776388258ed3f115da2c2c1b48b1ca7e34fc45d6836d17914fc61b283731881013e2ae804ea78f4f1c7118e57094e35da9f7c45121514fb656285ab15854fae01b83aaa7d30da437f91e522454f9e2ea83ea828316c40a053e58bfa112430f53e3a1b63e628f4c70108be47a29f0cdf31bfe104c70153df8dd21bbc34f53dd83e641ca9edc70d0a954276384909d0715139e1ef85fd0df6178c28486b10c2e1ffc3c687bd09ce4f660e68426983306440ca8d6a944f289c60c538d8e0e1bf46335307991e30ec1b78a3ca5df16bc30d42ab82320aaa95ec1e927194ae633a9306a16f160497746038c0642da240c6b70901497633f92bc8447168411150298ba649726a5c4632051286622e8a188b37166c95c4d45886233f2699c319063626da1fcc41107f234ca6a1cd451a96102c20883f91a854f5e1fc8df6a7ab07e42a4502f83da40ba70ec00f002a01da1fbc40907ee38722bcc5910af216f26aac4ed031108ce119875b0f25352e6a583fb081a3b626a5cd4b07ea35529e9cab108b22aba9e8cd571e12100476d53cf83d618629e6c45515ad3ac61e283d11d61328622a8453087e32829e5c57f00594f260b3905307114f160ec84f89953142c28b8ca889e7024c2798188948f291c9e24d5388b2354a9e3d3c71afa12846b653c7894a128c71453c5946e110c51f504983f2119c07d4d538e0e41246a953c3819e03e230cc619274d412e383904b0c3912b6256920a9b0f361c9d352718e0e49c429d4805999a2014700505d8b2215ec2de4619a0ba18629e0ca9714be0dac4e853bf9b0e41ba9dece011be60f5466651db80ca059a749d2e713453a0e2d885af196136360f591da9b0f41746004d859b0a363424d8d869cf339e4253849d1d2539e6741849f1cf14eee72984a71ae946e600791b8a773189432753b798f231ac2268c76a76b38bc71083c919ad4ebe9d78e40a76738bc66b83cf1c9d4ec666b8e4f045e36ea78ccf1927620f441eb8cd0a763336c1e98e2498e32e9482181012466013a220c44118e14ebe66b83d31c413cbe7768f2f09363c8a403c025094e201a9c3c63d270d4eb66f98df5079233329d0ce511c820fe471c52c19c5e38841e38e4e9baf0fe42058e1c84df1d249d08e25078a38c2136cdc704da385a134c26904de375a494c92925814e569ca93ab88b2115461d4a4788aa10fc52353a99a760fec74550558e0e41529aac1eb063a4e9a960d2c126a9415622c85e720a947a696785ab23d14e662d5861e9b471bcc2cc930526b131be6378c8a9b3707ac0f28924988b) (ReplayFast.packedGroup 6 0x349226fc39b073a4ed4710839f1c720e84724801d09be190424d8871097e404c7f881b30802349226fc39b073a4ed442885cf1ca617b409284df1bfa20ec18781c48bdb0e6c1ce93b519ae173c2b185591aea20ec0ae8dfd0642195a26fc2f7073a0e8426f832110e621f40e2913b1075173e2ac8011041510ee728839b073e10ce71083ff1c71109637786e90d45010e2c7804283cf17fc82a41c590da07142f18868838b21a4212886703ce13fc21985ed038a21242ff86fd087620e40f6853b21261f5c3ec87510fd22154367884b10d60b3416491fd2605079e212886703ce20f487388650a06173c72a45ed873a0e7c21e844d26d2217a219c1c5109217fc41b81f108ca412a212c1e7107a109429488690b9e178c43085630ab20e6c1d0865d1e5d109621288690b9e178c43a8099087a079c41e94ad10ca14240e28849073e3c441ef885f08ce21a441b885d0df645948f494aa884b079c41e94ad10ca14240fb839d073e152437688690b9e10cc2f18f0710be3c7c2128f1088770e7c1d086b32949079e2e788690876219c0f386fd0a42062c0e2884907360e741cf83a10bfe178c22c945f24e21f643f4885d2952216485a852f1e0e0f1c778443b838a21241ce839f074210ec1b18859216a1eec42f88690b8217b441b47bb90ca14840e2884907be207c3e887bb21ee110c434443b90d20714424839d073e170441b843b10be17b623393688877071442485e30bfe1bec290839b073e0e8483c844310ca42d442c8e9f104e20943de87eb0c06185c42e83c71dd9071642585ed07420e7c0e290b510ca20f443683750876217c83c8868838b17b441e886d06ea0e0443685cf038a21a22f6c5cf0bda219443688690876217c1cd839d073e178c1ef84e71df63b641e3885c8bdb417c2f69099087652b423445ed908a21b443485e50876217c2ac85610bda0e7c1d0915d216a529a8aec84510da21a437d85fd10b20d84221922f1fa61fe443287e921ce13fc8ae54a790ca0f7c71f487587360e7c3f0485b873e0e8442d90b510e945762f2915c90c709441444855873a0e84333866510aa137c43151e987360e7478383c91de1066e097864b0335417e82f843b10be21a42fe883708a247a4a5394af0ffe18742f1886ca95f1144061872d0f7a039484480a107be20f443294ad8a4a439a8f4c6fb10d9417e21d885f10d2219c41b81f10bfa217482f91e910d5417e41b885d20be4c0e9818862a9571ffc39680e2a9530d8c8ae54a783d220e221dc60f0875529642c86b1216a219221dc39d073e036c21d53038ce64c0a790cf211dd2126c79554a383a6151a873c17d21cd3df606d8f7ca943433c9f581baa93f11642f1904aa2f70dbc5054a2b941628ac8bd549d863e0c6c4cd4cfd92264f4a418d0e519fa0a723d9c36310610f6e3d983da9e730dec8134a4985e6167433f8f388a1f140428b850f1491526e28a850f158d0f661d283d8a933111c5f1549783f24f6a545c30f05fa2a2aa4ac5cb0b9a1bd28cdc55323353fa632585111fd124ae972892b025e25daa49c97903ea077c07f80a71ec13b3e0d98ecea90f43949a19486a32f15548cb549182423e4aa43cf83053126164c2948706060bf45dc548f82a2440aa46c631091d522e5f1845b11c152260fc80fe9317266c1af898aa90f25dc17c8996a90b0dd460e447f88fe13125fac369154126165cc8985061e2fd212fc26104be175c1a554838b3a19cc1e15169848245a2a40c5330a5e519e27484c4a02b40542974e958abe519a746ce8d08163a52a3fc0d101960fbaa3ec627054d51ee91c80baa8f30fd41ff8f1aa8eb3ae41fa8eb29aaf355ca3a521181564842a3bc2772439355e1fa8d56a8eb3c242068d50800f0cb4003824ea8e71c3433986a6a8e3033c14e51038ce6136a82fc0c320be440ca0344e78886139aa37c70d2589459622e916484d30d441348d1aa18f19fc863546d84b251ae35e834ea8cf09547fb44ef8baa13bc1f8408f811e10bc1f654538aba155c2dd540d89de4f9aa04c4b927d54fbe10b829ca0db41b4071419d8a1a067281ec55528a52886181903c9417282c515835d14414f462ba85eaa743124c03d93c6a34f1bec8d352c78aae17aa926c451277d46d605291b4a48b132492284c4a3bb37146ee832d1be106f604681c71fad03a60fa81bc81c7038c0e480e89ee71c043c98795101e1faca04868c8e6305243984f598dfe05bc28691b49e67030c9f74f1d86520bca782c3ff1ee53aa62f88e5c9d3f1bec7ac47ad8ada0f543d64e798aa6157432e433986be0ce271bce3721ed361606d942d1e09358633a86a69a9b39e46c24141842205025f4c1eb17d1350e0f5940c87973aa475183cb1d3d2f962db85b90ac9152e96381de887307dc7678529087250f42a586eb2006350c9818d4d0be22f926a6c0eb014e06a441788529a8707dc2a586eb0056350c21c45718ae215b42b98f329a873534058943d1d9e14a40fb900317cb2f946a14d4d81624c0c07f8283262e49348a69261022e136a59ac40b1c41195659a8b310bd2330221cc1f70a961bb4767943d087202c405381a9105e519ca2283ed0be24e8221cc02b03ee51ac2e784391c3a453407f44399d9e51ac0fb854b0dda14a4a1e93db00de4dec21c91dd0caa400c6b08d4d27a1355e2008d569a9b)))) (q (q (q (ReplayFast.packedGroup 6 0x2a428dbc277243a15543d251b584ee3f7232dc55d0cb546b61218328a1bf002c86f488d911a0be4448475d8eba3baa812c2c52049469e2bd823b1f890e4e2cb8392878716541e14bf385fa2fca8c2d18506260c344c85185926a0c3c54b517b805204e28bac5970b79458e2d585af13bd42660f59098a2bb1f743959066992f114464b515983e64efa8a6c00b23590eae1d583a90016154c1df40e183d2038289dc5151f5136163078d848eef0c5c3bb510d888650023fec3110c8e178c3fe510b8dfe14840508d468cef088c876464f8af619da003c6270ade1b242e3864f10061d743b78006a1d7161c87744d789ae054426c5013830e1afc8ec834b20263e6c85a50e78832389a861c45b217314546a750b38df6178c8b250ab8ce61a8a7b2cf650e2a471416a9174a133052c90c433382de0cca83cd4110dd248da833c1f101c9418e383861ea0bf178c6c3474b8a1a1d2a82ac665062e4a8a67cc05319f1411e0508fb097af1bec32383110da22f5c8f350318a2a517a80dc9790375404e04a85d904c1401e2fe85e7277d036606c801e9fff073c0b34ff9815a49827fbc6ff0bd20db49664ff5816602ac2fa474b82de3fd43e792a68cef090c7e244d789ae43b433b82b4876f1d2c1db447b821211ea78dcd0d1dda0f4c78d4fc981124ce27dfc6fb0bc6442a7dac6f30dda1a82070c0c30296018421480e09f43148c2a381d522293e7e096830f02964b4c1c44f8b8a2a527a7c3c1e900c2411c9cc4f61806e045c259813c8b3316649fe40118022524a7acc01121d53a560088e9497cb00445f246518022194235bc0110d6d3d560089442830300440c048538022214a4bcc01112f13d4e008941a9e6b004485c4f2f80224e2a115c011045505e600881789e2f004498c4d058022341232fc0110cbd3c46008914c9e1300448ac4f0780223e82782c0111ea53c0e00890669df700448594edf80223fda3fdc0110ff53b660088fb4838700440e140058022001276ac0111ec117d600885f49d5700447aa401f8022007a2b2c0110ac93a861b792a717ae1b5a324c5090bfa178c37d86b10c92209c3674e9f86be3e7a746c1eb279135762ab8d5c94331bec50c4e8583de0e421c5c36d07150436284810c850f17fc1434e7b86de3d620dec4670379121e2ae84869aa31c146a84e7383e6518271dc1ef274d38de385938c8683022c1a04d5f8022406a098c2c502611ff637f87fc9abb15747c34d5785fe4aaa637cca118dd354618e92169a8f07ac9a84d37863a4aba156c6790559339e37f91b699cb0c5c7ff4163861e058a654c1e11dbd306618e918494571474654481183c220421aec35306b920ae8228fbe8fcb0c5c95640a388ba028c2f3882a866714348864331887a449216ccde5065a373216bc33106660b5c16c87e494231bfca0f487d8186451a43dc1eb06322152425c1ef0e12212a43ad14b065117b60f785ec90e70c64a07487188ba469a437c45925a921b622c85171a9d21ae37d85e50da103fe00880d102ae19fc9ba923326e6022407f486983ee14a40dd46d98cea0c8a1c5c6ff07151b5e36c86db0dad10a61d987b90f8a10a4372928890cf4c04913915290cb06cc04690aa90c31bfc8f2838a87ef3c5c1fb8e3b07ea388a42fc5191f51217660c900690b70d8c5de485990b20da41b38a4e90b32f641b78a1090af057466b48558e12418a428c45d08862252425cfc9274d21260f590531d69211e2b983a6908b0f3c739483f8e164f721a0c27b068120f667283c719cd20ee1e483d51d090536336814c907317fc71b8c008d5f19d49bb46898f36430c80245618cea0bca29cc6fd0a71156635786ad0aa110ee33383050d1100462ac8561002210ea41bce551e0a38ea41ac16f0a160dac8da482d9d423adc75583fd1d9117be38085ab1f1511de0f593a6802300442f7414d88ea05321dac3b508ee20b2412c1ed2061207e0fa80b127851f461b892ca8f770da41888f348ee70c4c18f815e8e9307b499746d3819e4fba324c7bd0f1a110c1ef93d9210518ae1078e4a81c31c94070401184ce00422f6c5fd2499173e17c9162878b37cc6fb83ff1c05006e315801a873b1384297439b8dfe451a153c3b30c050a1e384861e838b17fc825410d87be207a034c6b10dfe1b4a00ec67505dd00461cd8e21002217b200dc10d065a0a9c3b98fe480231004008401782f60d1a008c5590022082c1cd8e21003a09141ce8017087a0f1442385cf003a09143248286802f007412080170036214472081c501e601a469b439f8502384200dc01b073e38e4692828507fe394200dc01b002202dc6924017803a091400b80110c9201d232bceaf078e3b0a324c01d07360e746ae80f30e920f161e283d11e0517b61cf8e388b9f007400b801100e9158e7468e7a89bf45ec51543a19abe0e8476a84071a8d0a1e1ce839f26d20a1c4378f09088621ea143c39f1aae02c441f839d26d221bca3c83df050e216ca3a835703890e861ff84171aa10e4e11d822480d30c3c41d401d8ac600742ac8393073600441ce839f0742335c7108e49276a38bc71c8041004620d42e7822909be215c1068851056a37a408682a30bda1c7c3ce87ed00ce01a40a481e905fa37f412182371c9e36ec7fc856d233e1f5416c87010c9117b6133875d0e1e3f9403f8dd104ee) (ReplayFast.packedGroup 6 0x5fc15754f99c2253767288de91ca6001c6e84e779cee5372a7bd1d91f853b6e76d840f1dd13afe26284c90a4e1242751ce511c42105c6924d8f9d7e3a8c2538d8ea99b18cca6654f3a9e626545db8313153d53d61868313133553cea79830f061a24f2a79c97506322a0aa78c31912e143e626f90f8a9df3b5417850f9a2be31027a1d2050aae082a773c0351e85126624c90f91dcd39de73b8409081e3a02a76cac515320c7449c54eb862a53a68c28a78a9cf31541ba8a2ea9cb18f495f8808880b393469284051c71538e18b8c52a9c30c4418789b6a9bf0c3c4d24e779d2239dc2098e8ea85b50b426d534584ea4d124c1c257069d235e46b94df12ea0be44c154df86060c3c5cb497fa2da0be4187897e98170c0c6054e8987fe3a22157c2af0699537674b8e7d08163a3aa6dcd47150553660bf938ca9af18cca1252cda59a082aa6acdf3081a347a772cee5141d521628e8521195d3b967728a409ebb07947ae530786d23d7637f8f5c9d673acc76283ff1d492a1e6478a3d260e30ec9538521150e067a343c6f90c8e1a1a9bad375191d0abe12c82af0695216e42d8b9e86bb0d74a4254d38bea136a7f9c2771fce5092779c5151fe53b965118a430672287a680c417080234025f9cef317e63b9462252fd941e2eb41b78bc89fe71bf47f992fc92af425c4ab54a5a94a497297bc31d25ed534607b80ef03bd19ee33d86f4a973015438b54b595fa52e4575530ba96a4c2c58a54cf83d64b8e1b492e285634df415854cd8c62048aa65cb19107e2c2a049c09307d9532605380ad003d08b657b815f045a2512a63cba51b595316a4084c8a987145458a54c1867e48d26d6c3851b5a0dfaa5fc3851be152f62298d4ea97707941c854b986de2792a5bc51512b152d61b4836713f533a66748ec307ae3ae28fbd1f7071d50468a8848d25610886806822085670acc1bf46778cee431a7cfc1eb1f3d12c6a0884b12205025e0ec80971da952cea4c8a0d06da286aa58c0a7015a04724ccc515133152be1a6817f25260d2208eced5003e077c08e82f4a95b146451c46d98db21a7a108c2111c954ea65708943154a2b1c5668d43863a350a4ccc52113b50c563b993a9061a0c544cc53a982be0c7c18d896e9833052c60c45b38b1a16cc8e24f499f02046c26243f987f24ea269ecf491a7952ae56d906b15493d262038f48a9534ac49f354a7a18e529602a90ec9a3724bc4998311128109b670a8ccf045e36d2134c26904da346aa4fc5871f1d52661b2837106e628d21e8ce4f07a238820acc67302b1468e5078517178500068d18000a92b3c449274df787fe37da88dc0db27f611c488d45f38cf20bd2131d23f1fc5024604882628aeb15d42f94fbb8af63eea877c57b21dd3f260178fc8a9270ff478754918af63f8aa3cd47128eb1bcc37686a28d731ae435e8be4a8c352447cc44dd8b2a1372a23c6ef288d3b8673b86851dc115f62be85f2a04340843508675044d214e0538852a88f176c33c54439daa0c92a0fc11925254ac635f92b0a8371614352540f8ce2089aa02c5a30ac9500699e80ba9d5f004c757537598422ffc9ba8bc2a7934f2494953fda5ca24ac4da53efa84e3f7a9eec1f503754f662aa8f68a7930ba41718246a69300d49a4538d81ea03b40ef538b99f20ef29c0d1b90d510896806822489af3e6c26b50f9894631125f9cc45094e3bca46bcbb717e626523f2cc8f0fca325233dd0f90cf615923f2cbc9134e1f94601488b91b6222c18188d69fd307b47f45375867232329b9c1ed1121243601880b69213429c1a786bd0ac91136484844d1219369e6d38d0ca4cb00c49325369825a192c6d45351a85a402608d900882630084098467d98a226d41818c0c8b3316641df46798cfa19e42b253398baa1bd2817d02f25353af68ad86a49d631a4c34c86f49d5f00640ac48df88b2237a756ceaf1d492fbe5f782fd13210f2e7558f11012d0f1e1e58eb11d7a0f1c756531f8bea3b32734d31f1cd117cea4a85f2a65f3e0c1d053198cea1a828e8c58123a1369e0ae8da69f6f02341f780bb0ab63edc981c1df1daa50ca97fc6ef0dd21a8296ac1af0352077a964c3cf25914b4e025805510610abe1578564a59b003c94952cba70230fa366c6c70d9a3862159c1f502f606ea063c0c70566053c95152af830213e2604c45f18114ab612c85da89eb1adc27a52ab82320562132c55b04c94a8e2b082f30b2616ea604c447181138b61cb83991c5947f632891fc9c5f39343638e5287670ecc7175293a1e60ad25e6d293179a1124a4c4bcda5262f3c22f8bcc846708cc1c85293978a2efc2268bc2a51b060c90dc17f003d3abe67483c91d5d38fe677912897c3486c2bf944687eb2f846eb8e3f07ea389a638cc7119f549260a78122a103117c840502da4920d227d2d29d1f4a50126d6c1f52241351612d818321ae0a6a276c4d309d613b437a8cf91a89369613b91f48e6f15cc81642a5858a0a92099c4a702661cdc4234d9d89b6054409e4d9780523e12622cc451b3a36942508d969b3b125424b8d9c988b31146d6527fa4e24a4c58d52718bce4a32926c3ef07da175427c4f0781ea3c1a91bc1df12f23e12913c4b7207d486637c92fea42f50b493f51fd9ea61a8a8f4c1a31f09479e67c83bea3cb15742ab85bca04b15cc8124a918ae6)) (q (ReplayFast.packedGroup 6 0x330a182c6b709f90bfe17f830506220be460742ff860a2fc417f8c529cc7273c05088b29b2b46ac79b430582be2ec41828b949aff365416582bf1afd36567318d94a1eb00548b94e63857a398a4b5d0f5279643d44b549b7936e264c1888972911b223444548859d9a1c5a422c3bb077a156c8de483da9061a9a41dc845107620f218dc31b11092fbe2bd87a492ff45b44bf8beea4af2a7c1b48ada98c3318492b531d80c207c47e6929a9d3b247418189e69d2f2c5441f8b2e99ff33fc74e86cb1d2d47de37f91f686870d0c98e52fd85f637f2965ce191c2e1b1c7094f0b80c224ca679c41719e53a06965935329be057a69dd23f0f49025604a9498915722ac9c888ac9a633c2c97e4ce3916622941b788c2908b39fc4228ce2812f077404b4c61a67a2a941b28a8893833a0463089c11329318618b830f18c110566988d3b082a105c74b4d3b9a76104c69c4e89a23e47649f34e8182be2edc18e897493830c444e04e759d0239d42098e889d1704d40d18cf9003d3a067408e9707fa3a2a241c4831ebd4cf61b9836d14ed39f653b8a9306be2a9273ace7d080639d27aad33d016934c67408e7d083234c226ec56105f50c7e26e85651eaa50b218dc31b06320c7a18dc891063622829e5c2590ac910ce2198e50a67300c44c34301a56214ba17dc2fb06013a1e2bf83ac831300540c44a6794ce299253ac4071d0d152e047809307da004c2a54301860229d298ec5d70d814ad62f28c7c9d9b01547664f3da6fa0ad242bcdfd10ae35d2179c67905e53b3692e83bb1d9a16741794d558c1e036c14f4885910a4ad4460496ba1d21592498c013002a355467c41898026062479e45839f023cda25bc5e71c050fee0d89380860f1164835430187f624c217dc2fb060e25bc180896a860f0c641838b908753160c25b83a897e7081c5f952e78aee45d294cc5e50c35497e0308cd6a30b16542de4a59a6fa0ada496ca59230a24b2922c06319ad482615a8f9b291d458e2f3925e97e704ec5f948df88ba237a8afc3490696096c90d485990b2539c5d84f0ba2be31041ba8a2c987f45448b14a25987e16b461e43639e16289462a8363182d457e1b4836714853d761b78f5c9e2b457c9f88bc89d873b1476186151d713c2e512836f06ae30aa515ca2b1495376e0c0809280373c546ed8f0b003639928fcc45327992cd62298be2809350ec03c804901e6082459a4a2788b2289a484c17f1211478630a8e54a31740246d041ad9c1a391c6f28dcd000e39120d3c1ad034e077a883d37d220d40f63799446a057154c8154e1d858a377a6ffd4dd1ca209ac6e84d6183de2862622cd6b1c0e38640998dde97e71a94405449997e6311425284989a3f1c3432c4d1b8e1a3582632c32906461c3433a869e926324c417c89329517439423447f382fa1fca417cc6529f91fce29393dc87f70c4c54540778ba60faa024d2a1009240f40248d1b1c3a45ec1fd807901ee00a403b83151a3e20bc0d28dff082a10646f993cb1c05012668d8e1d22f60fec03c80ef01ee00a403b8047224204f419483230cea01243f99207240a20240d28557005a12fa834cf810279346e7f08d1a9d630fbc1d04d1b9d463ac468d860c9d6341a4758930b0d493ac6191930b20d219d49dd8d1b07f610f434f870d274a462c960899f178231dc61b8fa718f9296657589450632296268dd1e11a363ac42bb932120d20e8469184ef1f213ac668d93e523c249141d04d1ba3f2478483483fb0742348c8c584ef25823ac468d88329d633ac42169342a3f3478470e920907421314264924509d247e2904d0690d4a47841fd832321da462c1d045b182be16c453c85ad178916c62d893f6a1cf174c1f84e239ad238141628ddc9ab72084a094d239ab6348c8738e22a30b0c4c1868948a2c73d7c1c0497d8a4a452217dc313061a0bec4be50698652202a1fdc3fb1c8140f60158987283641a2405c3151bf9103622d8cac87f70fec206880b0821407ea3384c8881b34942068e209d27197498e94268ba7174c99c44898912440a223ce9325ce26b422389be82cb04a40b2492da53224b268dd4e9230a53c45d647f3a412458c17a460da07a1fca028c60d00a2407a18ac3151a364cc697b933115450896a1b8224a2c700a48b1920c86ef0ddc1b58bbca48304549204b359c822cd472844119c8239442088d24a9ff145c521530ba7ca4f42632c5b126163192a7ed30b154153ee371907ea31710ac8c59254a933521c8c75343a6860fbc1f686bb1d614f962ad85550b79144e28985111485463e2d0944b231d3c9624a8f24a2c707d47814a4f9ca638842508e4c944b28945278359145d325e2328c9694af458c52b85b113b90a76782829c8b471bbc37885a2a61716bc2d58aa2a5d319e479a52c78abe4b1a248c4c9098a148c2484f0781da3c1a803c443200d001e16180069fef14247fb40e18896038241cc44310710c2e37c830aa51f179c9475265a9324c2a099c02502653efe2848fbe88771c1421d4e958aaa3a527c4c31d1f11474638493e49abb157c6ae4f43806a3d0a6a2c27724c909e613c91d081a7034c6a2506588a24192185c30b25d1066e1ba819aa09b1c04826492b892624aa9f2c5af27c90fee6928e4107f638e2a42d4850a362952a76d12b290a292a47ec31529d90c7e18f88fc855f) (ReplayFast.packedGroup 6 0x4f0658b8c37183e0d54747535b846e3f72933cbc90bc62f12886d0cf1e313b2e93f8e169d1f31e461b8ef922193a0e933836726b5331e1bb86591a063b2a132d44b04ca0c12661ccc7198539967328e8f0576006a52bc23704ee0a5a520ca5713a229042d68a3e8d1716ac3454e0f9ad6383c24e8e069ce74fb474193f6954f384c70383fd1c15297e4e88aa715622a5c9e08e7314bd4e0e2a983baa21b44346354ecb86ee3bf493f8ecaa6434d2c990537f8bfa433277ccb170bce31e232dc5530cb53bde51e906b14593bd651f8459147915c62b88ef91dee15bc77a4ef98ad215ac77c5359999e36d401f87aca4cf4dfc51647ad9c0e333c3d68e14a4cb11645e14377a4ca0dda8b9cf1922e633ea69ed3b522e6500a278c41329250dde1bb94b485e30bb4178859f2065024e2788092853f421c14f8d5526b11c6669e92668ae715cc38c40fb887a03ec2205341a4c64e0a5eed34101f910de21b8bdca3f328fc2908c92980f11246034f73a3f24f4a61dc5ab1ee520d651e8c3b106a320a9a0d34101f128964178a24a6e73bec94253319562178c55a5257a92e14ba90dc6f128092f7650a850b17b939ce0f290069c4f3bec07c4ced9ce6486a47cce7319da07a447c4dc195ae178c56d4dbf917e178c4614db19c5237246f080071c4d36be6d88dbf1b82001c6d74d2b9c8a38346e6826b035933dea4083a099db39cc90d8994952b0d541b68a94881310247134cc399ee33b42038cc289af43b426b4d1d842e43921bbc3772965344e6898d2b058a3472911d4b712a5486e0f893729f9f493427b498f802a263a753cea712450c061808380827b00bc09e4cb985fa2fe252ac35d1d81294e92b8a82933326647e789e094a332e45298a550a1229428f4c3472376486a895d4ed225652128a6d39d1ad2057a7e7c51715b53a2617d8df09b2b06cc6ca4e3f812e15826c1cd8323e9328671f914c888332842204cb98a2e32e2582cf831d111dce3b993308bf71ba42fd400784d6001a1adc35b1609120e293848289131bfc7e743b582a212221ccc39907693fce37593c8818f18cc0634f8783ea52c21e5c07107950ede1cb83b69b070a047f94d1583a647a264bc4631f0d2f5e1b48bd68bf71bc4a6045f98bf217ec3a7444da446325c2264c1d9a5e06540c98d1492f325e40df435b86ca0d6c1b98c1c826b04dc09a801e9a5f360c73581911a5d3b8610b925c85b30b64706495b92b6057a4dec501137935f6a6985f5283535a66be8d689dbb3b8476e519981422802734ce6902be35fe6bf9198a9172e6c6f8548386ba37c2a35c035027d0b0e6f88e05058637726bed46b1afa0b1c70c546b85920b2c6b5495b981e0c744ad526da4da2ee26b4cdf11c0a0b346b44cb98a4232e2509c6e3213910de2808517142510d621b84350c160f02a34c47112051d2e239874a9207240c7204f7ba8761602489d0e91ef6074c0ed818305c6015c08e49039226240aa33d20d28cd387610c8e1c8cbf086432f4e879d0e1602485c90b1c81519e09c8381022651aaa31d3891d4b04d43fd46578cae3a92a23c35d1c21245648a845908b6245aa16c2531abd506e375867a87a30f4472053fb848201229fbcc790b5a31ea9fad46303714f4611e8048a70748cc9c552bba3460d728aec04f230544b62ca93b4809f411402750a7a7f6035c06d83bc9e7f3b7c8538d5e809f013c02a855325753a2e0d58e8a9973142c65c47698ed23f526c0d46927a1343e076912c9a0f4e0c264486f9a1e126c683435786ae21ba3c0c78117850b066c08ec71b520b047334d5f9abe0a5a70ec2930cbd2e4e5708ad90a32277a3c0c97102be1e045c94b3f8bfe2cfa481cf3f08ba11644814537a2ba14da6c0cd81059a38726c0cd810586364275fcf491d7d49865b490a518f112fe26484bf022e3fc2724c1f9278531be72484951c41282e9318a0b24c11106637845908814fc605580b3003d16061428580a34700bc354920d02260d1a437cbc5175a2f0c8d1886ea7cf1aa47ecd3890222044c9c6435797422eb41ab8a0e9457421c7c991828a1f143c7ec8a2a809f411402a8edf009e0a5a31cc85906ba18e424c53cd8cf219368f18ff102220bd22c0c5810c9a4e929e5d1970be60c929c8d263250a03f40fa923308d128ce77e8e52941704d409b9494869f4f7c1a7463f85323b7c14b86f30de2357c08a863e931f357c14d498ba2ee04f476a811505e90d1617082e3068a1bd242dcc3d19260dbc51f44df93160d4c1b4898e86bb216c50584df06b9216e26f885b141513067a78f9b0981289e5138a32922b245422e8cbe81b3035406c535b86a6288a9a9d35b08d54cf62ff909c8cf719ec26d5177801a45da31dd0ff1eae18ec88f434583be0d1452c532b9daa0bd295fcf7308ed46f64838c9308a231d289ac90708ba324a792c349068e1ba4a514f21a656454a777d13515bd147628e851b13c1125e24b8f2089434fd462a83531855125e77784a1092d3bbe7928eee9457143c51551ab88aa186a4b6c96d12f60d644b74639a3b24e1c1a483470c724afa8b6c5ff1b0d3f66282851d14a13dde0a4884889e7116441f411f823e13ca771c0a101c521c62fe887080873ddc021467b8dde1bcc33d4497892e3b8a46fc8df291517562ea8d58981f2ce45b2831712bd10667ec8cf70832))) (q (q (ReplayFast.packedGroup 6 0x97e1629250836327a442588a6834b28ec521419983c602840cc40958bd21262029d16314cd00e62d78cc0806f00e401b8e8723bd00de01c864f00a603f40d28095006e07d402980390162068c5d292331d9e3c6472b41a5806e014c01c81b101f9025602980fd007200dc05890ea806f014c1d68039006e03f404a802f241a0264a4b812505ee069427f8d6b1e320d7454383571d8638dc4d18c3d1a8e28fa0d2c07b1a0e1aa204ac321241e00bc05d86a90226483404a403780a603f41d68053007201eca4b84b927be3d8401b8139022613e4528920d241e0c8405d80950696295204ac27b069d014e01c83ad06420254132805303ea4f0c242848b272250fc824914b22ee387c0fa854b0e1a4f7c8a4869f034a19bc7ab825f06961c641348b08891712140298095007250240fa9263037d121604a83ad007206d48a481f500a62f721dec0670f4e470a029c265012a07d401c822901ba00bc0768d15014e06c47c0938d027a007c0298493007643ac3d687171639099604a81f501622f7401c80950162498c9428ebf26ba034406683ad064250fc9f583bd04ca08dc1448f832692242438c847f8e2e3c52132c095075a00e40da9148812b00e404a826506ee43ac6818eca84cb0e1404ac039075a01ec9f390df241e498c9428485091608dc144803504063fc48f18117012a11fc13284bf09723b9a25fcff100f64f7c80a84be89170eb401c93e724c60c848f18275069d12161d6803927ce498c03d849321be0c8411480dd1c921c3434f905b27be19c433784b926763d5c1018ff1268a0abc245447f819e51c4242829c87fb11fc4ba81eb176d0eb601c83fd075a46042eb85811f564e922ebc039075a0ff48c08ea2875b0ff401c85d700f60eb49f58035041a493c2aa947f2749175e5198493075a0ff401c822901ba282a130c5d704c1282e11b90eb14160ddc9ac4a3387fa00e49319285146633bc675924e94670e141d6c0391d0e0ff401c8a33046e0a2401a8203075a482c5f6809527490eb650583ac9dcf2944760890906b90eb614491e3012a0c941d693cd04b20d7438c4a3387fa00e4789807b03ea2f7401c8f1300f60c941bd919322ee0ff49f582371dce431c5194f1380720ff493192851d7e09d41018237006a0c94a3393cc9d7f33bc9ae8ceb819604d251dc5210a1228ea5f0cbe10be10ff61fe864f0071328681e82f487fb0ff42f883fd1e9a2f821fecf4d00723afc9c081b3014e07d47e4802f174a040465092331e2204d408b90cf249a08342a991e719d649fc77e90b71e620ff47894ebf807202c475f8277257638427a6c039005e03b407a93e71a2a077c0539442925724ac58c4ebf80723ae60d882812701395e2208b1d1d71363e1bb8e109ad7512c2974039848600e268bc1f901a2119c0804cc7934611644d04b3588aa2cd21a7c34f07012c6658d845916312f865f08580988b1b849874b07987a28fc6428e7b192524ae2298455165912662f38c6688ff07b40f9896e8683135c95541778de20d043b340e9a6222c4201cc03922fa03a42498e57046e08a406e847f02ee1dc478c8b1d26b1122e1ae935888ff03a472b8039006208dc11480ed01ea05dc3b8820d0aae124c06e935906ee029c26492d50bea3afa0bbc0390062080c7b48039016203a42498e57046e08a406e93d326b103a672b8039046e08a40bb9043093203a4245877108fd122e82180e901ba09dc905848a893305dc5d28e57007200c411b822909321dc4106855508fe4b54a3f83f488ff08a41bb847e8933026406e80b104ee14c490591d906ba3f1c6b59359094e386223fcd171b1e3d044958d6a82ef395c01c8031046e08a4905847f188a08342ab8cc71e9a03a4a2d817702f6123c24c8b071a2d3d361bb93a11a2f03749ac4cc7806208342ab8555198e03a47a6817702fa05ec2478499160e2a9a663c37727d931169058237045203740588277091718e49e3935888ff482c01c80f501da395c018823705ee49041068d170aa6155c9c68c4508ce479c23f80a728b617d476a848b064a3cf46d093df0696500c9e0447f85ee14c405d8377198e1d4c8278321202611fa622c0311a2e4e341068557241603d407685330a56062c05385f51daa402479e944b1b422c1c6818c44a483482c076843d016209dc52b853123b20d7482792609caf490472b8039174a491c1408dad01a2514478c844124fe3912920ce570072491c26480391cae3f8c2ab8555248e0a0401880f501da0e146d6837f014e17d480491511f5a4e8a72bc03905024ada23fc717278100e623f8e57007250aa8f8ca511c99395e9fb847fa87611fa365c6cb0d9a397267bce550d92395a1a1d0f306861bd2484c34b0dde4f7c8f8447f81ba08a49e48493046e11fc9ac890914160dda484c2890742407c2d0447f88fe0a0c2f8447fa792498c23f81f510d22f723f8c0210fe11c4e1cb80410e2511fea1d847e8b4715bc2b48e5a88ff4f249429263046e33dc0fc80f9070a0e0406580cd0406080413a801f248211fc48493452682168aa02d345070933de9e48cf709914f2690593f727910d3e1a78324a7ef16042f852619a0649829f6d12b1d814f4ea018d30a4c330dc8df9261147128ce0fc928526821c5c51946818ba651fa269c4d30b3a18d434053c9a4163a8a940d2810b69) (ReplayFast.packedGroup 6 0x6b60d581b3005e3a944718d5e80e702ac0d581a3036600bc8b7906901661eaa02bc02f22e209dc82282850366068c0558f6b249a39d40288277213e2e6c02b8073048a4a9414c405780a209dc84f8b9b1ed606cc8228057048e1a5c027935319f625fa02bc05104ee427c4c28b9b1ed606ac01782811e9e035c8b89045050a43f410d8ea50ff641a4a128295284e1c34a47846d105609bc78a8ec2800f37147018ddd1be637ec24d800680a340dc13b8285050251042ab80511eae4e240d9871f06460bec36382c323ba2eaa028cfe1050a014402b8315035a00bc9c481b3034606ac0558ea520d245bc3d541ad80ae0c5402882d52882159c7f08f27009240dc13b82850502026492e88050f8233347028e031c0236cc9de8df30d92471401187590f4646549d4405780a23c9c81b86a480a30144a318051065219d47f08049050200bc32681b3035602ac4718875026a3a2c76a932b00ae3d0c23880d9160a0fda028c3290cea51042ab85550aa63f8481b8277050a0a04133802f17da01ec09e916f2422464c4c581b3034606ac00b81110fea41147e786c100a21c3424b844d08da06b2164c2c305760b2473347c1999e37c470a8e1904621a1456e8aa311823d0438490ad1e6629c48228abc81af47a406b827e8f5f091c8ae87168f5739d473b842f24991b1e67f8e711cd61b1c7374575845e3dd48e2429384a60a4c37982011e69128e99582f5015e4a120e9c1d303b605eca3543618dda1bcc2ba41b9819e1212048d22b012206e21adcd75094639321aac35b06c22ef457e835517550d86584836106da2e7a39bcde11ada0b1471445018a02142456d473389fe01a4568471f82f618ec1a34327806e0c9a312c03706510d169be82b7068a4a3486b4345a1e60d121fcc3f90c4900260af8af700122bca312ce9114ea34d22fcc1e1231116b654a8a5a899711f4291915084ff09fc805449f8b7e342a112cfef254a089223dc4a70e6d109e03d80b10c1a0a221f2c23b22e90f8e121898687c3090401b43b7876e0dd41b78a76876f27341b489ce875f1d8c3c58378873341b471d4309816203f214fd177202108b64ad8c0f06220c3c4b3416b936e05aca7094e282d7057c18e8bb08213399475d40b381660eba033c29f1ef900264a281ed0e0614d434188431082132c332814b15f2425c22c929d045a2eec184925923fe20943eb858b0ad6127c31283cf008216b401081090f721f34213871f0e66200c0338f95277214641cc91c9076e1ebc3d580090f8205ac23d83e521050e6623988410bfa113c8b083dd15d242d457a83e307c20e62213c1090042162c38887bf0bf21d3c8e4847b07c2031421346d9806e1b6419449e3830e4ac415581de939705e4024491d92ae37f21a2c3451e7924267cd91512211229e86d90c690cf118c32448398f2e0e320acd43702b1160e0d985828f970ea481f943e8eff190435241b183622472336cc3b1c75182e1ef9064897311c472041b1836212e225fc319072106c633689e30c1627c40a589e90362229c25f89eb00c2444439e872b0efd1eb60a591108eff115c3cd44e383d6199418e91b0836327dc4f581b10c1627c40a589e524ee0c3c42442a7818217fc64b41b18cda278c30589f1029606c44fb84e313f216ac38082a713da119ca2283b110ce0c744f442a7a5a211243e482a689c727dc386905b13d24b144fd852313da178c41c89f2866b119ca224175863a1c0433285ff018207a40a59355222e1e4c3cb878f0e761f1c0e8875102ce44fc04184e302160cd402d805d02e919b64f484bf0c1627c44f5866d114e27a40a591110e761e4c71d89f68cdb27a40f5860b13e227dc33689cb063211dc3c9873b13d61cfe0a591da8cdb27a40f5860b13e2052c0d89471042e27ac10789e71d3a19b48a0877f0f961cfc944816713da016468b47a78df6178ca09460b93d6182c4fc87ad114e27dca3789ed13d207ac3d382f7294a3a723d6c06113ee118c4f487090f5a278c2ff80c10d12451c10782f724ba3a723d6c60b13f227a406e80610f5a4ae403c8cd68f5b27dc384911d13cd182e30589ea8f4f27ec34fc5fd0886417a305c60b13ee16ac4f4866f863a4afa324c1e900c21c1418e9417228d06c64fb81b113f227ac2d586490bee24744f481eb063a2152324c60b13d506c64f581b10c1711544fb44e78186206c2148724836327ac27389ef036240fc2ebc3a51c41139e0d885a513ee19bc4fa86ed0bae4b1482d84e713d9175e2eb947505ee06c42d2891d13ee17dc45381e910aa27a22ebc1b10b22169448e89f70cde27d437685f70c82194430389e513f627b437d86490c3e416c40088a713d21e641878e84836327dc33789f513d61bb437985d70c0e06c44f645d78f4e182c4f689f70cde27d44f586ed0de606c6353869f05ee19042eb89fb0c92416c0d846498a4619244f945d78bae24723d3c91d0dda1bcc34f86510bad19be29a84b91239139e29189fb09ce27ca2ebd2770a9701ec6ba44b993ea12e44f4883f097f0c3c4f244b988b227da24cc06f0091122e02480fc890b0124080444785de18cc2b243ad8b8e093a1abd367050d0b9622382e506060d5c6048bfa86af111c181939f180e2ffa1a7cb9b1d31071e0e39470811701c47888eab01165222132c52308fa3e842a386ef25bd)) (q (ReplayFast.packedGroup 6 0x4b243f680210ede36a40018d66807b487401e40c586a2026415492471e322cec5df8ba11c96092c3b5876504e100f6082803c810b075c0ed919d286500f6091803d19ba336c66a8cd319be332c66485a30b8e0e5c8d281ff217900f601e8e431c8a38ac6fc8de51c8e37646e685a30b8e0e5c85e818e807b021478c8571007a04c40628d6d081635ea098ce5d081638a2062c0210262129c062815b1bb904c66f98e1b0d0a0ef2062c4a7018a056c701403d9cb635e46ea8ded007a3892042cd59095a04c471e8d791c6237540428021079a07f43894131896618546f791e11c0639746bd8e33094a04c2259c4b30a724f5a259ce5d1af638cc2b584b28a730f5c2d1913300021fb40ae87111ae246846b7426b84ce03b413585391c19155e11d8fba8a73385c3b8840b1c0d09ae13384df26b6033c8db826b0a234d6c0188f1101d6033c07681dd03ae076c7ee87710f4a08ec78c855328663a04a3282a906a909ae701826b1b89137e13380311ff6136e0758fdd0f4a15ec1e9c3e1048d0e561338bee85771cac3ee9406851b2fa475a424d849a4af4753425f8d4616ea01fc03f004615b42c683d5250108c638494ba832b032c7558048831f1a1411891c282b7057415d4133831e364c68c81951b55041ea208288807b129c1ca86270042041c0ff8133204a11ec40384db02b61e7437c876f007a0a9412f816d09bd03161e980258ade189c01084db08f6201c36286c30f3a00943cf4081806209dc89b4025826640940f0876f04be05b41528627020e07fc2538025072a031419d85c70e9e00f426f8589253d00f601e80810e1d03163338149020e07fc01283950f0e1e243c2877d101e07443f39139258603142c486130b8a0a34302418f8a22064c0c78d628a2335040c88ec889fb3bbc55a44df8e62205c961426d84da4d6226dc573108d12fe72d86271bd90ef61e780410779121606881f9090912ce01092c8852317fc148449ba1f237c224bc239009112567ec8f36891f44bc8984481837240ca23fc1eb097d019e06d806684c309845e342958a220a5206ac0d52815060e0c18982889b23e4201c53519d90fde91493ca87e70d4431c43e58de63fca063c577018d0d4e0178e8a85c7475441e42e183ea214a15dc2cb1521010e0219200856f07e429193f8855b05e493142998e1a1a9c68d940e852b07b429c424d83c2078c0f28890842b00dc19141fba4fa40fc2c041d3876e2a94544836713c1070e60e8d2f1a72063c6c541ab8b9618420d1c0cf1e1104f626d84d90b3a0efa06ccfdb09d2157c047848f1dfe046a06bc57b07c902de1458a2a805b161c01640b38082461c1dc4047808e148428a8a3c808f53fc647404589be25b2013c02722fe011402392d480af4b2c3658cf6800f001c01780b7011a45f43b8843280a3377c70c82bf1be100ee28a89bc800f01441018277050200bc04c80070c9e090401d80d700f62fb409e916f035602cc02b8f81017e500c06c8c1f18de393206cc0d918de240463c8bc1186e11741a990a881b3384c6f5832d1ba5035e6ca803b850a00ec72840738f3a3d943cf403b800e193c727839f00a2001c120864f040609dc140803b271200bc0558e8b0e3e4e3c78a403b848208dc3278203045209dc1428281005e0b5419092bb036606ac05588e3026a3a2c78b80d9007601cc0fd858d042a070c7b68cd919a6104c06b81a280e73b542498dbd03a601cc9e58dae83a7157c24083f1080636da0e1c28104ee4aec055802f1d160b542b484930c9e07ec2c691c50eb23db43d187d5034601cc311863d1c5a035c2a885c71b95068e2498277050a00bc0d981a301563b549958ca10dd61bcc92693ef096636c206bc397076209dc01785690c9e0a048f180730c4615442e38dd080e70b8417192051226486c88f4007a71201cc0e180ab01ae001c13b8281005e02640e99207052a093459b8ba711b235845d5424d849a477214acbbd16722ee446d896f03d22862126c35912f60c74181815f173a3b54a3241d38386035c13b8281049901ce14080510406035c01781c31ed602ac0d581a3036609dc03981d311c63a2c00b8f03276a3c52039c02f22e23dac0d9828517da01cc6c182bb094237ac6f084951bcd093600b81d31b05070e06b8f6b03660a141408e171c26104c70340d7800e0a14140809901ae37c470b8e190386377c15f93890366384c36688e517d62ef45a2845d0e1242b20e1c051040609dc140802f28ae070c08a8051005e43fc15b82ad0156483a06bc02f01ae2fb406b81d3822a014401781d321fe0adc1ae80ab0559074e028820304ee0a0401781c3a3c6068c055863b1d4a43a497440d784ee0a0406b80172345035e140828504ee035c24982c91bfd035e14082c901ae06b65d18bb106b22f6206bc05104060d740d980b3149d015e0e98346800f0a0413b8007035a4e22003c277208a0a2c028820304520a04133802f000e18fc74a8edf0532357c3a986310386157400a8113052a0fcc02b8dc71c1636d4126875f1eda084c70494d326d9015e003827700a2080c0178f3f06ba09dc01780510406015c31f400780a209dc84f904504060a14140802f047608e45f6807b027a45bc90880d70366068c0598111249a2a9c1fb8b9b0cb2001c70243f7a08a11fc881901c852b1adc27e886509f1) (ReplayFast.packedGroup 6 0x416412092a4894f0c1c2538217064a12b60b58dfc894f0c1c25394710de600342568324894f0c1c067829702d6129a08ec06f00e20472256c20304020f8488c932a894f09d46f844a5981626ca183c30702ca128e59e836916f50c1e0b2896103d62ddc83787970fbe0c1c5ba903116f50c1e0b2896103d62ddc83787950fd60c1c5728b6908aa128c60085fd16e2119c9bd907b1c19128e5bb85e316f50c1e25184a5060e2dd40b2896103d62ddc3869007258a2dc2183cb77060e0592252c16506ca2cf2251cb7916ee2da42d5896102ca19bc5b483df88aa2dda1e0c5e723550ece1878dfc86e31bec414402fa0d200a401780f885872f547a38cb083f7416401b85be82cb2d6c0b281fb00f648c46298bb10cb231543238da883f705940fd8b0d18a605ac0678c5117624d740249059186e0b0c2d5865918aa191c74d41fb84ce314c6288bb10cb2315432385e51d5105965d88165161a07ec517807b24620dc41c28d9083f705945868c51176207ec627870d186e315422a837328de310c2fe8fd3094507ee0b28b0d176231443838993186e117c94d87db0eb607ec54c85af00ca0c4c11a41fb98a230dc22f89930e0e14d40fa80cf03f60ecc02c92a9249e183c8729045247202b410d821904f2179c76c83c1219e20521d9d259252a312c95c8bf083f730dc4c982f705fa2fc495c8d1d1d9a312c1d98c4282cb033c6288bb1132607ec627870707be10f461b929b0fb21fa40b28a2f01624d740fa90d900b2012403780711396305c834901b03be315425084ff02861acc9788fed059640ba0b2c99318a21c1c94d87db0e764a2c5f8816515320c84149416580ca0c4c0b243df98a2033c7fe807b2462313c61b845f1b3d07ee0fd9496847b033c02a804f28e220c412889311b4507ee38681f90a8e119c06784ff047a18340fd8279053508f661b870d18a2315408486fb07be013c93a8767047a416481f8814847b3cb42d78a99238e08f495243df988609241288f83182e3c3c3d983df145e128e8288c4c89031794825443785223ecc118442788ca41aa1fdd11508fa4f121fac05f13210ef6287852d1d823ba46848f01079234c21c1c1e921a90df642e82690361082ea37820a85e307ac51042d99c2e348420b8e06859317045a18a6884d728944178a96801b003413542c3819e09049ae42a9863a4dc2152c289040617aa00dc0cf00350a4e84f8217052651c213fc6a70b7247f2138d405051109ae00c942c84af197c7ac424b8ce64452115c00f055253ba105c321294907fe921900d048d075e2158844831f27f459c417f86ba02141bb415d845201249d8415b845608740904131a0b203f200dc25105361bc400d4123862e43ea090c25904ae4ba208ac1e920a64442084cc550bc63142062c9110bc6243a042c251068e076c13f403d8b1a15d200dc25101a60d340bf8201003e08646af40098d364d82001c0eb0f42000c01b904080071e84140801b00623c4406781d703b652449238fe309b6154ca198003019e076c0eb87a10502136c7f185532866491c8db801b00623c4400080cd01da077401e81210fea51947cc86eb0dde00241be93d4807b49241548da115e2131c0db838280373ae400d8001007a02140188f11022a033c07681db236e0d1c06290ef09b62ba457c91dd05b214447a040c580623c4408a81db019e46dc1a3801b000200f404280d101da032c058807b018a525c82b86eb06ba53bca4540c5822a46dc5e684931a5502160188f11022e045406880ed0196075c0ed91ed0f4202c413b807b097615149268fcf086e2f34084401b807a00c47888117022a000406880cf01da032c0eb81db236e02148f687a122f202c42a2924d1f9e10dc5e6801b1c2502160188f11022a03ac07680cb03ae031201ec0311e22045407580ed0196075c01e8085018b00dc102820b0aa6120419186250cea128a042c031007a0f8c06791b71e22045406680eb01da037491291ed206e1e8405891e9045201ec7b584931e323a0c9ac403d80623c4408a803d018a021426d40c5819e46dc0188f11022e034407680cb03b647b43d08427097a12ec92683f4807b033c8db80311e22045406680eb01da032c0ee81d703b6469c01e91ed0f42109c25e80b123d23c647418e10807b00f4042c28100a30b24028403da34e1dc43d28f190aa650cca328fc11d020b0a000c0cf04ce00c478884df26b6155c13587a1010a000492383fb000703ac0768f1903ba000ca328e811c45000e154837e8003033c068826700623c4426f808526b60004a30901c800303b406780d101d6099c0188f1109be09ac042855726b6083c06581dd03ae03141788fc10452077406e80ed019e0344075826700623c4426f826b010a4d6c1078557018a519416a87a106a2076c000803d0006336c2c58cd2807b390c2c58e2a800703740018e5b1af238c46f68021054a0f3402087228007162c7198df51c6a35bc30a815d0d0a2712000c55726b600f42e1800103fe15346f18ded1bca000c66540018262000466e8cd519a6337c66585a3234a0e5c85e4001800239147158df91c8e35cc2d181228263396472d84bf1af238c46f685a3054a0e5c3a640018002168c2b58e5c80030f5c0018e331bea35bc30a815d0001000e0018e031cba35ec091c15d0d0a1fc2001c6152266))))) (q (q (q (ReplayFast.packedGroup 6 0x269c18c8c4084833d2c78b8efa835b12840d6423f86aa2a9a11acc9921ee32aa10dce3b264a48b2109c1ef211d0836374924a82ef146c9b7411d92c204745ad830f1679047608e8b5a82d71904a1f411d811623344b081e9023a128c1c487970f221cb43f4816b0e1a2da403083df01c602840bb8a04834311cc2724177a0a22dec5b98fbf16ed05ae5ba808b119a128c2138b7682cb088c0ae41519ffe451a08ecb7916ee2d6c04588cd16f607bc2f192e31679041667c91d48117059408e808b12c22ddc18c84770f261d6c0b58b688203054477d40bd87ba1882045c105019e022c024935d023a059408080bd1a2e392421e809902ee26d45268cb303422f520bbc85902ee26e42f182b082ef1c2442c831908fe1e543f5820d02ee084c2908c9a842717f48e891bf2199083651c91d1148905de0f587091a8e2f6434f8bca8203059408280cf011601249ae807b023a14cca76810102ee35dc0e3c9b317a6292a080c9b5149a32cc6568bd50632217c37f8d47087a04020bbd4ed02ca05dc4dc892706de21b20bbc11d02ca0c6479d411d820a022c0b28a6d158624e4067870900924d744ea811d1582392404c8ac70a42351c53e411d819e01249ae811d13aa24e40f58ac30e12116428b853b0fc61e641c6830f14f904764ea836714f904160458165020a04740bb81c706ca29f20e3cac1127207ac561870920de1e5c3ef84590a7905de0b2808b023a24e40f58ac30e1204140fc8aa902ee1e443ca87e90fd62b1c1b681c708aa179494c922f1ce61b8c38694150da9071e561843d08ce48bc2fe8ab682ef122456341018132122a000c001020104760b2811d02ee26d46568c790632114c41f417782ca04740e38177061a0c644b941c783e607ac4d94177823a04140b293a70f2a1fac0bb89b3133e117c2f392ee82ef059408e817709e631da0bbc165274e1e4c3ad816b80ca16bc11a411d820a0594045811d12c22ddc5b481eb063201249d38d170f2a2dc43f591d0823b04746998319136a267c0b581770f2a1faca3781c682ef12244dc416b863226d4699870d070e079449389b9225e115497787f90fd23efc82889b0823b04740b5817703d6071c4008799071626e20bbc709274e1e543f58177274e1e543f585af0781071e4cf91d1135105de63585fd1df2110c30e416b936a31e40f581770f261cec0b5873f194d05ae08e816b136a07ac0bb87930e7631e403282f121da30320b5c0cf02d505de2448cb282d701540fc8bf30646055c8638f9329ca077a08ec46703f206e2082c16501162c8c530894f0e1211fc3cb87950fbe1fac58b91d10b5e420458f8b2128de2c94048c4550cdd022e0b283070482022c0828091023a37f4067816b02ee51c414b86f30b0a369488c8325250a0bd20bbc23f260a500a0b5c69b2416500a08ec1050122190463c899f162e11dc3c987910efa1fa408e8bfd029205ac192869b17820d940bb820f05ba1b844358c7c82ef033c11480dd23ea1dc49428dad26b105ae04880cf18f2267c23b87930efa04745fe8149239e2c5c0bb8c790ece09e40b54177962e31e4376857d02d74ad4701411d962e34745e083651d1d04168b48dfd0123480c8fa93c305ee3664156408b84820c1c0b2811d01160244098810505ee05ac0bb4105820a439422083e11bf1041611c80fc812305941838241020a0a94048811d0116071c10b8037042601541068df9199a37d41e693b6841b0b941064213a08a09e41568f7f20c2158a0e3c0cf01020a5a082c165060e0904045811d0122033c114806f00e203c409f823921ca20c4865875308823cbc1958eab1b72391c6f28e2b1ae60414162947d0eaa084a045c11d01220a9405e808b038e4f44a5f408b8122047417b80bd00e241640679489237251ec0458fb5213e0bfa08ec091054a10f410d846704b6097433e811d0bce0ac40f58303200e3012158c92726fe26a2156c4a713020be44b9425d85ee05aa12dc21b08ce0a940678dfd006e416480192d325823a3a10dc2a5043600dc9e88a8a843737f421e820d02d7085ca3c816a841b41ac252411d96020c0c4a74091812204741bf41778d4a0bfa048c11d03ea033c017817728e20a5c304809082ef07d4067802f023a0a9410b8219056205dc106924f006e0b848678d7f214e25cc5e084a7275908360fa817901e64fd20bbc1f5019e085c158821b005e49ac800900320b24f4492a83c71afe2f0208ec1f5054a033c0bd811d042e08640bb80d3005e3fe4813801f26fa3d148af86ef041a08e4935420d81e600dc1c986a31cd105de08e821903ea033c106924f014e06dc0bb82e1299217c48eb811b04ba30fc1f880370432085ca1d90a7072639d438b897e841b08e408ec1f5019e51c414b86f30dda096c10682ad20b2047494886a109590ab6927803704c50836067829704b651c4378817b03ea0d2c9be8eab249e00dc056923f04190a96152836506da2f62152cb2706d22bc2120c30704820d4400d8363019e07d440f80b1055a4fd2120c30704820a9411c881e894f0c3c1818b94854b090411c83070482086410b839300f60c1c1208217094e482c10182370d4a0a94040917d1fc61ebc8df8ec4854b033c1018f090c6618bc2af8201250a498ca6694051c3a0a92120c4a7060e0904067829721ca09dc8aa4241a8e2) (q (ReplayFast.packedGroup 6 0x48dc6c880f7025209745778eb681ef25544a8894c81df00bc0de85f1070a09a41bb836126f6012482c807101de06548bd83cb2912364436e837d0562148c32b93d907d503be01783850be2416400c80f7037e0834077852300f6074207bc02f037a17c41c2826903620ddc0fc945101de365c6c88133038603dc15e825c841b06f49bd83ed0be200bc1c28269037e03bc92b895707f106fe017838506ee0d840de937b03f24164024807103be4c7c3b88656805f06f49bd804920b207e42f8806f00e205e421c80ef29a206fc1bf820d005e400c24882e50a7e0acc1e5809723ae3fbc1a742b385620acc03b82eb068108360fc81bd009205e421c80ef037e0dfc9bd85f100de01c42948869041a0f2c159833f05aa4abc7b08d2285ab17c4024807107d64f6469142b386fe52a492541bfa7ea14a40df420d8a5244020dec04903f201bc07980eb056606f429494c90a9204dc9be820c837b03cc159949703f24164024807106ee0e149c080bb280202240de83610ee20f1c9c584d523ce40ac26242b381d603cc82c85f1005e09941c281d084cb03cc21c41d186ee364476193fc832318946fe40f781de03cc07b937d1cc2064469641739e0a0a6a08cc35d1d6503868cb83ea813f148c132400d97723b845ed821712ee07ac0a58119142e05cc470809f15f24394006909f179e092412880c3174e28a40b6833b03a21b6c41c409f8232285c4bb8ee117b62ee410b82d504520dac04f815f24da19942718d8d183234dc2b585b31b85027e08c8a1702e6238404f89771dc22f6c33a80e1217508fe972931481c3183c5e780e1178905ce08c8a171772085c369909f05261bcc57c82ef06d647cc708411992ee3b845ed8bb9042e046406786d3052643043798af917d649ec67a8f8706da4a1402c90592406306490f411992ee3b845ed8bb911c205cc57c8119178a052c0308e8d06da2faa08cc17315f223847708bdb12ee052c5dc81eb042e49b40af8beb0cea00742b086ff091204643cb8bc50fbe01848a1823f17c62f3c386860f1aaa50dc1a186bf246905ce0068bb912ee07ac7708bdb0526427c5f588e104a22e9c1ac8fcb0f261cec3d68bc4801b238468e8bcf01862ee40f7909f04a22e9c7708bdb0492085c006833717d60d6493682b302be05cc33a801d17be42ec40486f1290e472a19bc8e11a3a2f3c0618bb903de427c1288ba71dc22f6c1248217142e28a40b682b392ee49b40a5815f03a200743c4833683830acc0e044ad8e0a1bfc66044a7870a363a252d10f1161128e22b8455122d0f0628083c115a9103648a80c50bc61032250d49b15b6146c56041a58942142c0d244a194763222248c1f5203512369ab814f829e4dca222c851135a111444f44318b5a496c52d43fb935e31246528d8d19390fc67668f16867705b40e8878906750f7e4bb85e312f50ef64a185e3127d0e1e8768f9309da4e1c33b8d85294d0b8696382e086c317c4765435584ba3942183c2f9128d09f6a4e8943063a2a9209bc1f511c653240e0813712f1097e0a581e900c208fa120c6b91fdd08fe22584e6847b16fc72c42199a2e291a0d5c48d24ba3e6a0aac04919b5001682e80d702aa040400280098c0e11a2002c6f10dda4d842bb81010b221bcc32885650c620014017800907e24732017c07b03ea00ba002c0d1019e0012004c59120b21bc49b085770aca18cc0d58101043240a40768da500124d74925902d047d00262c8905926c215dc2b28631020206ac10c902909ea19446d2850f00123f9c52a4009a6c2416437886ed070e16442bb81010356002410c865104c6204c9da83068433159431886330ca21bb43789263250a4f7427c867b06aa0ef41c2838103063fac13e91c10fc106ae08081ab001215e4234860707f506ae82c857926be1bb437983de820341640fc8361035607e423386ed048210c4058810100aa0554990823d0a8d05562c886ed0de6416401b923f04bd04060d58431015202bc076824103f2119c3799059020251d42df945326264d34857923f051608642488f8102a904060d5843101da119c058824103f2416401b81fb23ca4c84080828b09223e04354449183f212840458f4909211286249918a886309040fc84670dda1bcc82c93c326424d341efc0370d4509060d581f908ce164437886ed20b215dc004838726c2151c1ef8241250a035c9518430848303b41208431a76a109e4bf8dfc82ab3bec07c82011e210406035928502aa04021efc6ed077e0eec6d18015095e13b4a464361a6be15e41ef869b006d06ae1b084670b2241640d58f71266a10ca0d5c1f908ce1bb437980f91a4a033c34081ab1c72101c72843fb8b221bb4379935f04fe40fa1f8c42d08d10f7e9fc922728e90f0628a8ace872729e455a8369152d0c1e1838e4c871b1c14109435b86b638821c5ce9525d10e267d682fe870f15dc92185bc86ab10c41dd434b865639142048e5486573b6c2058fbc80e71634039430d861e20fa183c307191e28f428f8c76860f144ca568c7c85ff0a9441b42f59e2a005c69842e1a33634142bb91a905c21592132c2650dd61ba41fd42b18856012c15842e58a4a05f40fb81ba85c317347c8402781e6009a16ec70d21550ac6234940d0a7e1662152c4f11ef23bb214bc061070643240b0425da51e2be42f48bea84b7) (ReplayFast.packedGroup 6 0x1e4c3e385ab159630641e79152869f107c55641bda296058c0de893b153a1ddc54041bda296058c04f817d087206f41e68935062a24fc22a834e879b1be4154831d079a1e4c3ca8aab1596203c3f584550bc644f20dec439152e2a8422a8163062a06f453b443986a2515463043cd8cca07ac18e8f8924260f26092835128b5064e4cc8449079a064c284852113b2277448d89cf056e178c0f5816325c627320c9c99908920f344f08adf12862a94285870903c22b541e482b702c6199413e84fd2426064c8b543cd8892266421c89e10a120f344ec443988921484285843915a9112628e89d50a422b1a21cc99908720f364e7891b079a0c3c4e643cd914a13841e689dd08ee1e4c39d87ad13a110e64cc85211512250c55284e107920c3c0a58aa511862ad408a8ade883f16ac568441b84d6127a1e6c9d7013e27621e4cad5013e2b320e5d0e10f9e421205ec371017a4a9c3cb87b70e8e1e4c3e3873b03ca10e40b6816f039614841b78c91197630c44e292eb19620f2480c8cbc8793148c265862122a232d41ee8473211a13341e683c9083502f629085e31eba1ab475081e5254e1e5c3ef945f0f6e1d1c21c816d02de0dbc05e8455079502f60cf89a5190e30946468d4725d6201c63d841f0a4602f201cc039192910e629092a706de2bea20cc4dd06290eae20c83aa86b3306c1ac43f9800e0fa605881c2878f21bc67843ab998a33cc688435997720d645d3436786ce0d940d8433f867e3f721cbc6bd25590cce1ba8332807f08bc01f42938d7a0a4a1b8c709095908ae00c822a855307ac15443558e1211fa059c397016505660ac86f486a7128c89a42e38e1a0b8a106c4590a2a114c64941dd83aa077452c416395462b841068aa3128207ac57083ab15ba058c19ac5e30795058e551837115b2058c4a081eb15ba1c241c787950fd61e443f48ae1078e2acc1d585e30a363efc9df861b158a2b4c2fb85fd06aa387ca2d8abd1182029c1a98334878f0eac5518add06a20f1c5628ae1128207ac1f0c5e30a360f2ea7d93be878f0d4455983ab15462b74384837115b22b844a081eb071e1e543f583c70bc64efc30d85fd06aa2af423388c0878f0dc456c912502c50eae56e837115b210f45598463089223042428abc86e30dc45708aa312821dcc89d437d8a2a4daa1b8c45915b9058e5708aa313be2b74559894102c61154870879506c31fac2f1861a837314842f1837c82c72b8455189df0dfe06e45c981630b6106e65518ae106c2230456e8ab306de07e422a85e3214a29c41b8846703710df6a7d90cc86e30d844608ab315ba11541b785e3214a29c406785210dfe01248aa80991a8e16c21b0cb4315b90d56417834309fa4bdc23180610736073c08a4343868624fa1a7c1bd125d0d0e4a085ab12690d06252943114f10cfe14091b523b10cee33187508003000407e4337a8060eac9d94311a5423c0a186c4630cd90bbe23187950fd61e3c78687970e5a1c242ff900522ae41f43cd42eb8f9e438216ad2f713920c444bd42cf8bc60dc2163c8e908be23aa15ec30317390a8e237890a83031c3498c41339dca4dd43c0813303010a761878b14852709641a4401b85260af400d429393a20a74163815d244a0a8c0188292858f1a6c2df42a386a216147f0944121f21604431429d9a623844067827505360ca482e927c852701242458e49087a3bda00dca2d003609d411b927480370a4c51f8d9b26f21e4c3bc80cf0036288c1f08203046e295c0df8641053a283c74a9285059e18cc15185f3143d0af61a8801b21f10a4e49282f706060a4c50f42b3891a1582158c6751e690a3e0a58848804b0b140124269806e2312132c4ff229108361b4815e83a31bfca27806883873f748fa83e0837f01240379220837b178c37d8647037e49bc30b86e1037906fe32386e50dc6203434341bd9fa21b420cac6470d1506064c68c2725f63092099c5350e8a1f9207bd453206903be4518065120d025e67d80718af63d4201dc61b10423b8a017c07b2725004607785f100220254728401181de206401785f101ee004470192710206114c9414011830217c440c80ef01ee04cc1bf8049005e01bc038803b04ba025c21e8441166a0344008897e812f025c18183fd00923914234906b172e2f8c68e8179967e4efa04bc97512f625c428a94bc807701240bc8071061e0be48978195087a11a407994d1037a347476a803b138626fc4b185ff0fde4efc7e987f7039226ec786828f07d2092404b403b9a9e13fc01d83e90c4106f646b90b913110656897804900de01c47228441198e0344008845311ad060607b80ef103217c41c281339be2385c897830f04b903de07783650be20d52077c819005e17c449580f7026606041aa8049061a07b458892cf0fb21fa43839059162a530c2f180ef05fa2bfc33a81950efe1b5a0cac059058e40bc0a1937681df03bc7484181928a2524911895906d2403a099c819005e17c457b8b0f12a60c3c59687091256012402c9215036205e4597810306d23a4485f814329a103de40c891c81df016486886df028604a4a688179036100be40c802f01de4dec2f88771265d03be132802f009201c489b802f26f63e0c1c283770be21dc438c402f809207e42f8806f00e206f49bd802f06ee0e1413481b101de07640ed8ddb0302))) (q (q (ReplayFast.packedGroup 6 0x440a041c5e51b4d010e38482d10606020c3ca93f3029607bc0608743065e010a041c0c10e121174395876d0fd60e0c3cd829122ca0a1c2f0803c80870b4418782d701061f14394804281070b44384873b0f8e010c395872d0f2a1ffc0c693f2808707bc060814b061e0b5c38e80831e1a0a443dc81fd0606117438488730bfe028c1c190dd0f36027402d82eb22261d643ab8761049e3f942a790650e36010c08584cc85d719ac2c784d0831b07bc060814b05a20c3c16b871d01063c34148830308ba1c242ff80a322ca42cc14383ad0ec61d7c3c58f6d06f247140c6816085af07bc2ff87090182028c22e87250f1e1fdc86e93f322ca42cc05083af1dd50b4622e80c10e1221cc2ff81ef1c76361c88b8213228e21543c9878f0bc201843be8f0d0522163401e85b521c61fb416b875c82eb35440ba42cf861e4a1a154d0450239094e228881a837b1614a2041b592fe37c20a6cf9b10124974a7b410d95be2a145fa8aa115be24fc0de8ac304a62a3c0a48a8505fa47ec56b810d117e07a4096830b02c6442c19189dd1b12452427f81b50299094e56f81bd15862a14325893f025a043445f81e905522a8437f9123061e1e4c3bc82d10542094c0b1832926523e645654253821a22fc49f8adf150a2a8488589dd04a61c3449f8adf150a2a8489187910fd20aa40de8ac30c964524828873285532b7c5fa8a8484a72b7c0de8ac3150a24fc56b82950fc61e648918aa0829b2b7c49f81bd1586043445f81e91f961e5c3ef829515ae1e443f487930f8e39ac2928ad100d2190416e814d159506f6550810d037a33f456b8adf04a624fa0dec2a9037a2772154cadf150a043445f8aa1221624fa086c10d154109a60fa81db0196033409a81ba821b09a4086816284d32b7c49f831d150a0da489187930f22203c3f4802125f10436134810d1bf909a6959893e84a73e9c542410d84a62b2c13481f928de4fe455d82a922960adc4ee8adf021a2b42154cab115861f2c2eb426985ee09a2129c2f7127e052c12987930e763ad4542877b025a2b0c8a5826995ae3dcc41f4253927e07ac1c886ff15bd087e0f58f21235d002e0058013043e3cd2125c5fd0e0e113a11fc23f08c2118c4df423f913e117c44e4193a13e094c1c541238bfe4efa074c0e916522554091818b03262c4457c83671f3d064e0c9895526462c42086c2eb0219064e5918193047e2cc44aa80e916522c6c6c68b10847f048c599852112aa078411f864115f20dd412582b716560744588424b82462554462910b162108fe599823f12aa048c0f080e91652423439d879321c22c4211fc95500b208fc5328b1b00c209a46fe423f849625520c9c2cf1659048e5888b1312aa048c59881b101d22ca40a58b330dfe064c596914b16464b6414641938a2a064a091c1b101d22ca44aa814b02462cb459986f9162207ac6a184e3063a46bc1468b230c821e4c09285290f8e1dd4261412396661c0c4aa80e916521d243ed880f02462be20d0c521208d03a64aa80e905522cb2074c0e916660684294809f1656142472641a196222ccc591927301d22ccc37f81eb071e1e4c3c8880f0fd2068411f8b310e1a4144595925300d1092e0328b1a847f0c7462292188343146c59940e9836207845998b1101d206845818303047e4c6c591423f84962cb411f83c0849714640c9423fa1c21e5c3c68e7b0a1a41d4203908483432ccc0d88b1121c21e5c3c68157079a2cc411f824b034108fe0748385047d0f3659981b1162243843cb87df10220c749968b2d1646027c7c9874b16550f0604f8b2a83433e4c0d08b2a869f073c7e643118a1201a2167c95505532be4588830f03261454599419395f234fc80c409183c602841674021832613fc010809109420aa41a7851b1286230c0be81f729422ad403c83a506210d3e0c980910942008427f8939153222dc8a4816315520d0e22b86488623018466842a981220aa4563850515a90aa628d8509157d02460c980210122145415483c1153e1bfc45e81ef19fa370456b8a8314a64fcc2f693bf0f2a2ae437185ff0fd62f5c8fb8a6f0c36058c32085a520f2446a154c193037b06f48a592e0847b07bc22e8bd70dc6361a0ded14b062902460108193118602445528adf2296058c4a188671569024601088c315b6116c55281bd1286024455241bd83e21c2c8394091861e2a22010c19309fe00841e0817d01222b6c56f8459087252aa048c021078212840c984ff0a2a02440be843881233dcc56b8dc102fa07d40488a6301621fcc88094f3153e0c4499e881f14dd02467b98aaf127a2b5c6e0817d04ce17c40488163153e07ac9df8489200e1b9437187930f2a2ae48fb873b0f8e1fac96d86410c36050c2d290791592134426783cf08e6423427c82f725fd02465578ad71b821a0c2d5823c8043008404881bd09fa146c73941bd89fe064c0fa93f8812313fc0c981f501224fe40b1409180421a0c048851b01162b0c49c8a9911fa17fc2f193ce8123008427f8193158e09f42828ad502fa2ad434181f5074a16fca5083291cfd00860c9914b02c6008456f8943154a2ad427e80908043064c8a5816309fe062c28481bd068609ac18e834f013e05f421c82a90f261cec3e3880f079a4cc45558ab1299e052c3328c19227e3d9c75a80211f2a1744a2e43cd8552) (ReplayFast.packedGroup 6 0x148c1408e12807302bc01680532766006c06b83e9002a433c24a805518f1006e01680d700a64ecc1f482f708ce006c4c8899d1b361a7c4d3401b82020574107802d00a64ecc06b82f708ce10f401c8a37145a17f41aa81eb1b0e1e3c2f38f0d0362392c00d8a028073035c0e1802d00a64ecc0518039188202f62f18e508073078401680532766119c21e803918ea0dbc0dc403982020d543ca87eb0e12035c06481e1005a014c9d982f7013210f42fe904d10f6361c01c82b7034a351c9334039817a00e2064c0af02020574107802d00a64ecc06b82f7002a119c867849500aa022c6358c37019210da080c02d00a64ecc05180152662394202ad1672775014e06b82f7002a119c02a815d021a014c05881a7030a246c49b81010461069e2338015014601540ae810d1ca2178c552418588ce014c058801500aa057408680d705ee026438484770202274c0108d4714f504063ca87eb087a119c04c801500aa057402980b1015e02a498f802d021a04042fe939902c61c340c294031f1e12c49c1418588ce026400a805502ba014c058802d066e04060868a9713a224d438480210201014e233805502ba028c00a80ed03f2061405680a700a64c7c0d391210862385a0c2c46700aa057400a802d14be44a41df85531f1e500a06bc0150412035a080cd4714f1035e06b81010b4a3af40168467002a035c08085a5030a3334386868301ba37cc01f8db300622fcc7f792a51a36089413b898f044106160c293b31a362a320c2d4730e1a04f67f793fe8203393c06b813d002a119c016943b02820f149da802d08ce005406b814102021c34546943717e6109497382b2828306140a082dc827b1c3400a8467005a40a404685d507de174ca1b855527ca19cc0eb938f151a380206bc80b002b00b406b80151a7604f400a8556827b00b406b943b002a03b40fc8467048e0154018813d1f6e45f48fa8717036a0f140c08e80836b25fc93f8e02827b119c06b802d048e0154a1d8015042e45f438b87a512fe15546f98e031ab237da06bc1c3002b03b4233802d016202a40578015006e055c8ad80d714ae0a04101813d0e1a3a4c01680dd0926500c698826c827b0c9476a83f681af02bc00a802d244a00da00ac0b108ce00b4a1d8015048e09dc14080550e2e035c68d870d1fde4a944bf94af0935035e12380550e2e02067408dfc802b035c080802d287602bc05480b101da119c91f826301020a1409e801507e206d48ec8fb9072e0a2c0c2936503b20d1c1a686e925250a2e6be85f5063e05343748348836b00b413180b1288d04f605780a9016207e477d813d07864df488391e9036a4ed487c41b59d5a06d213ccf4b1df50496030812484c322cc7858a9683fb07f44c24253a4ba34f2127c94306d224ba09ec0af1a2e07e471385f5023604f211ac521079505e671182cb057e359a079cbb702f22f8a016c0f3002200b41418233a8763a8a016c0f3005a028c144402d84f203cc0168ea2843f00d48b7421184a24ac2105c20b12460be4490420b861e0bf450e41fd92fe117c46b412ba66e04ac0968a14831b1fdc7b74167806a3e120abc69b01ed05062bb9184827f3d6c2cd943681ff356c129406998a232cc4da8069149a03fc487910b17a901a64da8bd501fe3144127810d18f2243c0308cb30dfe04fc891830f0f261e5c3c787910e761f7c39687830fd21eb48a1879b194e32b408e80690c9232c2034c1f718a232cc1b480ff0e1a19cc95c93db27f24144606846b09fe32ac30780691d3e1bd43208c290d724f7a020c73b0f8e203c10f908d0082063209fc0ff03fa243a092c1f108c24a6c1a7902e81ff26d40458c79196604fc62881eb0dfe050407f839105221e5c3c78cad0f7a3c343868125292e51bc105816719324d4c6068a4d21e214c40a48249090e0ed42fc8c29056a4ac2092ccb318a21bfc09f89b503d60e443c9873b18f20a44656878f194e052c846828d00b24ff409280b126ba345c0ab80fc824b04fc4da8c5119661bfc63c8ca702960a349fe8125052232b40f5808b051603a47fb8cab28b60b94292837f014e09820b3c08b0e1a525ca379051087a08d20abc43d017e10a464c40ff98a232cc4da8cb101fe329c3328ce717a903fe4da8cb11966314437f81eb027e31e4045839105221e4c3cb8cad0e76203c3de80ff181a4b0c178843b0b4a0f5c1ea83cf00b2190430183271932482c2338edc81ff03fc6598c510dfe04fc4da81eb07221e443f48793101e32c492e8bd505861964a67836925f2189420990031c5103fe0ab8c79196604fc6288291195a07e437f89b503d60e443c78f0d0282022c1078e4b1932119c91980ff208505066598c510dfe26d40f5813f18f2022c086839100ca1e4c39d880f042232c4739814102ce08cc3468c0d0286083c3308f1c842331e4659813f18a20a4465681f9021a26d40f586ff07221e4c39d873f194e1e3c786808b0e1a525ca378c9920b608441c38c0c8523114c89d413f936a2f541878c50805303440fc8583027e00a4824426184c25042000c00101d1093e127890f00be0c640f790771965093e487805f0632073c659839b03fb115c63c41998db61b8c30f418d8dfe4c048a984e30cca15ac8cf858b0c861fb438a87110e9e15643e986010dcd042e0b7819881473dec2f8409da50a)) (q (ReplayFast.packedGroup 6 0x3ce59c895f0252280206bd347031d001600280c9814608ca041c38129050026051943b0829001600580b1002a00141c0827b01da03d4004855f0aaa05cc35e91d71df6020c06491f081070e0400a802d0a5e0c040c389e31e7a33e49ab40098016001413d80b1070203b407a81672876005401680090a5e14cc1808187271a020c6ae8f3c8013002c002827b01620e0400480c9801600b40c392b1271a020c48440099f5a0322002c00b0162028ca1d8015000a3844004800b01620d7491d947723b100262978388800b002c07680b101ea059ca1d8015000a14cc8958e130aaa157c32e83f304b20d72002c555288200148cb855f01da0024249800b016203d4a1d802d01ba035c0ab83211e7a0a4c1ae826c81af00242af800b01da02c407a80a9015e3cd479e8293288d00162aa80090ab600b40798037048e16ec01680f3006e001406b40f38aaa002c05880a32876041c2ec82590231035e2af80ed0012005400580b101ea059c05480af014650ec01680371e6a09dc79e829306ba53142ed882d0d7614ba004c0090aaa002c07680b101ea059c0169441047600dc8a6800b01da15542af94411e1200b401b823b01ea3ed406b80d48013157c2aa800b015e03d40768015232e51049128f0901ae002406a40d7843a09e206ac55f0ab6002c05880f501da00548c18f3d044e0a4c0c4846907ce343a064c0a328760bfa029c0a328760f12017c015087a014c0178fa909fe028ca1d93e0813b19d497e40959bfa421c38b8e808107054c0a74055805a0642029c07b1b1204ac0e3400b81460274029825d1c06014c12e801507fa027402a800b177a2f9c5f5897b05aa0c641818a89173a19d467a808303ce2d12041c0a3005a033c84f8d9901aa369a005c05500a6097404e80a3002a00b421e8095019e03241b690b929e6235c4e0897517c619d484f800b1b32020c06acf0701f10326029825d00aa02540518015005a2edc5dc896f024614540fa93c3010606cc72a4095802a0ff421e8095176e2ee459c85150bfe120204ac36d217203ca02ac01500a60ff40748aeb15ee251457e892d1f162b9c2fb85ff0da62b8a029c09d0146032402980550bd2380a02ac053019202740518055012a380a02ac0530192005421e805525ae32fa02ac0c900a6027405184b680a7032400a843d00aa53d406a830f05f20d9424789431386271c4c48d4f22b2040402940d5a9ea005421e809518c62a94633899b03da0bf45fc939718ce17dc2ff86d316cd015600a80d5061e0154a7988d718be035c2fb85ff0da62d8206bc0d5061e005402a8c5f0df6270446b867529e6027467a80c906e617a421e8fd30c3a31643ff87f90e8e1fa49798c4f01ae28c429087d081af0274051943b0a4e04dc1bf822b01ad015606a830f062603241b985e9013a028ca1d843d0a2a07b47f48123212a441402a86ab0dc612048d9898518b62a8433a8cf50a4e120c06bd4c91a45035606483730bd2005421e80d5132a265c06b86e31de5035e4ca85150bd2354a06ac0c906e617a404e8015087a1bfc85c94f311ae270433a8cf5137e035c9178fd3277e1ffc3fc89bb039224a43de87e925e626cc293813706fe188411583dd299242240e089ab026a10b421580d481af17dc2ff86d312c5032606b80c901d2123c2f1829c8193035c051943b002a00b42349297102a10ac06440d7813a028c06b8e02813b50a408182f7002a10f404e94ca820700540828103027904160828095027b028c7284123812a028c1c283771c2d041617b843d107d04062fb86d281c32f5c1b48a1281af03a400a843d0bc63a5a011c023074d032e0ab8036819350ec219409da87600b4a014093a6ce186a03bc36f0469015603481c50115014e21e81f3024614544b4404d83ea00540168bdc8073463c38c4005800a3ed200dc9a7124a264442f89a0803307d49ae80b103b606ea00ac015005a498c0fc846700320414a1d93b500350066233802d0072006400d8247287652e201cc0390b7e00b42338019003650ec0a093b4807350ec02a801b0032119c0168039110a172201cc01b0032119c016870d28e604f438b401b8036006400a8467005a00e402a807700a6091c8aa804d05323a02029c2e11b02014c8a74077a9d62a349858d1a80ab00646fe40538cea25fa01cd43b002a3a8a00cc467003200b401b8039002a014c1d480a300aa0e8432c852301c101562338019005a00dc01c801500a60ea429f80a303f20c8434983a100ee174c1f78eaf202d014e01b815703f24fe482d86e90cb240ac8cb83bb01464554931947f04d213ec9d981a51a4d00e601c802d003200dc2338325267e529a01cc02d003200dc00d801503f2119c386869327f200e437a8053095e368c3294053a6963a4a01cc0370e1a07e49fc8693013a12bc27587211d2500660fc832927f2015400c83a918c9006623381f906521c349fc8039056e014ca06809307da352404781df002600640ac4055865200e415b80a3002a119c9f2943b07d60e82029c0a3002a0e8201cc1f9002a00b401c80cb01f100e6051801508ce00e49f2943b1d6100e619480a3002a119c01c8c6526860e8201cd30518c9006e00a81f9005a4f0a00ac0150036035c05783e2802b00547dd801b81ae070c01680532766006c06b83e9013200e4583885b23f2) (ReplayFast.packedGroup 6 0x3782064d17d014a35a402b8bd8812b07a44c840418082268c61e830f178901066fe801585ee01046458c3d1f461e5c3ef801500d2268c14a8c92808330f44d180410192035404a801500d20dec4d18c93187a308c5e286b30c9609949f440d581921c3417b8b1b187a03544d18c9303d641447fb8c8481ab0e1402040c99922324c00a8069178a268c6728c3c8083010451f8bc5002a01a44d180c9187a324c9b483f903d60054034864b06d20b9c645801500d2387c6428c930a0e0742064c01500d22f144d1812d008228fc0518c93187a0da46c883f91ed60b62020cbc5002a01a40c5812f0a9500560208c9301aa004400489a3187a03240fa80fb016200541b68b1a81ab0104481804108e103360028470808330f44d18041190a324c35880cd192214245e2864727d1033e0f28e7b03960dbc2039074819b452c4d18c3d012b032464940419926033404f8c7f012a033c8a58c3d1346324437c814b063a01041e4828c819f268c0648c3c8083324437c89a303d221dc43c8c3d1d024fcc60c87930f32017c02040cd812a322c22d80dd0971025661e8c93120a2f144d18009012a00141b4943d002b002400a8c8a819328fc04a81eb0dfe216c1c7879700120684482409583d61bfc42d838f0f2e1d1c3c9873b147e02541678bc48173147c9754095813210f451f80a1012a2412052c281000602e4140917d0ee206dc052808d05fd029614080031219027622080088007004400280fd013a0a040018011000a531a04ec00517c1025600880fc81170ab44c98bf105fa2ec2041c1490cd21d4431482da80df0dac052827280ab00142f88562805b004400293ae8017002c008c011001250ec0df94d5037e0014a1d804900224c5c82c802d04de25fc3578e8080230044004800501e203ac24c943b037e125c8be8efb220e158c4bf8455130900b624b804900de001498b8009149200b45cd4053800a15ec3d28130809b00c41f1403fa1ca0a8a01cc2c708c2118c608402f856a482487a402d83fa4dec1714025861e2cd200dc145028e1c6a00cc2010406085c0c94015841a403a005c00501f900267208005801650ec00a843d000a002400c85a500361a44064809901624f9c49484c51b4201a4045885906ae313c517899318aa32a45d8401b800a00642c9857b0b75006600286f30dde002c051801b004a00b401c803f003200bc8518183006a04e47e28113022253642aa9405269d00fe02680398036001437986eb0c5a4fbc082809c805b006c00286f30dd600b49f785850cea4b32016c02523c6006c00286f30dd6028ca1d802d005e19d410a82fb285e4a4ca0f94d9106500be012801b001250ec00a802d06520c546c4802f277a38146f98dfb098e11ec3ce87bf073a5172012c02d001602c40fa801517b9006e00286ef0dd6002ca1d802d003600dc1e981ff004a07d4058935d103e498c066943320420252012c053005a001400d803707a650ec01c803f004a37ca029c02d000a1bbc375801b006e07fc1e9800b040618dc17483e503464642012c02d000a1bbc375801b006e07fc00582030de600941a8835d02fe25ac149834928ee498a012c0050016006c01683d3006e00e401f80531b1250ec0048d4d014601541408e711cde338472f8e6d07aa009202ac0050dde00b493194051be1014e002800b0402080c00d802d07a61bbc375803703fe00e401f91e30272044ca0282af290500fe0168037287602545cd4039805a006c01b86a48037002c10180050de61baca1d8015005a10f431693ef020a068c33a8671048e089c8c180cd0e2e4d744bf801b21be215a004c0390016002405880050c6a1bcc37786eb050209dc7ef803f003252bc19f83490cfe3f0a01fc0050de6002c00482770ece18d41408053007e03b407a811b015202c405786ef0dd6028c01681ff07ca091c10183492606159408f85da80a700e4004800b000a164c99c82030b7500fe01c80050de61bac01693ef0c4900e600286eb005a00e434986950db100e600286f30016002405780ed01ea046c01c82570dd619cc90b8635201219d405881670dde028ca1d802d050209dc1018f530bb6040406a82468073001431a800901ea03b433990090de61bac90b86750d06002c05881670dde50ec01680dd06460bec01c82211b6637cc666803f1c02040402940398012002c05880050de6428c0414009800a18d4379800b005a0024067881f21460a6ca38838106ba09542cf85650b0a080c00c8675042a3a2200cc35d070200b431283151be1002602a8009062a0062004c009005a015431280390016498c00286350dde1baca1d824703fe080c2b28119012b19fc04a4119841e002ca1d8015005a10f42698f9b173650cca36883b03ea04ca02ac0390012013601680050cea08543524039800a015433a869525fa001402a86751f36028c005802d24c618d4a1d8be528da01341c0835d00720a2202ac0a3001200b4312880b000a002c93192850c6a1bcca1d8019173619fc11d857b05da0bcc0d58fc310120e5c8389363203d006602a8009805a001431a9425096a002c2578019080a498c051943b020a002408c82fb0cea0c5208cc6f30dde1bac0ff93ef0b0a19d45fb84c104e104163498fde8013001431a9425095e0022081c55d0b2e47ba080cf91203d03e61c0835d1b21)))) (q (q (q (ReplayFast.packedGroup 6 0x4a743ed87c704960f740e58bb1084607640be81db09ed072e0e5896f175a074409c41cb8272108c0ec8525229214945de92f50926196428d8f2a82732ee408c845d175e077c08c8bad01462ee44b781e70b4a16bc53b800103da04e491881f3167203040e381cb029251cc1908b9082732ec40518bbd175a2ee40fb81390bc60e9428d852502fa528477841f3977a2ee4918807b01f2426c575838506ee179476241ed81462ef45dc914b141a04e429085230bc63ca20f3c96f17722ef41b08119175a01845dc8bbd0df61f748a18bb702722ee408c8bbd0bc61c3401d90511419077e0ef8bae83c316ac38081e11002205ca0e939883c31cbc3a08383039e44420efcbb902be2eb42d5811912de0a9c2f7806116722e4468e85bf02a9076e239847d227e2eca0e8c11900c2074209ccbb9177a046422e896f02722ce406090b30ffe1cb41c18bac827307645dc80a3177a178c82281db027234a20edc1d917722ef42f180a3208a168404c811912de2eb403081db21ca08e466e41db823225bc5d68061009250ec66141d982322ee45da8baf0c161ee43fb87a71779075e061887083a32edc0e890c50231074637e8bbc83972ecc918814b038d07261878fa8819f142c067409583de02520b3c3f902cd01ce1178072838f07a414b40c782ae031a0e2c45906f9070e13386548383005c6b541bf8cf2111a0ddc321003106e623282bb20cd06de22a80250896328a0d1c0111c81050617a8e10806705040d1830f05fa00ca0dac02b048d06ce4d38ab500be02e20d8cf190e2e10ac00841ab88ae115404241a78092500a000c00128d100fe000803e834b000413041a3800222320d0c0010681065e000823e8073000401c40ef800203ba0c9c001081906460008444818b0004062418f80020932003c001000d0626000844c830f00042014185800236fa0c1c0011ea9060600091bc82ff000448a417380020d4a0b6c00111bd059e000938882b3000473141538002338a0a7c0011155051e000831a8283000444541398002351209bc001115d04d600090228267000447641318002451205ac001016904ae00088968247000444f411f8002231a08dc00111c9046600088da822f000446e4113800222e2088c0011149041600088b28203000444340fd800223c207dc00111e503d6000888e81e3000445440ed80022352075c0011191037600088ce81a3000444a40cb8002228a05dc00111e902e600089068163000445a40af8002224a056c001119502a600088b6814f0004488409d800223da04bc00111f5021600088e08103000444440798002234a037c001113901b6000889880ab000445040538002230a023c00111dd00de000891880670004473402d800222b2014c001110500960008916802b0004468401380022242008c00108d5002e000846c8013000447f4005800222ea001c89b0003000c0fa80a300220014019800100a6000e01280110006032c01b80290015000e012800b009a129c001806d004a0c8c02380150012057416f8055010a289c016801280ab011c0ae8015000a088c02a9435013901b6005802502ae00a68ad802880ab009400886d8808f0084004810d08b20054005810d01322a7c49e89db0e12536a014c011000a3c64009c01300490056002802928a1004e00980148067002422a80128053004400280fd005200cc00980250022001478c8735006e3192019c025002200140058033002a00a48864033801602642918033004a00240088015087e345c64f8ca31cf6311a019c00900220862016c011000a33a2014c025000a055ca4b81fa8027004c2f180288027004c00480111a2e011a014c013000a525c019801301460014a289057287a148c376802d26f600a47eb90cf00aa13a4791899e805b004c019800528a2148ca1e8009088600b401282f718e6291c9848c6a80ab00b40028013006650f46cd94510a4613fc0048011013201541b7821880ab009417b93a70f221fa43cb8747002241fc36b86e30c82186401b8a41017239ca029c011000a0c22019c0090066011c2f1802d004a0bdc221899d18da07ac28486b1260e2efa023c44318e900ce03c8012805b004c00480110886345c61a401380121104002801101fa0264051800908b2331c9d58709002600b401980af015a2c6477a85e708120152009c0d1001200140098089015202340539439163210d441a86f1216100b600493ab0e121164016809700123bd46638099008d00b605d8005002201b2012c05300120014008844101a249a40128053125200249ca802d1256116422a85e70e1201bc51e40259bfa014c004804108a626fc0129394805b0204a1d802c812f004400280b128910206029800900164e54040805300821c2400480b11dea331c04c8459178651340cb8d471b1205bc0b684ff0d52320c610811722a102060049395198e01041879264808f011c02acd471785014ea1d8011000a03f4029808100a9014e008800500a603ac04b80dc81d7014c04081f901ba00440028fbb0b6e31c206ec00507a2014e0408e8100a647d40c0897e81030014a4b8011000a03f4142802d1d0200142b140798022345a03ad38516c5012e0518d2280570204008802b00ea012c03c824528764b02040c49700223b440158f9701020ac4213408180223b4404040d5865a) (ReplayFast.packedGroup 6 0x1e3c786900510aa16342b480c10f2e1cb4072807d1792083c3c887930e12016c02e802f191e220443f8c950096355c0ba8c03238a32043ac8f6d013e431c38d801b0aa23224150812702e211e4087404b979202e40f480410e1238ec3c98c951aae300c01b85ff0f1e3c34802820f110221fc0ba8c81218e0a843bc8c7d1dfa04b4169403782e631040d98037192a2f240208709005e323c0258c0302920a34986812d1486452c63e404b864237f201bc041188200bc647866f006e00945214037831602e40208c411c761e5c3a387930e761c245b7805d036607a443f8bc91a624c349438d571aa2051404d8c030166086c68e8c74805f14d40004025808e021c0128037198231a464a870900c2118c0448cc1006e3254231806105ee0c641818163182600bc6528d1d171e17fca0c86890b4a083c0da402f998200dc231806103d2097c40d8cb70e4a3b8492e8f0d0c562e3a012c087008e0094633800918820a9c2f7846316ce2fe40f082f704fa3b8468e83fb04be315a012c02f02e63904043831d008e0dc40f58391004a30eca1d8059009614a463e8d430146320475184331fea10ac06c84d88097001ca1d804a811307ac1c887930e760542012c087004a0d0c020402f805e068a043c99b008e0b544e389a70196266c023830d139101a618e814b09c644fc8f5884880b349fc09c4047808a269c620914b18fa01045e4812d008e32043398d75006a087c6ce405798820c3c5e44047825a0c3c1474045a296023402289b900c2029a022c13d011a016402b8069229607dc2ee804505ee0c8402389c71336032c42589af2876021c1fc8035074210bc834404780c202240048025008e04b47bb40459bfa0234034808f138e266c4bd82f91312029433a8cf50196266c0f789c7229607dc0dd896905de41bc1a88045053e08ac100801e814b179c4ac408f80c20024187811a811b00ac66b40898232046c5f58b9d02920452043d40302ae002c9dd8bd880d3012404380690092250c92f8052810f01240208c41156a02e40d9825b01463944a1d817319a2105c1cc406999ae018c0774057a8764eba018c167006201ec05184bd0976348a018c031097612f41fc804a80630fe405191770cb21a643498001229214948738f6b074100be0db8180804f2b9c183400f801e35a4052813d1ca637f4165868e801f009c01783e3001e090c051857b2852041c2fd824320ba1a742df402f805e50a413a8e53059a3842017c13d009a1a3a013c2c10e6e524409e84171a25002e729801720b2002c01381788017005c82c80271ad2002c1a8857b01464eec9d78857276a1654038804f0b7a1094a3a802f1aba43cc034811d132604ac37b82ef27e500be5f2802f0bb610ac76640278af6090c89685bc802f00aca01400b84ea0cf2003c2811c220a14a4f803100ae05f417f8001006202d40448087026a009ca4f8017001609dc14080070a8214fc1ae81832376034c1a682ab1aba0d14378814d04824fbc2624057a93e005c101800b000e0004294914b2665009e1428e51293e002c13b803105020264720802702fa102c195840f1f8e14a429381a902fe05b4a1185e306be02fa013ce41050a3944a4f8dd6802f3f847108281006209dc0058017050a06f40138e5108163904219808d09de05f488f8527035e023c7d6937d25aa157c76a82b8804f001c2644017850a06f4005849304ee0a040038267058253e2005c0270016005c02b8533035214ac2c294251cf218c4182400b8016001c0554017804e535c0058057050a39442c282770502001c81c835b09fe14ac0e084e91c1e005c06480c5065a02fa00bc0171b9102fe04c8c2d186603f422d86fd1c8214dc81480bf01820a6c5a940c981923782062ce21002e031419680c99bce12746b340c58132178c2058c2f01f639040dc8f63205202fc14d8b56802f373c24e8d64801700c4064817d004e535c86780c500d2015c1428e5104ee0a0404c80170016178c2098c2b01aa3722064d0cf00ae0a14728827701320a9400540c5a4160a14140827700ae381c72880990826002a02bc0570502009c13b94d7073e031400b81ac818b0d8c8ec85311e49015e00380570157482c1ad4057804e1cd4140827700ae02aca0194d7028102ae01380310502001c1f188571b06011470840578b0a4fec24b80491bfa091468f81cb254a2e6c5e8865b037d002e03480c50326178c7208caf00163d8c1544027850a394413b8099004e032403480c50326178c7208caf0016411408e80c10371009e90580072776074490580ab050a3944140800700d203142f1845d1c82015c219945b07da10ac01393b518f9015e1428e5103a201a42f18281000e516c905805705fe01247d68c7d27ca06c20e8c2850062433c0be84328193482c00393ba80af0a1414080070132074490593c70192015c03482f718aa029c3848213017e030452b811c83a3482c142843d0695072ea13942480cb0414032801282fb023405a41398be2394208cc11902fa28340f18139177202840eb8bbc82fb04e421180a302322ee422881cb17622ef40e8817d22962edc00585e30a2a3c7a0bec1390846057c0ec81d102fa072c5d8896f02722ee408c8f9d0dd2422c7af83dd03b61f2483241d183962ec409c84230a4e07620bec119177204e4228896f176e)) (q (ReplayFast.packedGroup 6 0xee393872d16b230543da87e90ffe094420e861d07ba1b8c033816b0d9d00b60258055001216bc00d8c370a36178c05d86fb00d2025407f8c350b4a016402d83a30e1a07dc024802d0ffe209c859861d16b21b8c2fb80db0d9e1904a1f9351078d00b605d809500360e8c396878d01c600b4073400980aa0164034805b0746002405d801b012a178c02e861b145a1ffc8a5872d0f1a012461b80e301ce146c016c099080207348418c390a4a028c1d5400980aa016402d83a5005a002402e803b1dc6315420983ff0e4a1cb402487cd0ffe06647d78c5d0a463422004c05b0746069c00480550bc64c2c728402d80d2016c1d2806d013a452c016406d80d2016c1d280550096055482c930b00da452c0848e5080db01641d18a350bc64bbc40a8f1b0ffe0044396842b1a02038a034c0490835017602c85e30075016ea1d804919a1016622a845d0175015e1ba800c80ab01040248097248a012e55280a3021a012c341826b0b7e178c796404b820a24cc0f4810d00aa2a7c552804b15261acc73e81c480ab0434552810500962a4c04889cf02c6452c54c810d154a178c54b81a500920e94686909119a1012e552810d0df6012c0b18055153e25f44e7810d0df6015454f81050592058c386803714ba04140868a9708c6069402586bf12660844006812900ae071c5d4814302960bdc20c8a9b027e135a02bc105126607a40e781610e7a1cac7714055806e2974082810d152e118c0258933024a4c74060800d14d204a491e89ce80972a7402a8a990096273c0bd8aa5021a2a5c01b81a5009229741bd90710bc60e9468685eb0afe3342025ca9d154a1ac408686fb00aa2a64082893303d205bc025405580020414086893303d2058c8a58aa5139e056437d85e3076e0672023c12d001900a69938948803f07dc098401397162e345a983391691000e06580470006007c01480cf0025012e0cd800c808f016409180470096007c01480cb001a0dd409186fb00aa04ac00990e10bc61e443f492f280ab007c01480cb001a011c21e81230a46150c00987fd00a9012e22c806e808f003400f802901960dd409180470102004c2f190a4808f032c00f80290246011c2f18521029e004c0c783ca808f007c01481230322178c290860f01b6048c37d801f0052411485082490f6603d200fc123001a007c037804701960164009818906d2012c91e80f50d660712025c0cb003e012a023c0cb0246178c00f806f0246116400f806f0006140c358801f00de0034009818906d2424a00fc05b019600340918013003e04ac8a580550bc62f5a00fc0cb001a004c1b4805b00ae007c32580470006141c43082f727c600ca023c525019600343259149008d016e06581230d6603d402b812b0bc6452c09b800d00260da437183312139011e09184930cb214940518176803f048c2f1801f0c96003200fc06d003e1c3402b80f50d66011c09186fb0da2209c3c686b520a2000a00fc05701ea1acc02381230df6015432286650da2208c40e880f0ea2007c2fe85ff028e04cc0688d1d0101015e02b8059806e040202bc05706f60944051800680af011c09180810bfe012c28d805700063f4c22a80ae80af0dec2928e128097048c04085ff00de06247c540478026010e1b4800d801a046200fc665261d0036000801f02be015c0238057001a007c0af8043168a020c043897b00c2021454480590146286c05083991ca239040258d1d0021010e021808280af01f4006401f8106015c00f8bbf018600342fe884d109e0234341870900b207bc74089711c7621f442a821b1b0e0e343c987970f1e017402d85a90b4e177c3e387bd211201fc03483b90f52156419d8550811b020c00680590119015e041800d00b2015c046c01b0c9225ea02bc00d010601640f78057010e19242d583df0125021e933813c80af1a0c041800d00b207bc1b6801f15da3c5484d8e8124ce45b459d401f8106003402c864900ad0036020800d02be25dc1a18082801b2fac37f8085021a0104041897700c2007c50b836f010e00345cc898525b90036190800c810f2fac00f8a1706de020c020897700c21bfc5a080c10142037a00fc083008225dc030800117d61bfc042810d03ee452c0d5808705ee26140068675168233d43cd872b0f2a28449f980e906a20d6414f822b27e2007c01a8f38810f01040d58977010601845f586ff01110216041808517d6010437f8063035625dc18c8088810b021402c80830e1208a40d09147039e021c1ef811524cd021e11480850342020c71d87950fd61c2402c92ef011225c2042c31900ad020e042811b00fb178c09e405f84a2001a02cc45d0356045a021c05703d21a0c06085ff0002028c08c8e510e12499c03084630706352c8a3868928321c9417b820f0b4a3c34a3981b51faa010c53f405781460f7c728404d86ea0672003c0070511012e1ef85e3057900f60748037a3a600f401b804b009a37f2025ce5124e200ac01b949f280500f68e98e5105ee00f4025939b0d4a070a025c03704ce47d201ec395006f474c119401b934e015c00d80b90082310438481730111006e6208041006e17fc05c8e3b0f1e3c3480287930efa445c384805f03d2220443f817310aa361c2b4858d0b8e006c341803d0106463200dc041017200dc88b81e90bfe05cc6c385c71c76) (ReplayFast.packedGroup 6 0x4bc04540098002003405180070492005c2d2823b0402002400e8033130a00ec2318fd50bfe005200ec0a3000e16e433a801d0242031c8a740098002003405180070492005c2d2802f0066261401c8769001100be11d802b005d000600680a3002e16e42db800104ea0a0411d8201007a1c3433a8e3f0ba606fc8a7403d930a02f401d402f8cea497467a943b005d005ea1d8016807700ec1878cb88077266c17c898880274eec009401180be004200cc019002100b601f8010804b013c0084023a1ca0042010c25500210056786818c801317fc1438f6f20c6318a001c2df0005001602080591ca1000e0ae8003001207ac0028015004200240218015802a00940028003001207ac08681d320de1e5c0118009000607ac0e9800500430434010845d0669008e4f0810d004211748234005802a008c0588005229602a4a1d85d6800b000c004801500a6054c088810d03d641bc3cb8747001a0434384830f02520ccc98d80050152027c84c81128047008c02980030012058c0c2802124f20032011c163021a000c0048867156a07ac998802108ba0e4c1e54015801a3dcc001800903d6043401080151b822b6c52983ca802b072400440038012093c00181ef128604341de802108ba0f2a009ce4f19ae388411b802300e636ea008c01300222d9401d8b6316ce1bec075800d0c8e2d642d5895f00c20c5c0b440118026016c02e8b6701d62d64008800d007a07a40168ed3008a005417b8321023a2d1c0a484aa807b004c4af402d801a00440098b59000201d45b18b670df603ac0f4803d023a452c2918a01005a01345af403d8f621ce400980eb16c6117401d81e900c251641ec803d02860ec40358b5c808b004427f801316b203ac5b1845d000201d401d8b670df63b4c3da87c30fd2005408e83a5084200b42928b5f284212a4320847505ba2d7200ac4ff002600ec07580012296148c500810b16bd00460098b5901d600ec4af801116ba00f439c8ed30026000401d8b6701d6003400a914914010056050852106ea067a008c01301d600044af81e90e1a01d45b18b670df6150c8a485470022280401681d5012201ac032842b0c4200545af403d83d20184976403b802600ec08e804712bd00ee009895f00762d9401e8b5905ee004c07581e916c62d9c37d85ab00c217bc2318f8d168e2d74876800d07620f6c0ca403d807608b46fe403b802600048a580f2802b015c0ce4013802a00f497b801308ee00ec03c80ad08aa30ea01dc03d002a004c025803b008a005401e92f7002611dc3c887e90f261cec0f5800d08ba178c7df83e101c22e0c08e8b6d013e1eb45bf403b802a00f4006801306d200ec025cb8f10ce2dba022c015007a019c009804501ba219c5b5404580ce2e1a01ec00d002a004c116800312ce25a42f1823c805f03348b94015805e005401e80dd002602b422a85e3008a03c48a5811d0006146c0f58043079501162f181e500ed00f60008013002a2d0c22e81ef008a00f4501404580260054022807d00c2004c22e8709001a0c3c0444045802611740f7803da296047402183e0802b004c00a80ed1712006c0f7906f08c61e5c4b4872d00c23b8c0228a08802b2e2400d804501ad004e5c6803d12ca01a45038063002a0dec032800d0d66448c3c9880f00260474325851b27d1004e006837b12ca016c02e914b1716004c82a8b7d27c608dc453401580d2281c0318965002a452c5c5800d0096448c32387930f22203c3f4905516fa027c0374015802a04745c58645001a19640258ec6802b04740318069140e00540f7805b00ba1c340368321169200342e7804b0c961e443f4905100df0c445c0406d92ca0034025830f1be1018e5c2806312ca016c02e806d16920c841d9800c80db259437f801502920c0c869804080d3259400a910b0019019e033806880cb01945aa895d16a6047c5a58867169901965ab806d13fe0194006406d96962d4c5a1811e80cb01b40328b5680db2d2c5a9870d22962d5c4ae811d06d2448c32587910fd2449c8288b4e80cb047c5a88065169501a60318b8e80cf018c5b38067171a1194034406781da018e0c3806300f2003400a90310fc61e643dd80ea80c7018c5b2800d00cb0da4861406380c625945b1845b1f49018e0f88465001a08b476b86e51f15016e114800100b6012402e806700de018ca1d806519a239441d28413023a14a466c405b80de019c004803700ba01b40748b8d2876019402d406d80ba01bc033846300c60024a1d80651ca2178c50480a100da0e62037c067001201040378b6f1686280a03ec9691686247a037c041000201f4012405b9ca250ec50390e106de028429087971f62102c02d8e0680db0c644b440699f4a25a2033c0ad2876005402e80ed0bc63944032d30b02ca4b0202ec04914e604342f1943b1ca24c2ca018a6a801f50ec007405b887a0a0420840598bc6006a02ac59303ba040a01cc19705fa00e2025cb8d06d22d8a01dc0ed06d203aa004c009000100b68cc80ea80130024025802d07ea02ea016c04b00c60192004c06900aa012c01b8059001216942d780bb0036025458586fb0bc603fc61a802d229628b40508ee30b820244290803a805b012c02a80090b5e006c2f180bb0df601a404a80ff186a00dc58585a500b230dc28d802d145a028477185c10122))) (q (q (ReplayFast.packedGroup 3 0x3dc32c81b5096a02dc13a8024801700040158071001650ec0518e51280638bc00d400b800201c4101802b0146002481d800a801350ec0518001001203dc015800ba8060012004d43b0056003400482431ca6028c728856f0016004a004c001001e215ca1d939d00162692000c0090022000400a943b23ca4f942bb85650b2a41649da4015800200ac00c4011814600140008011002a012432780199fc2500a00ac011006a00044c386a4802300340008fe100150006000800981460012000c0010486005a000cdfd002e16dc2dc8001001a028c0038009002200847a9823b0032008c016870d003e09fc105807b01f2) (ReplayFast.packedGroup 2 0x33d4015823b04a5001e0068dfd00021dc401580372806252a002c001004e00a2000c0a3000a00040038fe1005616fca0140078002002c006800f235a03dc02880010406003c2dd91ad28a6002c0518007001200d402a815b1ead003e05180170009002e141802b001650ec9da80048017002c00480010062)) (q (ReplayFast.packedGroup 1 0xc8c0018de8800300140008bf280170004103400980020812003c0010275001600080052852003a002cdfd00020034003943b006e255c4a580050cea) (ReplayFast.packedGroup 0 0x1a0014004800b1ca6001c6ba82c50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25425 : (runProg 6 (evenMask 217) (s25425,get4 s25425 0) p25425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z902 82),(R Z5091 u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u38 Z1931 38),(R (R Z5614 u100 100) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2820 63),(R (R Z7509 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4587 u100 100) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1119 82),(R Z5230 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2115,(R (R Z5778 u100 100) u126 126),Z2115,Z2115⟩,⟨Z3068,Z7650,Z3068,Z3068⟩⟩,⟨⟨(R Z404 u88 88),(R Z4861 u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1399,Z5345,Z1399,Z1399⟩,⟨(R u38 Z2350 38),Z6861,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3269 63),(R (R Z7787 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4984 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5500 u120 120),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7102 u44 44) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z965 u81 81),(R Z5127 u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1950 38),(R Z5668 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2885 u24 24),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4749 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,(R (R Z5265 u96 96) u120 120),Z1235,Z1235⟩,⟨Z2153,(R Z5832 u120 120),Z2153,Z2153⟩,⟨Z3119,Z7689,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),(R Z4908 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,Z5399,Z1429,Z1429⟩,⟨(R u38 Z2368 38),(R (R Z6948 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3352,(R (R Z7833 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z697,(R (R Z5017 u76 76) u100 100),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5522 u90 90) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4257 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1010 82),(R Z5155 u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u38 Z2032 38),(R (R (R Z5716 u96 96) u100 100) u126 126),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2965,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z4782,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,Z5294,Z1294,Z1294⟩,⟨(R Z2184 u108 108),(R (R Z5872 u120 120) u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3175 u126 126),(R (R Z7723 u44 44) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4935 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,(R (R Z5428 u90 90) u120 120),Z1482,Z1482⟩,⟨Z2495,Z6990,Z2495,Z2495⟩,Z3439⟩,⟨⟨Z722,(R Z5052 u76 76),Z722,Z722⟩,⟨(R Z1815 u100 100),(R (R Z5544 u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7319 u24 24) u88 88),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3703⟩⟩,⟨⟨⟨Z159,(R Z4528 u96 96),Z159,Z159⟩,⟨(R Z1072 u81 81),Z5201,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2048,(R Z5748 u96 96),Z2048,Z2048⟩,⟨Z3018,Z7584,Z3018,Z3018⟩⟩,⟨⟨Z375,(R (R Z4823 u90 90) u120 120),Z375,Z375⟩,⟨Z1370,(R Z5312 u126 126),Z1370,Z1370⟩,⟨Z2295,Z6818,Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z7753,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4959 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1509,(R Z5460 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2535 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3521⟩,⟨⟨(R u15 Z759 15),(R Z5072 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,(R Z5579 u90 90),Z1885,Z1885⟩,⟨(R u38 Z2765 38),(R (R Z7491 u24 24) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z5101 u126 126),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1935 38),(R Z5629 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2847 127),(R (R Z7513 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4736 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1126 u88 88),(R (R Z5234 u90 90) u126 126),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2122,(R (R Z5782 u100 100) u126 126),Z2122,Z2122⟩,⟨(R Z3094 u44 44),Z7663,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z5362 u126 126),Z1403,Z1403⟩,⟨(R u38 Z2356 38),(R (R Z6874 u44 44) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3273 63),(R (R Z7798 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,(R (R Z4990 u76 76) u126 126),Z669,Z669⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5505 u126 126),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2595 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5135 u120 120),Z970,Z970⟩,⟨(R Z2002 u47 47),(R Z5690 u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u49 Z2930 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z276,Z4753,Z276,Z276⟩,⟨Z1273,(R Z5270 u100 100),Z1273,Z1273⟩,⟨(R Z2158 u44 44),Z5843,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3123 u108 108),Z7694,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z471,(R Z4917 u76 76),Z471,Z471⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5405 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2387,(R (R Z6957 u24 24) u88 88),Z2387,Z2387⟩,⟨Z3394,(R (R Z7844 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z706,(R Z5029 u76 76),Z706,Z706⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5530 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2658,(R (R Z7166 u44 44) u108 108),Z2658,Z2658⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4328 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z2036,(R (R Z5731 u96 96) u126 126),Z2036,Z2036⟩,⟨Z2981,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),(R Z4802 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,Z5299,Z1301,Z1301⟩,⟨(R Z2188 u108 108),(R (R Z6779 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3195,Z7728,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4941 u76 76) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R Z5440 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2504 u111 111),Z6997,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3458⟩,⟨⟨(R u15 Z728 15),(R (R Z5056 u76 76) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,(R (R (R Z5550 u90 90) u100 100) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2719 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3721⟩⟩,⟨⟨⟨Z165,(R (R Z4544 u96 96) u120 120),Z165,Z165⟩,⟨Z1084,(R Z5211 u96 96),Z1084,Z1084⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5752 u96 96) u126 126),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3031 63),(R (R Z7638 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4834,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1382,(R Z5328 u90 90),Z1382,Z1382⟩,⟨Z2326,(R (R Z6834 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4965 u76 76) u126 126),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,(R Z5466 u100 100),Z1513,Z1513⟩,⟨(R u49 Z2542 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨(R u15 Z763 15),(R Z5077 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R (R Z5584 u90 90) u120 120),Z1912,Z1912⟩,⟨(R u38 Z2773 38),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z5108 u90 90),Z922,Z922⟩,⟨(R u38 Z1940 38),(R Z5647 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2855 u120 120),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4740 u76 76) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5245,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2135,(R (R Z5786 u100 100) u120 120),Z2135,Z2135⟩,⟨Z3099,Z7671,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),(R Z4888 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z5370 u96 96) u120 120),Z1407,Z1407⟩,⟨Z2360,Z6879,Z2360,Z2360⟩,⟨Z3318,Z7813,Z3318,Z3318⟩⟩,⟨⟨Z689,(R (R (R Z5002 u76 76) u96 96) u100 100),Z689,Z689⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z5510 u90 90) u96 96),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2621 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3885,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z990,(R Z5144 u96 96),Z990,Z990⟩,⟨Z2009,(R Z5705 u120 120),Z2009,Z2009⟩,⟨(R u113 Z2946 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z287,(R Z4770 u90 90),Z287,Z287⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5274 u100 100) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2170,(R Z5850 u120 120),Z2170,Z2170⟩,⟨(R u63 Z3127 63),Z7702,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z483,(R Z4924 u76 76),Z483,Z483⟩,⟨Z1464,(R Z5415 u120 120),Z1464,Z1464⟩,⟨(R (R Z2399 u102 102) u126 126),Z6972,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3403,Z7851,Z3403,Z3403⟩⟩,⟨⟨Z714,(R Z5037 u76 76),Z714,Z714⟩,⟨Z1765,(R (R Z5535 u90 90) u96 96),Z1765,Z1765⟩,⟨Z2667,(R (R Z7307 u24 24) u88 88),Z2667,Z2667⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4384 u90 90) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z5183,Z1051,Z1051⟩,⟨Z2040,(R (R Z5735 u96 96) u120 120),Z2040,Z2040⟩,⟨Z2994,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z335 79),(R Z4810 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1311,(R Z5304 u120 120),Z1311,Z1311⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6796 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3199,Z7738,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),(R Z4947 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z5450,Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5063 u100 100),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1830,(R Z5564 u90 90),Z1830,Z1830⟩,⟨(R u113 Z2733 113),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3738⟩⟩,⟨⟨⟨Z179,(R Z4564 u100 100),Z179,Z179⟩,⟨(R (R Z1097 u18 18) u24 24),Z5220,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5765 u100 100) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3049 127),Z7642,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z390,(R Z4846 u120 120),Z390,Z390⟩,⟨(R Z1390 u95 95),(R Z5333 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,(R (R Z6843 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3254 127),Z7764,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1517,Z5481,Z1517,Z1517⟩,⟨(R u49 Z2547 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3555⟩,⟨⟨(R u15 Z767 15),Z5082,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5601 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R Z7501 u24 24) u88 88),(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R Z5113 u90 90),Z949,Z949⟩,⟨(R u38 Z1944 38),(R Z5659 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2881 u24 24),(R (R Z7521 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,(R Z4745 u76 76),Z247,Z247⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5261 u96 96),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2143,(R Z5820 u120 120),Z2143,Z2143⟩,⟨Z3110,Z7684,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R Z4903 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5378 u100 100),Z1411,Z1411⟩,⟨Z2364,Z6899,Z2364,Z2364⟩,⟨Z3324,(R (R Z7824 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z693,(R (R Z5010 u76 76) u96 96),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5518 u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4080 u76 76) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z999 82),(R Z5150 u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2028 u111 111),(R (R Z5712 u96 96) u100 100),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4778,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1287 u81 81),Z5288,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2180,(R Z5865 u126 126),Z2180,Z2180⟩,⟨(R u127 Z3163 127),(R (R Z7713 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4930 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1470 u31 31),(R (R Z5420 u90 90) u96 96),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2477 u44 44) u47 47),Z6978,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3433⟩,⟨⟨Z718,(R (R Z5041 u76 76) u126 126),Z718,Z718⟩,⟨Z1789,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1789,Z1789⟩,⟨Z2688,(R (R Z7313 u24 24) u88 88),Z2688,Z2688⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R Z4472 u96 96),Z141,Z141⟩,⟨Z1058,(R Z5194 u90 90),Z1058,Z1058⟩,⟨(R u38 Z2044 38),(R Z5743 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z7564 u24 24) u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4814 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,Z5308,Z1356,Z1356⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6802 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3203,Z7746,Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4951 u76 76) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R (R Z5454 u96 96) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z7020,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3505⟩,⟨⟨(R u79 Z747 79),Z5068,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1840 u44 44),(R (R Z5571 u90 90) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2745 113),Z7416,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4579 u100 100) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u82 Z1109 82),(R (R Z5225 u90 90) u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2102,(R (R Z5771 u100 100) u120 120),Z2102,Z2102⟩,⟨(R u127 Z3057 127),Z7646,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4855 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1395,(R (R Z5337 u90 90) u120 120),Z1395,Z1395⟩,⟨(R Z2344 u111 111),Z6849,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3265 63),Z7768,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4977 u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1525,Z5492,Z1525,Z1525⟩,⟨(R u113 Z2570 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3566⟩,⟨⟨(R u79 Z793 79),Z5086,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1927 38),(R (R Z5607 u96 96) u126 126),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2808 63),(R (R Z7505 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z903 82),(R Z5092 u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u38 Z1932 38),(R (R Z5616 u100 100) u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),(R (R Z7510 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4733 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1120 82),(R Z5231 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2116,(R Z5779 u100 100),Z2116,Z2116⟩,⟨Z3071,Z7651,Z3071,Z3071⟩⟩,⟨⟨(R Z405 u88 88),(R Z4864 u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1400,(R Z5349 u120 120),Z1400,Z1400⟩,⟨Z2351,(R (R Z6864 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3270 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4987 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5501,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2575 113),Z7107,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u81 81),(R Z5128 u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1977,(R (R Z5669 u100 100) u120 120),Z1977,Z1977⟩,⟨Z2912,(R (R Z7527 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4750 u76 76) u126 126),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1236,(R Z5266 u96 96),Z1236,Z1236⟩,⟨Z2154,(R (R Z5836 u120 120) u126 126),Z2154,Z2154⟩,⟨(R Z3120 u108 108),Z7690,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z455,(R (R Z4910 u76 76) u96 96),Z455,Z455⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5400 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2375,(R (R Z6949 u24 24) u88 88),Z2375,Z2375⟩,⟨Z3357,(R (R Z7835 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R (R Z5018 u76 76) u100 100) u120 120),Z702,Z702⟩,⟨Z1712,(R Z5525 u90 90),Z1712,Z1712⟩,⟨Z2645,Z7159,Z2645,Z2645⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4259 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1011 82),(R (R Z5156 u100 100) u126 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u38 Z2033 38),(R Z5725 u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2966,(R (R Z7549 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),(R Z4783 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,(R Z5295 u120 120),Z1295,Z1295⟩,⟨(R Z2185 u108 108),Z6721,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3182,(R (R Z7724 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z512,(R (R Z4936 u76 76) u126 126),Z512,Z512⟩,⟨Z1491,(R Z5429 u90 90),Z1491,Z1491⟩,⟨(R (R Z2501 u108 108) u111 111),Z6993,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3445⟩,⟨⟨Z723,(R (R Z5053 u76 76) u126 126),Z723,Z723⟩,⟨Z1817,(R (R Z5547 u90 90) u100 100),Z1817,Z1817⟩,⟨Z2700,(R (R Z7338 u44 44) u108 108),Z2700,Z2700⟩,Z3708⟩⟩,⟨⟨⟨Z160,(R Z4532 u96 96),Z160,Z160⟩,⟨(R Z1074 u81 81),Z5204,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2049,(R (R Z5749 u96 96) u126 126),Z2049,Z2049⟩,⟨(R u63 Z3019 63),Z7587,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4824 u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1371,(R Z5313 u90 90),Z1371,Z1371⟩,⟨Z2314,Z6819,Z2314,Z2314⟩,⟨(R u63 Z3238 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4962 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,(R (R Z5461 u96 96) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z7032,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3522⟩,⟨⟨(R u15 Z760 15),Z5073,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,(R (R Z5581 u90 90) u120 120),Z1886,Z1886⟩,⟨(R u38 Z2767 38),(R (R Z7492 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5103 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1936 38),Z5634,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2849 127),(R (R Z7514 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4737 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5236 u96 96),Z1129,Z1129⟩,⟨Z2130,(R (R Z5783 u100 100) u120 120),Z2130,Z2130⟩,⟨(R Z3095 u44 44),Z7665,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4879,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1404,(R (R Z5363 u96 96) u100 100),Z1404,Z1404⟩,⟨(R u38 Z2357 38),(R (R Z6875 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3274 63),Z7799,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R (R Z4991 u76 76) u96 96),Z671,Z671⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5506 u120 120),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 Z2597 49),Z7114,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3880,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z978,(R Z5137 u126 126),Z978,Z978⟩,⟨Z2004,(R Z5692 u126 126),Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R (R Z7532 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z281,(R Z4754 u90 90),Z281,Z281⟩,⟨Z1274,(R Z5271 u100 100),Z1274,Z1274⟩,⟨(R Z2162 u44 44),(R Z5844 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3124,Z7695,Z3124,Z3124⟩⟩,⟨⟨Z472,(R (R Z4918 u76 76) u120 120),Z472,Z472⟩,⟨Z1447,(R Z5409 u120 120),Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6958 u24 24) u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3395,(R (R Z7845 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z708,(R Z5032 u76 76),Z708,Z708⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5531 u90 90) u126 126),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2664,Z7168,Z2664,Z2664⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4380 u90 90) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5174,Z1025,Z1025⟩,⟨Z2037,(R Z5732 u96 96),Z2037,Z2037⟩,⟨Z2984,(R (R Z7556 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),(R Z4803 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R Z5300 u120 120),Z1304,Z1304⟩,⟨Z2189,(R (R Z6793 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3196,Z7732,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4942 u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),(R Z5443 u96 96),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2505 u108 108) u111 111),Z6999,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3460⟩,⟨⟨(R u15 Z731 15),Z5057,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1824,(R Z5559 u90 90),Z1824,Z1824⟩,⟨(R u113 Z2727 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3722⟩⟩,⟨⟨⟨Z166,(R Z4548 u96 96),Z166,Z166⟩,⟨Z1085,(R Z5212 u100 100),Z1085,Z1085⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5761 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3035 63),Z7639,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z380,(R Z4835 u120 120),Z380,Z380⟩,⟨Z1383,(R (R Z5329 u90 90) u96 96),Z1383,Z1383⟩,⟨Z2327,Z6839,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4966 u76 76) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1514,(R Z5469 u100 100),Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3538⟩,⟨⟨(R u15 Z764 15),(R Z5078 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5585 u90 90) u120 120) u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z7497 u24 24) u88 88),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R Z5110 u90 90),Z940,Z940⟩,⟨(R u38 Z1941 38),(R Z5652 u126 126),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2860,(R (R Z7518 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4741 u76 76) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,(R Z5247 u96 96),Z1168,Z1168⟩,⟨Z2136,(R (R (R Z5787 u100 100) u120 120) u126 126),Z2136,Z2136⟩,⟨Z3101,Z7677,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R Z4898 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,(R Z5371 u96 96),Z1408,Z1408⟩,⟨Z2361,(R (R Z6887 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3319,Z7817,Z3319,Z3319⟩⟩,⟨⟨Z690,(R (R Z5005 u76 76) u96 96),Z690,Z690⟩,⟨Z1659,(R (R Z5511 u90 90) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z7126,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z995 u24 24),(R (R Z5145 u96 96) u120 120),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2024 u111 111),(R (R Z5706 u120 120) u126 126),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2947 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z290,(R Z4773 u96 96),Z290,Z290⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5275 u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2171,(R (R Z5851 u120 120) u126 126),Z2171,Z2171⟩,⟨(R u63 Z3128 63),(R (R Z7707 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z484,(R (R Z4926 u76 76) u96 96),Z484,Z484⟩,⟨Z1465,(R (R Z5416 u120 120) u126 126),Z1465,Z1465⟩,⟨(R (R Z2400 u102 102) u126 126),Z6974,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3412,Z7852,Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z5038 u76 76),Z715,Z715⟩,⟨Z1770,(R (R Z5536 u90 90) u96 96),Z1770,Z1770⟩,⟨Z2670,(R (R Z7308 u24 24) u88 88),Z2670,Z2670⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4416 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1052,(R Z5186 u126 126),Z1052,Z1052⟩,⟨(R u38 Z2041 38),(R Z5736 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3005,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z340 79),Z4811,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1312 u18 18),Z5305,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2229,(R (R Z6797 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3200,Z7741,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R Z4948 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5451 u120 120),Z1501,Z1501⟩,⟨(R u113 Z2525 113),Z7012,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨(R u79 Z742 79),Z5065,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1831,(R Z5568 u90 90),Z1831,Z1831⟩,⟨(R u113 Z2738 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4568 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5221 u126 126),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2083,(R Z5766 u100 100),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z7643,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z392,(R Z4848 u126 126),Z392,Z392⟩,⟨(R Z1392 u95 95),(R Z5334 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z6844,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7765,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4972 u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1518,Z5489,Z1518,Z1518⟩,⟨(R u49 Z2549 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3557⟩,⟨⟨(R u15 Z768 15),Z5083,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R Z5604 u96 96),Z1923,Z1923⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z7502 u24 24) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R (R Z5114 u90 90) u126 126),Z950,Z950⟩,⟨(R u38 Z1946 38),(R (R Z5660 u96 96) u120 120),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2882 u24 24),(R (R Z7522 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z249,(R Z4746 u76 76),Z249,Z249⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5262 u96 96),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2144,(R Z5822 u126 126),Z2144,Z2144⟩,⟨Z3112,Z7686,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),(R Z4904 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5379 u100 100) u120 120),Z1412,Z1412⟩,⟨(R u38 Z2365 38),(R (R Z6932 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3325,(R (R Z7825 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z694,(R (R (R Z5011 u76 76) u96 96) u126 126),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5519 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z7133,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩⟩,⟨⟨⟨Z88,(R (R Z4084 u76 76) u100 100),Z88,Z88⟩,⟨(R u82 Z1000 82),(R Z5152 u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2029 u111 111),(R (R Z5713 u96 96) u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2956 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4779,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1289,(R Z5289 u120 120),Z1289,Z1289⟩,⟨Z2181,(R Z5866 u120 120),Z2181,Z2181⟩,⟨(R u127 Z3164 127),Z7714,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4932 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1471 u31 31),(R (R Z5421 u90 90) u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2478 u47 47),Z6980,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3434⟩,⟨⟨Z719,(R Z5047 u76 76),Z719,Z719⟩,⟨(R Z1812 u100 100),(R (R Z5540 u90 90) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3684⟩⟩,⟨⟨⟨Z146,(R Z4476 u100 100),Z146,Z146⟩,⟨Z1063,Z5196,Z1063,Z1063⟩,⟨(R u38 Z2045 38),(R (R Z5744 u96 96) u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3015 u90 90),(R (R Z7565 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4815 u90 90) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1364 u31 31),(R Z5309 u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6803 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3232 63),(R (R Z7749 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,(R (R Z4952 u76 76) u90 90),Z576,Z576⟩,⟨Z1505,(R Z5457 u96 96),Z1505,Z1505⟩,⟨(R u113 Z2530 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3510⟩,⟨⟨(R u79 Z748 79),Z5069,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1843 u44 44),(R (R Z5574 u90 90) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2750,Z7470,Z2750,Z2750⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4580 u100 100) u120 120),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1110,(R Z5227 u90 90),Z1110,Z1110⟩,⟨Z2108,(R Z5772 u100 100),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z401,(R (R Z4856 u96 96) u120 120),Z401,Z401⟩,⟨Z1396,(R Z5338 u90 90),Z1396,Z1396⟩,⟨(R Z2345 u111 111),(R (R Z6851 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3266 63),Z7774,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1534,(R Z5493 u126 126),Z1534,Z1534⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7093 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5087 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1928 38),(R Z5609 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2811 63),(R (R Z7506 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5095,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1933 38),Z5625,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2829,(R (R Z7511 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z213 1),(R Z4734 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1121 82),(R (R Z5232 u90 90) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2119,(R (R Z5780 u100 100) u120 120),Z2119,Z2119⟩,⟨Z3086,Z7657,Z3086,Z3086⟩⟩,⟨⟨Z406,(R (R Z4865 u100 100) u120 120),Z406,Z406⟩,⟨Z1401,(R Z5352 u96 96),Z1401,Z1401⟩,⟨(R u38 Z2353 38),Z6866,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3271 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4988 u76 76) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R Z5503 u120 120),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7108,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u81 81),Z5131,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1978,(R Z5670 u100 100),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z267 38),Z4751,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1259,(R (R Z5267 u96 96) u126 126),Z1259,Z1259⟩,⟨Z2155,(R Z5837 u126 126),Z2155,Z2155⟩,⟨(R Z3121 u108 108),(R (R Z7692 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z459,(R (R Z4911 u76 76) u100 100),Z459,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5401,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2378,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2378,Z2378⟩,⟨Z3392,(R (R Z7836 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z704,(R (R Z5019 u76 76) u100 100),Z704,Z704⟩,⟨(R u38 Z1723 38),(R Z5528 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2647,Z7162,Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4272 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1012 82),Z5165,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u38 Z2034 38),(R Z5728 u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2977,(R (R Z7550 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z315 15),(R Z4796 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,Z5296,Z1298,Z1298⟩,⟨(R Z2186 u108 108),Z6727,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3188,(R (R Z7725 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4938 u76 76) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1492,(R (R Z5430 u90 90) u126 126),Z1492,Z1492⟩,⟨(R (R Z2502 u108 108) u111 111),Z6994,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3452⟩,⟨⟨(R u15 Z726 15),(R (R Z5054 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1819,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2701 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3716⟩⟩,⟨⟨⟨Z161,(R Z4536 u96 96),Z161,Z161⟩,⟨(R Z1075 u81 81),(R Z5205 u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2050,(R (R Z5750 u96 96) u120 120),Z2050,Z2050⟩,⟨(R u63 Z3024 63),Z7614,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4825 u90 90) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1375,Z5320,Z1375,Z1375⟩,⟨(R Z2318 u47 47),Z6820,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3241 63),Z7755,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4963 u76 76) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1511,(R Z5462 u96 96),Z1511,Z1511⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7068 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3528⟩,⟨⟨(R u15 Z761 15),(R Z5074 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1891,(R Z5582 u90 90),Z1891,Z1891⟩,⟨Z2768,(R (R Z7494 u24 24) u88 88),Z2768,Z2768⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5104 u90 90) u96 96),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u38 Z1937 38),(R Z5635 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2850 127),(R (R Z7515 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4738 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R Z5237 u100 100),Z1148,Z1148⟩,⟨Z2133,(R Z5784 u100 100),Z2133,Z2133⟩,⟨(R Z3096 u44 44),(R (R Z7668 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4885,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R Z5366 u96 96),Z1405,Z1405⟩,⟨Z2358,(R (R Z6876 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3296 127),Z7801,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z677,(R (R Z4992 u76 76) u100 100),Z677,Z677⟩,⟨(R Z1629 u31 31),(R (R Z5507 u120 120) u126 126),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2598 49),Z7117,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R (R Z5138 u96 96) u100 100),Z979,Z979⟩,⟨Z2006,(R Z5702 u120 120),Z2006,Z2006⟩,⟨(R u113 Z2940 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,(R Z4757 u96 96),Z284,Z284⟩,⟨Z1277,(R Z5272 u100 100),Z1277,Z1277⟩,⟨Z2167,(R Z5847 u120 120),Z2167,Z2167⟩,⟨(R u63 Z3125 63),Z7698,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z475,(R Z4921 u76 76),Z475,Z475⟩,⟨Z1452,(R Z5412 u120 120),Z1452,Z1452⟩,⟨(R Z2397 u126 126),Z6960,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3397,(R (R Z7846 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z711,(R (R Z5033 u76 76) u120 120),Z711,Z711⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5532 u90 90) u96 96) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,Z7169,Z2665,Z2665⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4381 u90 90) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R Z5175 u120 120),Z1046,Z1046⟩,⟨Z2038,(R Z5733 u96 96),Z2038,Z2038⟩,⟨Z2989,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z331 79),Z4806,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R Z5302 u126 126),Z1307,Z1307⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6794 u24 24) u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3197,Z7734,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R Z4944 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),(R Z5444 u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2513 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3464⟩,⟨⟨(R u15 Z732 15),(R Z5059 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1825,(R Z5562 u90 90),Z1825,Z1825⟩,⟨(R u113 Z2731 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩⟩,⟨⟨⟨Z167,(R (R Z4552 u96 96) u126 126),Z167,Z167⟩,⟨Z1086,Z5215,Z1086,Z1086⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5763 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u63 Z3037 63),Z7640,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z383,Z4836,Z383,Z383⟩,⟨(R Z1388 u95 95),(R (R Z5330 u90 90) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2328,Z6840,Z2328,Z2328⟩,⟨(R u127 Z3250 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4967 u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,(R Z5471 u100 100),Z1515,Z1515⟩,⟨(R u49 Z2544 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540⟩,⟨⟨(R u15 Z765 15),Z5080,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R (R Z5586 u90 90) u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2801 u120 120) u126 126),(R (R Z7498 u24 24) u88 88),(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z5111 u90 90),Z941,Z941⟩,⟨(R u38 Z1942 38),(R (R Z5653 u96 96) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2871,(R (R Z7519 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z239 65),(R Z4743 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1174,(R Z5257 u126 126),Z1174,Z1174⟩,⟨Z2141,(R (R Z5788 u100 100) u126 126),Z2141,Z2141⟩,⟨Z3106,(R (R Z7680 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),(R Z4900 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R Z5372 u96 96) u126 126),Z1409,Z1409⟩,⟨(R u38 Z2362 38),Z6889,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3320,Z7819,Z3320,Z3320⟩⟩,⟨⟨Z691,(R (R Z5008 u76 76) u96 96),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z7127,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z3934 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5147 u96 96) u126 126),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2025 u111 111),(R (R Z5709 u96 96) u100 100),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2952 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4774 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5276 u100 100) u126 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2172,(R Z5860 u120 120),Z2172,Z2172⟩,⟨(R u63 Z3140 63),Z7708,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z492,(R (R Z4927 u76 76) u100 100),Z492,Z492⟩,⟨Z1467,(R Z5417 u126 126),Z1467,Z1467⟩,⟨Z2454,Z6975,Z2454,Z2454⟩,Z3418⟩,⟨⟨Z716,(R (R Z5039 u76 76) u120 120),Z716,Z716⟩,⟨Z1782,(R (R Z5537 u90 90) u96 96),Z1782,Z1782⟩,⟨Z2671,(R (R Z7309 u24 24) u88 88),Z2671,Z2671⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4428 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1053,(R Z5189 u126 126),Z1053,Z1053⟩,⟨(R u38 Z2042 38),(R (R Z5737 u96 96) u126 126),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z3012 u126 126),(R (R Z7562 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4812 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5306 u126 126),Z1341,Z1341⟩,⟨Z2230,(R (R Z6799 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3201,(R (R Z7743 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4949 u76 76) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,Z5452,Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z7014,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3500⟩,⟨⟨(R u79 Z743 79),Z5066,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1834,(R (R Z5569 u90 90) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4572 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1107 82),(R Z5222 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2084,(R (R Z5767 u100 100) u126 126),Z2084,Z2084⟩,⟨(R u127 Z3051 127),Z7644,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z394,(R (R Z4849 u96 96) u100 100),Z394,Z394⟩,⟨(R Z1393 u95 95),(R Z5335 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2342 u111 111),Z6845,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7766,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z643,(R (R Z4975 u76 76) u90 90),Z643,Z643⟩,⟨Z1519,Z5490,Z1519,Z1519⟩,⟨(R u113 Z2568 113),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3560⟩,⟨⟨(R u79 Z786 79),Z5084,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1925 38),(R (R Z5605 u96 96) u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z7503 u24 24) u88 88),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,(R Z5116 u96 96),Z951,Z951⟩,⟨(R u38 Z1948 38),(R (R Z5662 u96 96) u126 126),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2883 u24 24),(R (R Z7523 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4747 u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5263 u96 96),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2145,(R Z5827 u126 126),Z2145,Z2145⟩,⟨Z3115,Z7687,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R Z4905 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R (R Z5381 u100 100) u126 126),Z1413,Z1413⟩,⟨(R u38 Z2366 38),(R (R Z6946 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3327,(R (R Z7826 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z695,(R (R Z5013 u76 76) u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5520 u90 90) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z7136,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4148 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R Z5153 u100 100),Z1004,Z1004⟩,⟨Z2030,(R (R (R Z5714 u96 96) u100 100) u120 120),Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4780,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1291,Z5290,Z1291,Z1291⟩,⟨Z2182,(R Z5869 u120 120),Z2182,Z2182⟩,⟨(R u127 Z3165 127),Z7715,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4933 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R Z5424 u90 90),Z1478,Z1478⟩,⟨(R (R Z2479 u44 44) u47 47),Z6982,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3436⟩,⟨⟨Z720,(R (R Z5050 u76 76) u126 126),Z720,Z720⟩,⟨(R Z1813 u100 100),(R (R (R Z5541 u90 90) u96 96) u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7316 u24 24) u88 88),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3686⟩⟩,⟨⟨⟨Z152,(R (R Z4516 u96 96) u100 100),Z152,Z152⟩,⟨Z1064,(R Z5197 u96 96),Z1064,Z1064⟩,⟨(R u38 Z2046 38),(R (R Z5746 u96 96) u126 126),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z7566 u24 24) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z353,(R (R Z4816 u90 90) u100 100),Z353,Z353⟩,⟨(R Z1366 u31 31),(R Z5310 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6804 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3233 63),Z7751,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,(R Z4954 u76 76),Z579,Z579⟩,⟨Z1506,(R Z5458 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2531 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),(R Z5070 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5577 u90 90),Z1871,Z1871⟩,⟨Z2753,(R (R Z7489 u24 24) u88 88),Z2753,Z2753⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4584 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R Z5228 u90 90),Z1111,Z1111⟩,⟨Z2110,(R (R Z5773 u100 100) u126 126),Z2110,Z2110⟩,⟨(R u127 Z3062 127),Z7648,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4857 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1397,(R (R Z5339 u90 90) u126 126),Z1397,Z1397⟩,⟨(R Z2347 u111 111),Z6853,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3267 63),(R (R Z7777 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4980 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5496 u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2572 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5088 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),(R Z5610 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5099 u120 120),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1934 38),Z5628,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),(R (R Z7512 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4735 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R Z5233 u90 90),Z1122,Z1122⟩,⟨Z2121,(R Z5781 u100 100),Z2121,Z2121⟩,⟨Z3093,Z7660,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4867 u100 100) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,Z5356,Z1402,Z1402⟩,⟨Z2354,(R (R Z6869 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3272 63),Z7792,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4989 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1618,Z5504,Z1618,Z1618⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7112,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),Z5134,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2001 u47 47),(R (R Z5671 u100 100) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2921 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,Z4752,Z275,Z275⟩,⟨Z1260,(R Z5269 u100 100),Z1260,Z1260⟩,⟨Z2156,(R Z5840 u120 120),Z2156,Z2156⟩,⟨(R Z3122 u108 108),Z7693,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z462,(R Z4914 u76 76),Z462,Z462⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5402 u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2381,(R (R Z6955 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3393,Z7839,Z3393,Z3393⟩⟩,⟨⟨Z705,(R (R (R Z5020 u76 76) u100 100) u126 126),Z705,Z705⟩,⟨Z1736,(R (R Z5529 u90 90) u120 120),Z1736,Z1736⟩,⟨Z2652,(R (R Z7165 u44 44) u108 108),Z2652,Z2652⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4276 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R Z5169 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2035,(R (R Z5729 u96 96) u120 120),Z2035,Z2035⟩,⟨Z2978,(R (R Z7551 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z318 15),Z4801,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1300,(R Z5297 u126 126),Z1300,Z1300⟩,⟨Z2187,Z6729,Z2187,Z2187⟩,⟨Z3194,(R (R Z7726 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z517 15),(R Z4939 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1494 u95 95),(R Z5432 u96 96),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z6996 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3456⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5055 u76 76) u120 120) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1821,(R (R Z5549 u90 90) u100 100),Z1821,Z1821⟩,⟨(R u49 Z2707 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩⟩,⟨⟨⟨Z164,(R Z4540 u96 96),Z164,Z164⟩,⟨Z1076,(R Z5207 u126 126),Z1076,Z1076⟩,⟨Z2065,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2065,Z2065⟩,⟨(R u63 Z3025 63),(R (R Z7626 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4827 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1381,(R Z5327 u90 90),Z1381,Z1381⟩,⟨(R Z2319 u47 47),Z6826,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7758,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4964 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1512,(R (R Z5463 u96 96) u126 126),Z1512,Z1512⟩,⟨Z2541,(R (R Z7082 u24 24) u88 88),Z2541,Z2541⟩,Z3531⟩,⟨⟨(R u15 Z762 15),Z5075,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R (R Z5583 u90 90) u126 126),Z1911,Z1911⟩,⟨(R u38 Z2769 38),(R (R Z7495 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5105 u90 90) u100 100),Z917,Z917⟩,⟨(R u38 Z1938 38),Z5636,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2852 127),(R (R Z7516 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4739 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5244 u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2134,(R (R Z5785 u100 100) u126 126),Z2134,Z2134⟩,⟨(R Z3097 u44 44),Z7669,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z429,(R Z4886 u120 120),Z429,Z429⟩,⟨Z1406,(R Z5369 u96 96),Z1406,Z1406⟩,⟨(R u38 Z2359 38),(R (R Z6877 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3317,(R (R Z7810 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z688,(R (R Z5001 u76 76) u126 126),Z688,Z688⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5508 u126 126),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2610 49),Z7121,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5141 u96 96),Z980,Z980⟩,⟨Z2007,(R Z5704 u126 126),Z2007,Z2007⟩,⟨(R u113 Z2943 113),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z285,(R Z4767 u126 126),Z285,Z285⟩,⟨Z1280,(R Z5273 u100 100),Z1280,Z1280⟩,⟨Z2168,(R Z5849 u126 126),Z2168,Z2168⟩,⟨(R u63 Z3126 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z478,(R (R Z4923 u76 76) u90 90),Z478,Z478⟩,⟨Z1455,(R Z5414 u126 126),Z1455,Z1455⟩,⟨(R (R Z2398 u102 102) u126 126),Z6971,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3399,(R (R Z7848 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z712,(R (R Z5035 u76 76) u126 126),Z712,Z712⟩,⟨(R Z1763 u102 102),(R (R Z5534 u90 90) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,(R (R Z7293 u24 24) u88 88),Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4383 u90 90) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,(R Z5177 u126 126),Z1048,Z1048⟩,⟨Z2039,(R Z5734 u96 96),Z2039,Z2039⟩,⟨Z2990,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z334 79),Z4809,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1310 u18 18),Z5303,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6795 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3198,(R (R Z7736 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),(R Z4945 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1499 u95 95),Z5449,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2519 49),Z7009,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3465⟩,⟨⟨(R u15 Z735 15),(R Z5062 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R (R Z5563 u90 90) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2732 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩⟩,⟨⟨⟨Z173,(R Z4560 u100 100),Z173,Z173⟩,⟨Z1096,Z5218,Z1096,Z1096⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5764 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3045 127),Z7641,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z386,(R Z4837 u126 126),Z386,Z386⟩,⟨(R Z1389 u95 95),(R Z5332 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2329,Z6841,Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R (R Z5472 u100 100) u126 126),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3553⟩,⟨⟨(R u15 Z766 15),Z5081,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R (R Z5598 u96 96) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7499 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,(R (R Z5112 u90 90) u120 120),Z948,Z948⟩,⟨(R u38 Z1943 38),(R Z5656 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2880,(R (R Z7520 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z244,(R Z4744 u76 76),Z244,Z244⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5258 u96 96) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2142,Z5819,Z2142,Z2142⟩,⟨Z3108,Z7683,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4902 u120 120) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5375 u100 100),Z1410,Z1410⟩,⟨(R u38 Z2363 38),(R (R Z6896 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3321,(R (R Z7823 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z692,(R (R (R Z5009 u76 76) u96 96) u120 120),Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z7131,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4008 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z998 82),(R Z5149 u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2027 u111 111),(R (R Z5710 u96 96) u100 100),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2953 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4777,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5285,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2179,(R Z5862 u126 126),Z2179,Z2179⟩,⟨(R u127 Z3162 127),Z7710,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z503,(R Z4929 u76 76),Z503,Z503⟩,⟨(R Z1468 u31 31),(R Z5419 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2475 u44 44) u47 47),(R (R Z6977 u44 44) u108 108),(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,Z3420⟩,⟨⟨Z717,(R Z5040 u76 76),Z717,Z717⟩,⟨Z1788,(R (R Z5538 u90 90) u96 96),Z1788,Z1788⟩,⟨Z2682,(R (R Z7312 u24 24) u88 88),Z2682,Z2682⟩,Z3677⟩⟩,⟨⟨⟨Z139,(R Z4432 u100 100),Z139,Z139⟩,⟨Z1057,(R Z5190 u120 120),Z1057,Z1057⟩,⟨(R u38 Z2043 38),(R (R Z5742 u96 96) u126 126),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7563 u24 24) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4813 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R Z5307 u120 120),Z1355,Z1355⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3202,Z7744,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z557 79),(R Z4950 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R Z5453 u126 126),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3501⟩,⟨⟨(R u79 Z744 79),Z5067,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1837,(R Z5570 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2744 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4577 u100 100) u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u82 Z1108 82),(R (R Z5224 u90 90) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2096,(R Z5770 u100 100),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7645,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z397,(R Z4852 u96 96),Z397,Z397⟩,⟨Z1394,(R Z5336 u90 90),Z1394,Z1394⟩,⟨(R Z2343 u111 111),Z6846,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3264,Z7767,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R Z5491 u120 120),Z1520,Z1520⟩,⟨(R u113 Z2569 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3561⟩,⟨⟨(R u79 Z788 79),(R Z5085 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1926 38),(R Z5606 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2806,(R (R Z7504 u24 24) u88 88),Z2806,Z2806⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3874,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z960,(R Z5117 u100 100),Z960,Z960⟩,⟨(R u38 Z1949 38),(R Z5665 u100 100),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2884 u24 24),(R (R Z7524 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z261,(R (R Z4748 u76 76) u120 120),Z261,Z261⟩,⟨(R Z1181 u95 95),(R Z5264 u96 96),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2146,(R Z5829 u120 120),Z2146,Z2146⟩,⟨(R Z3118 u108 108),Z7688,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4906 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,Z5390,Z1414,Z1414⟩,⟨Z2367,(R (R Z6947 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3351,Z7828,Z3351,Z3351⟩⟩,⟨⟨Z696,(R (R Z5014 u76 76) u100 100),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5521 u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4152 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z5154 u100 100) u120 120),Z1005,Z1005⟩,⟨(R u38 Z2031 38),(R (R Z5715 u96 96) u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2961,(R (R Z7544 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z300,(R Z4781 u120 120),Z300,Z300⟩,⟨Z1292,Z5293,Z1292,Z1292⟩,⟨(R Z2183 u108 108),(R (R Z5870 u120 120) u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3166 127),Z7717,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4934 u76 76) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1480,(R Z5427 u90 90),Z1480,Z1480⟩,⟨Z2494,Z6984,Z2494,Z2494⟩,Z3437⟩,⟨⟨Z721,(R (R Z5051 u76 76) u120 120),Z721,Z721⟩,⟨(R Z1814 u100 100),(R (R Z5543 u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7318 u24 24) u88 88),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3697⟩⟩,⟨⟨⟨Z158,(R Z4524 u96 96),Z158,Z158⟩,⟨(R Z1070 u81 81),(R Z5198 u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2047,(R (R Z5747 u96 96) u120 120),Z2047,Z2047⟩,⟨(R (R Z3017 u90 90) u126 126),Z7567,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4822 u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,(R (R Z5311 u120 120) u126 126),Z1369,Z1369⟩,⟨(R Z2241 u111 111),(R (R Z6805 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3234 63),Z7752,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,(R (R Z4955 u76 76) u96 96),Z586,Z586⟩,⟨Z1507,(R Z5459 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5071,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 Z1873 38),(R (R Z5578 u90 90) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2755,(R (R Z7490 u24 24) u88 88),Z2755,Z2755⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4585 u100 100) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1112,(R Z5229 u90 90),Z1112,Z1112⟩,⟨Z2113,(R (R Z5776 u100 100) u120 120),Z2113,Z2113⟩,⟨(R u127 Z3063 127),Z7649,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4858 u96 96) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1398,(R Z5341 u96 96),Z1398,Z1398⟩,⟨Z2348,(R (R Z6858 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z7779,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4981 u76 76) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z5497,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2573 113),Z7096,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5090,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1930 38),(R Z5613 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2815 63),(R (R Z7508 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25425 ok25425)
