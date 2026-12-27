import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 7969822179145682452492) (lf 57349)) (node (lf 1826977) (lf 9298239956233342550032) (lf 909828285167910968) (lf 1826977)) (node (lf 118211393151111) (lf 918839889314185270) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057873101) (lf 972882534281707562) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79791760605869319544422404) (lf 95668450738200) (lf 972858889278554132) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 138552156323864) (lf 1062958370958999622) (lf 11745452171)) (node (lf 44535523123217) (lf 1135020364117164104) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577781975) (lf 108864469598278) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 107214598111286) (lf 115454224334884) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 9298239962830412316700) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 74773166686216) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 630578719991365640) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846089) (lf 1134986279256260624) (lf 7748542329347709157414) (lf 48932092846089)) (node (lf 102816351084699) (lf 7084360467899201519662) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 945837291984273428) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 945830694041911304) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7969939272735994298380) (lf 1204363)) (node (lf 4362346513) (lf 4832165912) (lf 990893080876646456) (lf 4362346513)) (node (lf 12101460469257547055112) (lf 1008911882130030650) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449960495) (lf 882806688410271800) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 783715955829489692) (lf 972858889278717972) (lf 9597722763)) (node (lf 11745452199) (lf 927827290380107804) (lf 1062970465587003472) (lf 11745452199)) (node (lf 1089990970752647314) (lf 981902380201885782) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 1004423676739420234) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 981890282822516800) (lf 972888576092618788) (lf 5570207763)) (node (lf 101167217918100) (lf 1135006070465789992) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675162) (lf 1004384090159480844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 8707529810309797806088) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 981863889644093456) (lf 882798990822244394) (lf 14698127515)) (node (lf 68723839311925) (lf 1008926174976098350) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 122607894986788) (lf 7852630117) (lf 7852630117)) (node (lf 3522863) (lf 891787500795248648) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 747678906030800916) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 1080962874132037656) (lf 972892974139195452) (lf 10773132748219717271556)) (node (lf 8634058124478226456770) (lf 963875879145504832) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657386792662171728) (lf 122609640030268) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1206980094170578948) (lf 105564055535656) (lf 909818389160312868) (lf 1206980094170578948)) (node (lf 1466419) (lf 918834390011133980) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 9298239990318203011150) (lf 5973254165) (lf 5973254165)) (node (lf 68727329235005) (lf 14966227024) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 29138736029715) (lf 138549404860488) (lf 765703201487142950) (lf 29138736029715)) (node (lf 101717107859607) (lf 105557948629032) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890863261) (lf 945832893937762316) (lf 123709890863261) (lf 123709890863261)) (node (lf 3260685) (lf 747672308961034248) (lf 3260685) (lf 3260685))) (node (node (lf 85837127537679366701088780) (lf 837748700360425488) (lf 990889780730888242) (lf 85837127537679366701088780)) (node (lf 35738222010401) (lf 7896071253637961613364) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892519) (lf 118753631862820) (lf 1892519) (lf 1892519)) (node (lf 3408193) (lf 8707854069482969071624) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 15033720899) (lf 801722105317441556) (lf 11208351879)) (node (lf 1035927981061849222) (lf 112163071459352) (lf 1062957271447371844) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 8855401031261475225664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 945863686705791044) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 837765199141748782) (lf 972875381952888868) (lf 1140973579)) (node (lf 133603213631667) (lf 1080949679992668188) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 860268901815189512) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 118755041206360) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 1135026963804553306) (lf 828753598686363686) (lf 1237015)) (node (lf 35737953542185) (lf 15034056744) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 1004396185324437524) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 7969795155348894924808) (lf 3522841) (lf 3522841))) (node (node (lf 990878240020267148) (lf 927853683088670736) (lf 1062950674377441336) (lf 990878240020267148)) (node (lf 1663171) (lf 1080976072835465268) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1004410480183771174) (lf 16040960235) (lf 16040960235)) (node (lf 3375433) (lf 945832893064970252) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 90119) (lf 3408215) (lf 990868890009960460) (lf 90119)) (node (lf 1826971) (lf 837755296490422296) (lf 972878680488017976) (lf 1826971)) (node (lf 1035945575395639430) (lf 963870381587365942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091597) (lf 122606955954218) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79174032212100) (lf 107215269134360) (lf 7305793440084505690132) (lf 79174032212100)) (node (lf 15771984011) (lf 981902372551442456) (lf 972886378948526150) (lf 15771984011)) (node (lf 1513254010252492816) (lf 1135024762163740744) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023609) (lf 972886377539240006) (lf 2023609) (lf 2023609))) (node (node (lf 10035389073414974177288) (lf 1135007172595253302) (lf 7785119780) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 927837185984806952) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825607806998102042) (lf 1004418174752014344) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067569) (lf 666607514057605128) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252196339615170568) (lf 7084252365015470014480) (lf 1062940778772955174) (lf 84628054252196339615170568)) (node (lf 855786745484361882) (lf 1008905284254859310) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 990873288258060308) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 74774575808520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3342691) (lf 747678904554389524) (lf 1597587)) (node (lf 12953329809) (lf 119852807553048) (lf 945863679390810172) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 1080966172667084858) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 101161445752888) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 7969939277134040809492) (lf 11476787339)) (node (lf 16040452263) (lf 918829991964557340) (lf 8707836095766389784658) (lf 16040452263)) (node (lf 7852466259) (lf 123159933714522) (lf 7852466259) (lf 7852466259)) (node (lf 16846250203) (lf 122609103437898) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 1080969474624847936) (lf 129749620490276) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 112162400288808) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 860285394758287372) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 828737101985251336) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 6641611572038928285712) (lf 891806192492920874) (lf 14698111115)) (node (lf 11658900736126696767540) (lf 918834391621746740) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852564517) (lf 107758515421220) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 909801899304763400) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7969741118750436147220) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 100060390408216) (lf 1062970465587003452) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 1135012667535720512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 129755190755388) (lf 16175194349) (lf 16175194349))) (node (node (lf 13758472331) (lf 13691543592) (lf 1062940778772611108) (lf 13758472331)) (node (lf 63225878470707) (lf 1008908581581832220) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852498965) (lf 1080987070233444438) (lf 7852498965) (lf 7852498965)) (node (lf 114852675792889672121417788) (lf 990907373118521426) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893637) (lf 138552156643452) (lf 765703203903062054) (lf 1677893637)) (node (lf 7010591510958326464662) (lf 981890277923356712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197264028) (lf 990868890211549196) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3408145) (lf 7969741112153366380552) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 918839886764048400) (lf 891810590539431986) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 9298023803242437673012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 122610311200804) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 6124985642184786214924) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 107212047712272) (lf 7453313349478921994260) (lf 13356032135)) (node (lf 31338833174537) (lf 13690798104) (lf 8707809066472044118084) (lf 31338833174537)) (node (lf 1695823) (lf 1135030264285593664) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 1004421477313478724) (lf 8389566565) (lf 8389566565))) (node (node (lf 3154239499) (lf 112161864310830) (lf 882806686598234148) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 981896879422521372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191327264458147414166) (lf 74773166325768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 909407) (lf 120959097798748) (lf 909407) (lf 909407))) (node (node (lf 5838659603) (lf 1135039058432458864) (lf 91264834306086) (lf 5838659603)) (node (lf 11511056563710617616424) (lf 981897974504865832) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1013431976714764448) (lf 105013293056020) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 7305739390291907379208) (lf 3440925) (lf 3440925))) (node (node (lf 270351) (lf 1080976070419546128) (lf 882806687403638840) (lf 270351)) (node (lf 125358017388738) (lf 9298086853637220974644) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943819) (lf 945860936248999974) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 6789149493632830849036) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 882782500563746828) (lf 1138821)) (node (lf 1826959) (lf 123155771523096) (lf 7969939296925250109496) (lf 1826959)) (node (lf 40136939708425) (lf 927853685638807606) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 1004410480989077554) (lf 15906676941) (lf 15906676941))) (node (node (lf 9664798852) (lf 117658683621400) (lf 8117450179329202356244) (lf 9664798852)) (node (lf 15906201741) (lf 131956428636184) (lf 111058459689034) (lf 15906201741)) (node (lf 50033618214931) (lf 131956428636232) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753998905528) (lf 1062958370959122502) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 9731956877) (lf 123157785894970) (lf 972885277557686308) (lf 9731956877)) (node (lf 64325524299813) (lf 864790088797028392) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139083) (lf 1004423672310235144) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050865) (lf 666607515668217864) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 8855139796094808195088) (lf 8707854085975643488294) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 918839888777314350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 105013293514772) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 7748515291257270468616) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 882786895388770324) (lf 1409359877)) (node (lf 1335331) (lf 112161863352344) (lf 107759924707388) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 123158994042938) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 101162855161912) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 972858891157831700) (lf 13624500363)) (node (lf 1433745) (lf 7084360458003596869660) (lf 990910673062690904) (lf 1433745)) (node (lf 6241804309) (lf 1135039061183922288) (lf 6241804309) (lf 6241804309)) (node (lf 2072701) (lf 122610042732624) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 13690798115) (lf 990910671452045348) (lf 14161191059)) (node (lf 65424767508519) (lf 1080963973643681832) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567320846287716380) (lf 882782499154460684) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3178761) (lf 74772159692808) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 7600869285471334072336) (lf 8117540263416377835562) (lf 15944730714125)) (node (lf 516155) (lf 7084387492795500675124) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 111063492804644) (lf 15906676933) (lf 15906676933)) (node (lf 3277113) (lf 1062924286098538504) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3416479) (lf 765693304540315668) (lf 1105927)) (node (lf 56628540203047) (lf 1080963973643681816) (lf 7748524331441874059332) (lf 56628540203047)) (node (lf 130306960629963) (lf 123158994092096) (lf 130306960629963) (lf 130306960629963)) (node (lf 1990771) (lf 1004411581708681284) (lf 1990771) (lf 1990771))) (node (node (lf 112710479126669) (lf 119857706909736) (lf 93463857414180) (lf 112710479126669)) (node (lf 92487031301390908245950482) (lf 918839887569354780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 1135039062526099568) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754468946156) (lf 115456506323026) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 99516339626131) (lf 1080977173353726030) (lf 8707664934791293583398) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 13690798120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232406172) (lf 105012756643852) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3522833) (lf 6789167505832317108232) (lf 3522833) (lf 3522833))) (node (node (lf 88521223348365) (lf 1008911879311458320) (lf 972875383832248370) (lf 88521223348365)) (node (lf 17248559289) (lf 981883680853655604) (lf 17248559289) (lf 17248559289)) (node (lf 16108011748) (lf 7785406500) (lf 16108011748) (lf 16108011748)) (node (lf 3227973) (lf 666609716033650700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541129293831) (lf 864780748316999696) (lf 8117396136133673811988) (lf 22541129293831)) (node (lf 1400875) (lf 15032975384) (lf 972885279436898372) (lf 1400875)) (node (lf 131405532717255) (lf 119860458373192) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986798647) (lf 1062957277017636932) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956871) (lf 1080959579020197934) (lf 945857082320945188) (lf 9731956871)) (node (lf 31339638579237) (lf 7896134290838605381660) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 105012487749640) (lf 1777753) (lf 1777753)) (node (lf 2105583) (lf 129750157590623) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 864770297587499024) (lf 91267250225190) (lf 12282159239)) (node (lf 12416639157) (lf 123159664312360) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 1004410478975811604) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 7969822176946659196936) (lf 3359007) (lf 3359007))) (node (node (lf 778267) (lf 9298086833846011674640) (lf 8707746009480191049784) (lf 778267)) (node (lf 1630279) (lf 1008926175378751540) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 105014501474342) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 747674509326467084) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 972854491232206860) (lf 1138823)) (node (lf 2214830097) (lf 98959536488472) (lf 8117540271112959230008) (lf 2214830097)) (node (lf 48933703852101) (lf 1008926175512969270) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211051) (lf 105015306780722) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 138549404860440) (lf 7969885233938512265236) (lf 5033271307)) (node (lf 25841409253391) (lf 837755296490520604) (lf 115456506216528) (lf 25841409253391)) (node (lf 133605092909203) (lf 981897982155374670) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332411) (lf 111057050402890) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805715081) (lf 112163273834560) (lf 972886377069330468) (lf 10805715081)) (node (lf 93091568025198314593337364) (lf 963869282075574312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855771) (lf 74774576095240) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105569) (lf 666607517010395144) (lf 2105569) (lf 2105569))) (node (node (lf 85232590957988797898440714) (lf 864770297587630096) (lf 7231952432688632627242) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 1080959575597318190) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 105014769303588) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 882780301540491272) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 972858889278357524) (lf 2483134469)) (node (lf 417827) (lf 112162266054680) (lf 118753162035260) (lf 417827)) (node (lf 129207314784459) (lf 1135030263882940474) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 122608700391484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 95668450738216) (lf 801731996492808228) (lf 9887580933094851559428)) (node (lf 1581201) (lf 1008905283046899740) (lf 1581201) (lf 1581201)) (node (lf 6241853509) (lf 9298122896727891165262) (lf 6241853509) (lf 6241853509)) (node (lf 70926889558077) (lf 129755190755408) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161240211) (lf 15033720904) (lf 6789167522324991524902) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 112162668757032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766861) (lf 909832137485139980) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326217) (lf 1062924286098178056) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 8855247882485865283600) (lf 828760195756130354) (lf 51129237020685)) (node (lf 1564859) (lf 9297996781644673400884) (lf 1564859) (lf 1564859)) (node (lf 13208400242012120989734) (lf 115461539381284) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244349) (lf 945830696323792904) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 801722101559345172) (lf 9597689991)) (node (lf 127005875364007) (lf 112162668757016) (lf 7969903274725300846660) (lf 127005875364007)) (node (lf 121509793800333) (lf 1008919579114192960) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255332403) (lf 107757508788287) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758472325) (lf 131954482479144) (lf 97860561813540) (lf 13758472325)) (node (lf 133602945179827) (lf 112160655605788) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415315) (lf 118760074371160) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468831452) (lf 1062968272133914712) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 98966516703378) (lf 1080981571400237142) (lf 828753596270444582) (lf 98966516703378)) (node (lf 31339772813337) (lf 131948912115752) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 81370236092436) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 6789203534629336137736) (lf 3408153) (lf 3408153))) (node (node (lf 720662262378037388) (lf 981863889644355600) (lf 101160438956088) (lf 720662262378037388)) (node (lf 614467) (lf 927853685504589876) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 860288695038050342) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 828739301008506892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926082057) (lf 1080971122617221136) (lf 891794094777925652) (lf 40134926082057)) (node (lf 10994736881380318601250) (lf 117661435084824) (lf 7748542346939895201862) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 963883575726948424) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023639) (lf 107759924928580) (lf 2023639) (lf 2023639))) (node (node (lf 13892706443) (lf 1135006073083625524) (lf 107756703416356) (lf 13892706443)) (node (lf 33538661834773) (lf 1008923974744850460) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973286937) (lf 891787499385962504) (lf 5973286937) (lf 5973286937)) (node (lf 2056431) (lf 6789032397843495747592) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 963849490866044944) (lf 8117450189224807006246) (lf 13745439023113)) (node (lf 1531963) (lf 138553498501160) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 882780298319200264) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 8855419019271705673744) (lf 7969885253729721565240) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1135030263480287284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639371844329750628) (lf 882798991828877354) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490127) (lf 801717707270930444) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 8117396131735627300876) (lf 90117)) (node (lf 1269911) (lf 85764591550488) (lf 7969903268128231079992) (lf 1269911)) (node (lf 1035945575865442498) (lf 1008911881861595190) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 1004423674591936554) (lf 16980484331) (lf 16980484331))) (node (node (lf 79791760605869320014209030) (lf 100066497314840) (lf 990873288056471572) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 963883575726948376) (lf 108859436433478) (lf 15772016811)) (node (lf 62127843434513) (lf 981902372551442504) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 108858027147334) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 981884785264377910) (lf 118753161871396) (lf 1187857)) (node (lf 33538930286629) (lf 810743593928343592) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 122604673957896) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 7969624018563054534664) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 702640709391581200) (lf 8707773021182350671910) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 810743595270570030) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1004418175557320724) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 972852292208787464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3514795) (lf 945832895347048460) (lf 1335435)) (node (lf 10805813393) (lf 13690535960) (lf 1062950674914705464) (lf 10805813393)) (node (lf 12101460473106039095304) (lf 8855301948771138011194) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449927727) (lf 1004410481391730744) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 819744752848519196) (lf 990873288056635412) (lf 10403029131)) (node (lf 11745452175) (lf 123155771621404) (lf 120954064437328) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 123159665279062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 1062960575552520266) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 981891934036115520) (lf 115454224498724) (lf 3422773267)) (node (lf 101167217918100) (lf 837769590141796392) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029609626) (lf 105012755988492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 666607519426314248) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 123154966315024) (lf 7969876238833885413418) (lf 12550627475)) (node (lf 68723839311901) (lf 6863008549512073887796) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 12818284580) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 909801896888844296) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 7231871355800711905300) (lf 9463472261)) (node (lf 10773348927599102173218) (lf 1135006070465789976) (lf 115456506216508) (lf 10773348927599102173218)) (node (lf 8043708269824413548682) (lf 981890277923422272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242064) (lf 118760074313788) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1206980094371930116) (lf 107215269134376) (lf 91264834125860) (lf 1206980094371930116)) (node (lf 32439284441139) (lf 7084387479601361141788) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852466197) (lf 1008926177660452950) (lf 7852466197) (lf 7852466197)) (node (lf 68726792364093) (lf 972892981051457618) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677893651) (lf 117661435715670) (lf 7748398214159633039398) (lf 1677893651)) (node (lf 135802102669479) (lf 112163071459368) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1004418175020449804) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 1008908580776525840) (lf 97864319991858) (lf 85837127663781805736280084)) (node (lf 70922862567481) (lf 8043645206227906461748) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040911047) (lf 122610042732580) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 990866692597579784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 107212047581200) (lf 828743699323617300) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 123158187737112) (lf 107759924805700) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 1008926176184057920) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315699) (lf 945863680263340100) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 864786796906020910) (lf 990889780730806308) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 1134992876326420508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 122610042962008) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 131956429054064) (lf 882796790993616934) (lf 3691192343)) (node (lf 35737953542169) (lf 131955086458920) (lf 35737953542169) (lf 35737953542169)) (node (lf 141302345474265) (lf 860285395295158292) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277083) (lf 801715508247674888) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489035404) (lf 963882480107700240) (lf 101162854875192) (lf 990879889489035404)) (node (lf 1728707) (lf 1135019268364009524) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 891817740720455718) (lf 16846266603) (lf 16846266603)) (node (lf 3424585) (lf 76973598867468) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 882782498147827724) (lf 155659)) (node (lf 1237135) (lf 864776894657298456) (lf 990893079265935416) (lf 1237135)) (node (lf 8486466157489704943750) (lf 123157516714038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 122607492366386) (lf 16980517101) (lf 16980517101))) (node (node (lf 79174032212100) (lf 13086818328) (lf 882786896194338836) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 123159664312344) (lf 972888576092667978) (lf 8633913991695749628042)) (node (lf 12396716465226540187664) (lf 123159932780616) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105561) (lf 1004421477447696454) (lf 2105561) (lf 2105561))) (node (node (lf 10035389081661512728588) (lf 864793393975787578) (lf 891820483057057828) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 123156979630120) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 972852292678778888) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 6124985639985762959368) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210760) (lf 702640711539064848) (lf 91267250389030) (lf 84628054252200188107210760)) (node (lf 1126004372998078634) (lf 9297969756748374245422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 1004423673115541524) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 7305793433487435923464) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 801722100888141844) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 15032713240) (lf 972885277557686332) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 1135009369000837178) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 945857083193573432) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 112160655302684) (lf 8117513229723985657876) (lf 13624270987)) (node (lf 96218744414351) (lf 7600842270470639566876) (lf 972892976018292818) (lf 96218744414351)) (node (lf 5973368853) (lf 1080983771027472474) (lf 5973368853) (lf 5973368853)) (node (lf 16846250171) (lf 115461539381328) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 7785283620) (lf 10134659219)) (node (lf 31339772796967) (lf 927841584031383592) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 860288693293219852) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 74770817515528) (lf 3252619) (lf 3252619))) (node (node (lf 14698373275) (lf 7084360451406527102992) (lf 972870983906623530) (lf 14698373275)) (node (lf 11658900734477227950108) (lf 1008906384169156660) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6778560549) (lf 122608700391460) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 945830694042075144) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8707610881700160389140) (lf 13221601413)) (node (lf 1368103) (lf 112162400288792) (lf 120954064437308) (lf 1368103)) (node (lf 121509793849541) (lf 927853686309896256) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974511) (lf 12818743356) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 13690757160) (lf 91267250044964) (lf 86321394720901)) (node (lf 63225878437907) (lf 8855274910680699322396) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852302357) (lf 1135030265761988694) (lf 7852302357) (lf 7852302357)) (node (lf 139105067180253) (lf 1004423677276291154) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3556974613) (lf 963883580894396494) (lf 801731997163995174) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 123158187737128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 1004423672578670604) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440913) (lf 8117315064743311228936) (lf 3440913) (lf 3440913))) (node (node (lf 86322065875085) (lf 7600923328666862616592) (lf 909824989048946738) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 112162266218548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 129755190755364) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 6789068428839538032652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 783715955024183312) (lf 828743700665794580) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 113254932742168) (lf 945863681672626244) (lf 31338833158153)) (node (lf 44535523139655) (lf 9298239982621621616704) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566517) (lf 990899682979577924) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154239495) (lf 927837191689322542) (lf 891813885987192868) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 123158993797148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 860278797419986952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138689183988937637950) (lf 120954064461916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 702640708586242064) (lf 972868784883204134) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 123159127375912) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9445746397716005191840) (lf 81370236289044) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473693) (lf 7453313342881852227592) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 7896134284241535614992) (lf 7748515317645549535288) (lf 778273)) (node (lf 112163408068740) (lf 8043744285419708792884) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040943787) (lf 990896932522786854) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 747674507984289804) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 891789697402585100) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1080949679992307736) (lf 8117513249515194957880) (lf 8191210140627507527822)) (node (lf 48933703852103) (lf 123158994010166) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980484301) (lf 97862910869554) (lf 16980484301) (lf 16980484301))) (node (node (lf 1138699) (lf 117660831105048) (lf 882786898610257940) (lf 1138699)) (node (lf 1941645) (lf 138553498501144) (lf 972892974139195472) (lf 1941645)) (node (lf 102158438020456222074355730) (lf 138553498501192) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 108859436556358) (lf 2056315) (lf 2056315))) (node (node (lf 9731956873) (lf 1135009371618508858) (lf 1062957271447273508) (lf 9731956873)) (node (lf 64325524299797) (lf 98960878764072) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733373595) (lf 1062954524547579912) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050849) (lf 7231790284410349322248) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 9297861653864642740240) (lf 990883185271996454) (lf 6107144219)) (node (lf 35738222026805) (lf 1008911881324724270) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 81371645861908) (lf 1990891) (lf 1990891)) (node (lf 3260715) (lf 7969876220142187741192) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 891794094777729044) (lf 2483101701)) (node (lf 303139) (lf 819754091852234776) (lf 108857020432444) (lf 303139)) (node (lf 120410416455883) (lf 1080976073238118458) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 122607895478328) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 981874339434151964) (lf 990873289667346452) (lf 7453250302387237781643)) (node (lf 1974447) (lf 810733699665920028) (lf 1062968267100749912) (lf 1974447)) (node (lf 7852417093) (lf 8043744299713359953998) (lf 7852417093) (lf 7852417093)) (node (lf 68727732084845) (lf 120959097602128) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 113262784528456) (lf 118755041148964) (lf 12013723795)) (node (lf 30239992635415) (lf 1135007169977434152) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977997) (lf 1004410478438940684) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211529) (lf 945830694041714696) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 7896017190651223769104) (lf 828760191998033970) (lf 33537319477269)) (node (lf 516151) (lf 837768491569725492) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 111057050353700) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 74774575972360) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 7305676346494193844244) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 1135007169977434136) (lf 7969885260326791331908) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1080976073640771648) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679251) (lf 909834889686761540) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758505101) (lf 15032713251) (lf 972870983906312228) (lf 13758505101)) (node (lf 92487031319405306755432466) (lf 1008911880116764700) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 105013293342740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468946140) (lf 122609640308818) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 99516339626117) (lf 1135020366734786638) (lf 801732000922091558) (lf 99516339626117)) (node (lf 1515577) (lf 113254932742184) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 76973599350796) (lf 1826911) (lf 1826911)) (node (lf 3424531) (lf 765686707470549000) (lf 3424531) (lf 3424531))) (node (node (lf 121506840682645) (lf 8855301925681393827856) (lf 990889782341763122) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 123157382496308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 14966226980) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 7748299120674179547148) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 878307490117713936) (lf 8707691946493453205524) (lf 22541666230281)) (node (lf 32438747488267) (lf 131948912115736) (lf 990899677946413124) (lf 32438747488267)) (node (lf 113813078204559) (lf 15034056776) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 1062957271447494724) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 1135002774548742190) (lf 972878680487821348) (lf 11745239183)) (node (lf 31339638579221) (lf 8043708243428550230044) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401673) (lf 882810539452432392) (lf 5973401673) (lf 5973401673)) (node (lf 2105567) (lf 129757338304620) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 79169669234704) (lf 882796791798988838) (lf 14429642887)) (node (lf 12953526455) (lf 123159932780584) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 891794096455729172) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 8117396129536604045320) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 8043744265628499492880) (lf 882806689819557944) (lf 188431)) (node (lf 47834058006599) (lf 8855419039062914973748) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 91267250511910) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 8117315066942334484492) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 990868890010124300) (lf 1204359)) (node (lf 4362346525) (lf 100059182333976) (lf 8707836081472738623544) (lf 4362346525)) (node (lf 44535120437257) (lf 1080987068085960758) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211047) (lf 122607492825138) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 85764591607836) (lf 891794097865015316) (lf 2885804043)) (node (lf 61026049810471) (lf 864776894657396764) (lf 990910671452045392) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 123159128408142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 972888583004946506) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 927847087293972544) (lf 108859436351524) (lf 720655664502898824)) (node (lf 101716973740181) (lf 981883680853491752) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 122604674252808) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105537) (lf 7748299118475156291592) (lf 2105537) (lf 2105537))) (node (node (lf 10537361555) (lf 79169669365776) (lf 828755795293700138) (lf 10537361555)) (node (lf 68723570860085) (lf 1135002771931070510) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 105015306240036) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 891787498379329544) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 990873288056274964) (lf 4630618117)) (node (lf 1368227) (lf 927840484519739416) (lf 120952453726268) (lf 1368227)) (node (lf 120410282221707) (lf 9298239979323086733370) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 12818448444) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 107214061027368) (lf 828753594659684388) (lf 9887580933094851559428)) (node (lf 1974465) (lf 8855247889082935050268) (lf 1974465) (lf 1974465)) (node (lf 7852499033) (lf 1008926177123582030) (lf 7852499033) (lf 7852499033)) (node (lf 70926889492541) (lf 129749620613200) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161436819) (lf 15033983048) (lf 765703200144965670) (lf 14161436819)) (node (lf 101717107957927) (lf 123157785034792) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733389981) (lf 105012756348940) (lf 121510733389981) (lf 121510733389981)) (node (lf 3178765) (lf 74774575611912) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569877) (lf 9297969740255699828752) (lf 882803388063383602) (lf 51131384569877)) (node (lf 1564855) (lf 864790089333997620) (lf 1564855) (lf 1564855)) (node (lf 1958119) (lf 115455096930340) (lf 1958119) (lf 1958119)) (node (lf 3277117) (lf 8117540244724680163336) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 7231925398996240449556) (lf 10134560903)) (node (lf 819750800901554310) (lf 123157785034776) (lf 945863679390908484) (lf 819750800901554310)) (node (lf 130305886822541) (lf 8855365002464456196160) (lf 130305886822541) (lf 130305886822541)) (node (lf 7718199347) (lf 107764957970500) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758603405) (lf 138549404860456) (lf 882803388063301668) (lf 13758603405)) (node (lf 102816485367955) (lf 927827290380369948) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748119) (lf 122610311200831) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056891) (lf 1062968266563772504) (lf 1056891) (lf 1056891))) (node (node (lf 98966046916740) (lf 1135024764781297750) (lf 7748461264554416341030) (lf 98966046916740)) (node (lf 35737953558569) (lf 138546787188776) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 122605478903828) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 801715504489578504) (lf 3424537) (lf 3424537))) (node (node (lf 8117288054694580748428) (lf 123154966577168) (lf 945857082320977976) (lf 8117288054694580748428)) (node (lf 680003) (lf 963882482523619380) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 105014501015590) (lf 7449960491) (lf 7449960491)) (node (lf 3260743) (lf 76969840771084) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 1134996725959720976) (lf 909808493555843092) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 119860458373144) (lf 945864778902536262) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 981897974504865864) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023607) (lf 122608700784708) (lf 2023607) (lf 2023607))) (node (node (lf 11745222791) (lf 1135006070465912884) (lf 108856349261860) (lf 11745222791)) (node (lf 64325524299827) (lf 1008926173768138780) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549287205854838808) (lf 909832137216704520) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056415) (lf 630578718649188360) (lf 2056415) (lf 2056415))) (node (node (lf 31337759285257) (lf 981863889643962384) (lf 8707745999584586399782) (lf 31337759285257)) (node (lf 33539064487979) (lf 1135039055815114792) (lf 33539064487979) (lf 33539064487979)) (node (lf 843811) (lf 105013293219860) (lf 843811) (lf 843811)) (node (lf 3522847) (lf 891787497708158984) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 9298140877041540218896) (lf 8117459206319666413624) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868458) (lf 1004410480452206634) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 828739301277106188) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 8707691942095406694412) (lf 155653)) (node (lf 1269903) (lf 810733698323546136) (lf 8707773031077955321912) (lf 1269903)) (node (lf 963883583311200390) (lf 9298023804341949300790) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726093) (lf 1062942977796333610) (lf 15906726093) (lf 15906726093))) (node (node (lf 79791760605869320014209028) (lf 107214597963800) (lf 1062930883168141332) (lf 79791760605869320014209028)) (node (lf 12550758539) (lf 981897974504865816) (lf 7969939304621831503942) (lf 12550758539)) (node (lf 62127843385361) (lf 123159664312392) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577650871) (lf 122608834707526) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 123157517459510) (lf 120952453562404) (lf 44531361882121)) (node (lf 33538930286613) (lf 864786790262095912) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 945860934235734024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 8117197971152999383048) (lf 1958079) (lf 1958079))) (node (node (lf 84628054144109948558278664) (lf 6641530507245635469328) (lf 972868784883367974) (lf 84628054144109948558278664)) (node (lf 138001260109979) (lf 918833291707449390) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 972882532805312532) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 990866690986704904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3162467) (lf 8117540246923703418892) (lf 1597579)) (node (lf 12953329821) (lf 113254932480024) (lf 891820483057057852) (lf 12953329821)) (node (lf 12101460473106039078920) (lf 9298023806540972556346) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449731119) (lf 891817741928415288) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 1062930883168305172) (lf 11476770955)) (node (lf 16040452267) (lf 1080949679992406044) (lf 129750157590608) (lf 16040452267)) (node (lf 6241853523) (lf 1080981572004216918) (lf 6241853523) (lf 6241853523)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 123158188548160) (lf 118753162035236) (lf 5570256915)) (node (lf 12148162708) (lf 864791188308672552) (lf 12148162708) (lf 12148162708)) (node (lf 9224371956382669815962) (lf 76972189581324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 747672307484622856) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 1080943082922639376) (lf 882798993238163498) (lf 14698111123)) (node (lf 68723570810909) (lf 7084369478396991160372) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 14965768228) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 7969903241739952013320) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 747678907372978196) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 837769590141796376) (lf 990910671452045372) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 123158187802688) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723024) (lf 122610042732604) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731940491) (lf 13086818344) (lf 972868784883023908) (lf 9731940491)) (node (lf 32439150206995) (lf 837755297430192156) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852499013) (lf 8855419057754612645974) (lf 7852499013) (lf 7852499013)) (node (lf 114852675792889672658419804) (lf 972892974609006674) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004497941) (lf 119860458971226) (lf 8117333095634495160358) (lf 29139004497941)) (node (lf 100617327796375) (lf 927847081589604392) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 972882532268441612) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326221) (lf 7305658325498614562824) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 9297996761853464100880) (lf 882803388868755506) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 1008911881727377460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 120959097602084) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 1062924286635638792) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 734172510832263184) (lf 7231952420594004721684) (lf 11208417415)) (node (lf 31338833174565) (lf 1080969471201902616) (lf 7969939303522319876164) (lf 31338833174565)) (node (lf 1062970472097464460) (lf 8855419045659984740416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 1004418178778546244) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 878307492130979886) (lf 97864319909924) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 927853683893977116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 1004384089891045384) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 1062970465587028060) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 131956429316208) (lf 891803990382575654) (lf 5838675991)) (node (lf 31339638497305) (lf 138552156323880) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890961569) (lf 1004400583371014164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 828737102253850632) (lf 3375389) (lf 3375389))) (node (node (lf 270363) (lf 981896878617214992) (lf 7305793459875714990136) (lf 270363)) (node (lf 1613893) (lf 1008919578308886580) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 909832139229970470) (lf 15906726091) (lf 15906726091)) (node (lf 3457353) (lf 6272640659568023879692) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 7748515293456293724172) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 85766739034136) (lf 1062950674377605176) (lf 1564823)) (node (lf 44535120453701) (lf 1080963973643829302) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177933) (lf 882810542271004722) (lf 16175177933) (lf 16175177933))) (node (node (lf 9195012228) (lf 13691543576) (lf 7748515297854340235284) (lf 9195012228)) (node (lf 1400973) (lf 123159932780568) (lf 990902974870585418) (lf 1400973)) (node (lf 1728595) (lf 1080983764853276744) (lf 1728595) (lf 1728595)) (node (lf 2105529) (lf 990900776048754758) (lf 2105529) (lf 2105529))) (node (node (lf 10035389081661512728584) (lf 112162669617210) (lf 107757508788260) (lf 10035389081661512728584)) (node (lf 64325255864341) (lf 819754091852234792) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 1004421473286946824) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 6567707497755597504520) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054252200188107194376) (lf 918820095554453520) (lf 945847188998209574) (lf 84628054252200188107194376)) (node (lf 1126004372998078618) (lf 918836590242381870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 1062954525352886292) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 7453367386077380771848) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3178861) (lf 828743699055018004) (lf 1089541)) (node (lf 15101075617) (lf 131948911853592) (lf 990899676335603772) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 963882482926272570) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 990893079467360312) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 112161126055964) (lf 945837293393559572) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 6715425576528734748700) (lf 990907374527807570) (lf 8781505959233624260750)) (node (lf 6241804357) (lf 131956429389936) (lf 6241804357) (lf 6241804357)) (node (lf 16846119099) (lf 115455096930384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1135012670153392192) (lf 972892974139195428) (lf 10403094675)) (node (lf 65424767508531) (lf 963870381587218472) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 105012756185100) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 882780298319003656) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 810727102596153360) (lf 990885382684540970) (lf 8043618171440365453450)) (node (lf 1564735) (lf 8855256909476329340980) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 108864469516324) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 972852292208951304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 747678909788897300) (lf 13221666949)) (node (lf 30239724216359) (lf 981884780365135896) (lf 129750157590588) (lf 30239724216359)) (node (lf 130305886871749) (lf 963882483328925760) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974509) (lf 14966227004) (lf 1974509) (lf 1974509))) (node (node (lf 9731940485) (lf 113262784528424) (lf 828755793682972708) (lf 9731940485)) (node (lf 92484965266054652776169490) (lf 9297996768450533867548) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 1080987070501879898) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 1062964968028889170) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3557007381) (lf 123159128072270) (lf 7231925408891845099558) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 1080969471201902632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298167940976811278492) (lf 1062954524816015372) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3457297) (lf 8707610875103090622472) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230805) (lf 7896071233846752313360) (lf 97864320155698) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 927840484519903284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974503) (lf 129749620613156) (lf 1974503) (lf 1974503)) (node (lf 3178821) (lf 666609714691473420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 810737552788455440) (lf 7748461254658811691028) (lf 1122313)) (node (lf 1333096278779019272) (lf 117653516124184) (lf 8117540277710028996676) (lf 1333096278779019272)) (node (lf 100949364644900102929465358) (lf 113263388508232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798452) (lf 990899676537126980) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 981880387217866798) (lf 909828284765110308) (lf 5301985295)) (node (lf 1482805) (lf 1080976071224852508) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 860285394489851912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 122610311397468) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 783705503086870544) (lf 990883183661121574) (lf 12282159251)) (node (lf 11511056563710483300376) (lf 1135020364117164072) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1153045214564941984) (lf 882810540257738772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 828737103596027912) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 8043708236831480463376) (lf 7969876246530466807864) (lf 221207)) (node (lf 125357547602052) (lf 1008923976355463220) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 1004423674323501094) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 7231871351402665394188) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 909804095912099852) (lf 1335429)) (node (lf 1318945) (lf 1134992876326060056) (lf 8707809059874974351416) (lf 1318945)) (node (lf 44535120453641) (lf 7896134305132256542774) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 972882534818578482) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1812045835) (lf 15033720856) (lf 891794095449096212) (lf 1812045835)) (node (lf 15839084684) (lf 810733698323644444) (lf 990907372917112912) (lf 15839084684)) (node (lf 133605361377491) (lf 1135039055815114824) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 122608835002438) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 107215269199936) (lf 107759924707364) (lf 9731940489)) (node (lf 64324987297813) (lf 112162266054696) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 1062924286098661384) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050817) (lf 7305577260705321746440) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959644179) (lf 810727101253877776) (lf 801734196187250730) (lf 3959644179)) (node (lf 35738222026781) (lf 112161863565358) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 122605479559188) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 8117450172732132589576) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 81369229459476) (lf 4630585349)) (node (lf 319523) (lf 864790088797028376) (lf 972886377069330492) (lf 319523)) (node (lf 129206509478091) (lf 1135019268766662714) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 107764957872188) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 123156242333724) (lf 1062930883705405460) (lf 1155085)) (node (lf 16174817455) (lf 918833290499489820) (lf 16174817455) (lf 16174817455)) (node (lf 5570600981) (lf 1008923978100293710) (lf 5570600981) (lf 5570600981)) (node (lf 68727732019261) (lf 120952655151184) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161207443) (lf 117660831105096) (lf 120954064437284) (lf 14161207443)) (node (lf 65424633258023) (lf 864793387331960872) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 891817738975625228) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 972852292208590856) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 8043591143241168617488) (lf 7305739413381651562546) (lf 33537319477261)) (node (lf 516143) (lf 918836590645035060) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 12818448420) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 7969939270536971042824) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 765693308298412052) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 864793387331960856) (lf 891820486144081988) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 1135019269169315904) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 909834883244310596) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 15033720872) (lf 93466273333284) (lf 10537246853)) (node (lf 102816619602099) (lf 8855301932278463594524) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 107764958093380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606910172) (lf 990910678095855704) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 810733704834072708) (lf 123159664943190) (lf 828753594928267302) (lf 810733704834072708)) (node (lf 35737953558581) (lf 119852807815208) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 122604942688268) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 7231889363602151653384) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682637) (lf 9298023783451228373008) (lf 1062947376379822130) (lf 121506840682637)) (node (lf 565315) (lf 1080962874132201524) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 860280998456541222) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 666609718449569804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 107212047974416) (lf 828743703081713684) (lf 40133852274697)) (node (lf 58827831894059) (lf 138546787188760) (lf 1062957271984472132) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 131955086458952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023667) (lf 1062972120760156228) (lf 2023667) (lf 2023667))) (node (node (lf 13892722831) (lf 107214463893556) (lf 1062950674377408548) (lf 13892722831)) (node (lf 64325255864371) (lf 1008919576698273820) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973401625) (lf 882780300131205128) (lf 5973401625) (lf 5973401625)) (node (lf 2105535) (lf 5460866824533992112136) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 112159849906192) (lf 7748515307749944885286) (lf 14429905047)) (node (lf 12953526453) (lf 1080983764853276712) (lf 12953526453) (lf 12953526453)) (node (lf 942181) (lf 1004411578487455764) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 8707691939896383438856) (lf 3440927) (lf 3440927))) (node (node (lf 778263) (lf 1008923973939544080) (lf 891813886658396216) (lf 778263)) (node (lf 98531217821735768226848834) (lf 9298140896832749518900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 122606687518758) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 747674511742386188) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1062926485121794060) (lf 1335431)) (node (lf 2214797329) (lf 102258474024984) (lf 972878682367131704) (lf 2214797329)) (node (lf 48933166948361) (lf 864793387868880954) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 122607895019576) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 89620666974236) (lf 909808496374530068) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 85766739132444) (lf 1062968266563715152) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1080977173957705806) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 972888576562495562) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 927848738507571264) (lf 111056043720740) (lf 1204243)) (node (lf 101167217918100) (lf 123157382332456) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675210) (lf 860268902083624972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952545) (lf 7969660047360073564168) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361547) (lf 112159850037264) (lf 7969822195638356869162) (lf 10537361547)) (node (lf 68723570860061) (lf 123158993944622) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 122607492284452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 7748524298456525225992) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 81371645378580) (lf 2483200005)) (node (lf 1400995) (lf 981883680853491736) (lf 129749620490300) (lf 1400995)) (node (lf 129207314800843) (lf 112163071524928) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186193) (lf 6375997500) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1206973497100812292) (lf 107214597963816) (lf 91263491948580) (lf 1206973497100812292)) (node (lf 1974417) (lf 9297969746852769595420) (lf 1974417) (lf 1974417)) (node (lf 6241853461) (lf 1080987069696573518) (lf 6241853461) (lf 6241853461)) (node (lf 68727329366109) (lf 12818743376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 131948912115747) (lf 7231889380094826070054) (lf 1220629)) (node (lf 101717107957911) (lf 1080966172666970152) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 76972189941772) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195149) (lf 6567788562548890320904) (lf 3195149) (lf 3195149))) (node (node (lf 51131384569869) (lf 819734301850910736) (lf 97861904072754) (lf 51131384569869)) (node (lf 1564847) (lf 918839889179967540) (lf 1564847) (lf 1564847)) (node (lf 2023655) (lf 122609640030244) (lf 2023655) (lf 2023655)) (node (lf 3350935) (lf 8707836055084459556872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 7305712375291212873748) (lf 11208302727)) (node (lf 1035927981531652258) (lf 1135009369000722456) (lf 972885277557784644) (lf 1035927981531652258)) (node (lf 130306960629901) (lf 8043744292016778559552) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 107758515519556) (lf 16577880275) (lf 16577880275))) (node (node (lf 7526974222789667537028) (lf 810743601377476654) (lf 891810587452260388) (lf 7526974222789667537028)) (node (lf 133603213615283) (lf 963856087936204828) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415303) (lf 120959097626716) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 1062972122102333528) (lf 1056887) (lf 1056887))) (node (node (lf 810733704834072708) (lf 123159933378650) (lf 7969822193439333613606) (lf 810733704834072708)) (node (lf 35737953558553) (lf 113263388508200) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 860278798225293332) (lf 1827035) (lf 1827035)) (node (lf 3473689) (lf 7231925392399170682888) (lf 3473689) (lf 3473689))) (node (node (lf 990879889489084564) (lf 1080943082922901520) (lf 972878680487854136) (lf 990879889489084564)) (node (lf 1614019) (lf 981896881033134132) (lf 1614019) (lf 1614019)) (node (lf 8255266859) (lf 882810541465698342) (lf 8255266859) (lf 8255266859)) (node (lf 3293511) (lf 882782497342259212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 89620666875928) (lf 81369229656084) (lf 79791760533807327459983364)) (node (lf 10994736881380117200906) (lf 15034056728) (lf 972886377069412422) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 123159127375944) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 909835989198389318) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 864791194952532022) (lf 111055640952868) (lf 13892706439)) (node (lf 29140480991253) (lf 1080987066341130268) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272279) (lf 909801897895477256) (lf 15101272279) (lf 15101272279)) (node (lf 2056383) (lf 7231754255613330292744) (lf 2056383) (lf 2056383))) (node (node (lf 48929945329673) (lf 123154966183952) (lf 882796794214907942) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 6715425586424339398702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 81370236452884) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 909801896486076424) (lf 3178789) (lf 3178789))) (node (node (lf 1319055) (lf 1080987065535823888) (lf 8707755016679445807160) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 7084387493895012302902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517284) (lf 105014769614890) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 7231952416195958210572) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 76971183144972) (lf 286725)) (node (lf 1564827) (lf 819740897712504856) (lf 945857082321141816) (lf 1564827)) (node (lf 1035941177349128326) (lf 112162400436278) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 105014769909802) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174032212100) (lf 105564055535640) (lf 81371645575188) (lf 79174032212100)) (node (lf 15772115115) (lf 123159127375896) (lf 945864781184254022) (lf 15772115115)) (node (lf 1513271052884099144) (lf 1080981565829988424) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023641) (lf 945864779774967878) (lf 2023641) (lf 2023641))) (node (node (lf 10035172900632860393480) (lf 1080971125167358006) (lf 129749620326436) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 112161863352360) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 945830694914506760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 630578722407284744) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210772) (lf 6862891436130552741904) (lf 990883183661285414) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 7600869301964008489006) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 972858889748545556) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 1062924286098374664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3228003) (lf 972854493111320588) (lf 1335443)) (node (lf 15100813469) (lf 117653515862040) (lf 107757508788284) (lf 15100813469)) (node (lf 1663051) (lf 112162668871738) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 105015709139000) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 81371645739028) (lf 13624254603)) (node (lf 11745419407) (lf 1134992876326158364) (lf 8117540285406610391122) (lf 11745419407)) (node (lf 5973368901) (lf 1135024767532761174) (lf 5973368901) (lf 5973368901)) (node (lf 16846315707) (lf 111058459811914) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 123158390112320) (lf 120952453726244) (lf 5570453523)) (node (lf 12349513876) (lf 100060390408232) (lf 12349513876) (lf 12349513876)) (node (lf 1810525) (lf 860278797688422412) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 801715503818375176) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 1134986279256391696) (lf 891806190077001770) (lf 12550627467)) (node (lf 11658630518499585720348) (lf 819754093060210740) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564549) (lf 107764957872164) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 8117477194329896861704) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 7748380189865518874644) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 864791188308672536) (lf 118755041148988) (lf 88255274414891845003001860)) (node (lf 8634058123378647646346) (lf 1080969471201968192) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706640) (lf 122610311200828) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10537246859) (lf 13690535971) (lf 990883183660941348) (lf 10537246859)) (node (lf 32439284424723) (lf 918836589034422300) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241689621) (lf 9298140915524447191126) (lf 6241689621) (lf 6241689621)) (node (lf 114852675792889672658288700) (lf 990907379560972370) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946361877) (lf 15034056867) (lf 8707628905994274553894) (lf 1946361877)) (node (lf 135801968418983) (lf 963875879145439272) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520908) (lf 1004421473555382284) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3375377) (lf 747672310303211528) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 864770298124697616) (lf 882803391284674610) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 8855301945472603127860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 120952655151140) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 666609713080860684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 702640711203520528) (lf 7305739396888977145876) (lf 13355901063)) (node (lf 22542605918217) (lf 1135012667535654936) (lf 8117513256112264724548) (lf 22542605918217)) (node (lf 1062970472097415308) (lf 1080987068757049408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1126035163082014898) (lf 972885278027612228) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 107214061240366) (lf 101159096746020) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 963882480913006620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 105012487553032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974959) (lf 1062972122370768988) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 138553498820732) (lf 909818389160493094) (lf 3691175955)) (node (lf 35737953443865) (lf 963883575726948392) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564942040) (lf 860288693830090772) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 7231952413996934955016) (lf 3391773) (lf 3391773))) (node (node (lf 270359) (lf 123158993698832) (lf 7453367412465659838520) (lf 270359)) (node (lf 11953940559313576148996) (lf 8855364995867386429492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 105014501179430) (lf 15906726059) (lf 15906726059)) (node (lf 3539273) (lf 6567788564747913576460) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 7969876222341210996748) (lf 1106053)) (node (lf 1564815) (lf 112160655245336) (lf 101162855039032) (lf 1564815)) (node (lf 48933166964805) (lf 1135007169977581622) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484325) (lf 882803389875388466) (lf 16980484325) (lf 16980484325))) (node (node (lf 9664798854) (lf 113262784528408) (lf 7969876226739257507860) (lf 9664798854)) (node (lf 1941675) (lf 1080983764853276696) (lf 1062960569982255178) (lf 1941675)) (node (lf 6107619411) (lf 1135026961187029064) (lf 6107619411) (lf 6107619411)) (node (lf 1777849) (lf 1004423676470984774) (lf 1777849) (lf 1777849))) (node (node (lf 10035389081661512712200) (lf 981886984287633466) (lf 945863679390810148) (lf 10035389081661512712200)) (node (lf 33538661720085) (lf 837768490630152232) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439131) (lf 990866691188293640) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 6789068426640514777096) (lf 2105597) (lf 2105597))) (node (node (lf 1269787) (lf 8043483056850111528976) (lf 972868786762481702) (lf 1269787)) (node (lf 1126004372998013082) (lf 9297996778346138517550) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 1062930883168428052) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 882780299124572168) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3244397) (lf 81367887282196) (lf 872488965)) (node (lf 1008911880453062800) (lf 138546786926616) (lf 1062957271447273532) (lf 1008911880453062800)) (node (lf 12175328519691862294538) (lf 981896881435787322) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 105015709433912) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 112160655564828) (lf 8117540251321749930004) (lf 13624369291)) (node (lf 1581231) (lf 6862999529118679597084) (lf 1062964968565866578) (lf 1581231)) (node (lf 7852499027) (lf 138553499156604) (lf 7852499027) (lf 7852499027)) (node (lf 9298289549712696230074) (lf 118753631862864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 115456506216484) (lf 12013707411)) (node (lf 31339772698647) (lf 123157516566568) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 882810539720867852) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 891787497707962376) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 918833289694183440) (lf 93466273644586) (lf 1286173)) (node (lf 532543) (lf 9297978767246163886132) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 108858027065380) (lf 1876165) (lf 1876165)) (node (lf 3211577) (lf 990866690986868744) (lf 3211577) (lf 3211577)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 6789167512429386874900) (lf 882786900221427845)) (node (lf 30239724199943) (lf 123157516566552) (lf 891820483728162884) (lf 30239724199943)) (node (lf 112713566560397) (lf 981896881838440512) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105585) (lf 891820484734795844) (lf 2105585) (lf 2105585))) (node (node (lf 10537279629) (lf 117660831105064) (lf 93462515236900) (lf 10537279629)) (node (lf 92487031319406406334308386) (lf 864776895194464284) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 1135030266030424154) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606910172) (lf 115461539659858) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 83417800140907063963435012) (lf 123159128334414) (lf 7453286337776762372134) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 1135012667535654952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763637916) (lf 1062926485121916940) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490065) (lf 747672312719130632) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 8043645186436697161744) (lf 8117540267814424346674) (lf 121506572230797)) (node (lf 12953526433) (lf 963869282075738164) (lf 12953526433) (lf 12953526433)) (node (lf 1974501) (lf 12818743332) (lf 1974501) (lf 1974501)) (node (lf 3195205) (lf 7231790286609372577804) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 837759150552727568) (lf 7969822183543728963604) (lf 13745036271623)) (node (lf 1333096278779002888) (lf 119852807815192) (lf 8707836088069808390212) (lf 1333096278779002888)) (node (lf 100949364644900102929432590) (lf 117661435084872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 1004423676336767044) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 123156980588590) (lf 101160438923300) (lf 9731956875)) (node (lf 33538930286643) (lf 1135019266753396764) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 129755190820972) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 810727101253746704) (lf 1062940778772791334) (lf 14429642899)) (node (lf 106115288719541) (lf 981902372551442472) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564909216) (lf 882786897200971796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522845) (lf 7748461248061741924360) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 1008919575892967440) (lf 8117450199120411656248) (lf 221199)) (node (lf 1026932878448541828) (lf 9298122882434240004148) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250155) (lf 1062954526560845862) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 7453232280287582666764) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 945832893065330700) (lf 1597573)) (node (lf 2214830105) (lf 95660598951960) (lf 945857084602859576) (lf 2214830105)) (node (lf 48933166964745) (lf 1008919578443104310) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1004423675128807474) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 131954482479128) (lf 7748524305053594992660) (lf 2885787659)) (node (lf 1433647) (lf 819740897712603164) (lf 1062964968028782672) (lf 1433647)) (node (lf 120410953375891) (lf 963883583645859918) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 111063492853834) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 112163072270400) (lf 108857020432420) (lf 10805715085)) (node (lf 93089501971846011145191444) (lf 927840484519739432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120410684874907) (lf 105012488208392) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 7453151213295266594824) (lf 2105585) (lf 2105585))) (node (node (lf 6107389979) (lf 837748699420753936) (lf 801734199945347114) (lf 6107389979)) (node (lf 68723839311931) (lf 123156979843118) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 105014500835364) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 8707745983091911983112) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 945837291111481364) (lf 1409392645)) (node (lf 352291) (lf 98960878764056) (lf 111056043720764) (lf 352291)) (node (lf 113813212455051) (lf 1008919578711539770) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 107758515421244) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 1134996726765027356) (lf 765703198936973348) (lf 15944059559941)) (node (lf 16174669969) (lf 7600869292068403839004) (lf 16174669969) (lf 16174669969)) (node (lf 7852417045) (lf 8855401038958056620110) (lf 7852417045) (lf 7852417045)) (node (lf 70926889558125) (lf 122610311200848) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013756563) (lf 119859854393416) (lf 129750157590564) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 102259413696552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 891789698409218060) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293449) (lf 990866690986508296) (lf 3293449) (lf 3293449))) (node (node (lf 33537050976269) (lf 1008905282241593360) (lf 828760193340211250) (lf 33537050976269)) (node (lf 1581247) (lf 1008908583192444980) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 6375997476) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8117513223126915891208) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 6789203541226405904404) (lf 4765048839)) (node (lf 100617059360903) (lf 102259413696536) (lf 909834882237677636) (lf 100617059360903)) (node (lf 130306960629957) (lf 7896134310629814681664) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986896947) (lf 1004413780731969604) (lf 7986896947) (lf 7986896947))) (node (node (lf 112710479093893) (lf 15032934440) (lf 828760191729549348) (lf 112710479093893)) (node (lf 100617462112403) (lf 9298023790048298139676) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748167) (lf 115461539487826) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105000063196) (lf 990910671653404760) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 85771907383428) (lf 123159665205334) (lf 7231952430489609371686) (lf 85771907383428)) (node (lf 31339772813353) (lf 15032975400) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 105013292859412) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 765686708812726280) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 112159850299408) (lf 882806686598266936) (lf 121506572181645)) (node (lf 581699) (lf 1135006070465953844) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 860285396503117862) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 747674506507878412) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926016521) (lf 123156242235408) (lf 882786895388966932) (lf 40134926016521)) (node (lf 10994520702000933650442) (lf 113263388508184) (lf 909835981749305414) (lf 10994520702000933650442)) (node (lf 999912930287337614) (lf 138552156323912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023655) (lf 107764958265412) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 123157383241780) (lf 101162854842404) (lf 11745222795)) (node (lf 33538661834789) (lf 8043744272225569259548) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106505241) (lf 891817738707189768) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056439) (lf 630578717038575624) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 927820693310210064) (lf 7969876236634862157862) (lf 963870385950048390)) (node (lf 105565532897460) (lf 131956428636200) (lf 105565532897460) (lf 105565532897460)) (node (lf 876647) (lf 909808494965243924) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 828737106011947016) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 1008926172962832400) (lf 7748524324844804292664) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 1080987067951743028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 882810541734133802) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 801717704855011340) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3293533) (lf 76973599227916) (lf 1597575)) (node (lf 4362346521) (lf 105557411561496) (lf 8707854095871248138296) (lf 4362346521)) (node (lf 48933703852041) (lf 918839889582620730) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 882810542673657912) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 85766403588124) (lf 945837291111841812) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 112160655343644) (lf 118755041149008) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1135020369486250062) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 1004421477716131914) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 963877535526600768) (lf 945866977925742628) (lf 3422724115)) (node (lf 12349513906) (lf 1080962874132037672) (lf 12349513906) (lf 12349513906)) (node (lf 8191345281055680184474) (lf 666609717040283660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248821441) (lf 8117233999950018412552) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550643867) (lf 927820693310341136) (lf 1062942977796046890) (lf 12550643867)) (node (lf 35738221977629) (lf 1008919577906233390) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 105015708942372) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 7969885227341442498568) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 6789149498030877360148) (lf 4630683653)) (node (lf 1466531) (lf 123157382332440) (lf 7785283644) (lf 1466531)) (node (lf 120410416439435) (lf 927847081589669952) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 115455096930364) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1206980094371930122) (lf 102265520603176) (lf 882796790993436708) (lf 1206980094371930122)) (node (lf 131954281660560) (lf 7084369465202851627036) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852466245) (lf 1135030265225117774) (lf 7852466245) (lf 7852466245)) (node (lf 68727329366077) (lf 7785406544) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944596496403) (lf 131954482479176) (lf 7453250308979743342630) (lf 15944596496403)) (node (lf 135802102669491) (lf 1135009369000722472) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218701) (lf 945860934504169484) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244301) (lf 6789149491433807593480) (lf 3244301) (lf 3244301))) (node (node (lf 85835946946058649289785356) (lf 7084387473004291375120) (lf 972875381952970802) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 7600923348458071916596) (lf 1581121) (lf 1581121)) (node (lf 1892551) (lf 118760074313764) (lf 1892551) (lf 1892551)) (node (lf 3375425) (lf 972852294088065032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 7969795161945964691476) (lf 13355786375)) (node (lf 1035923583015338118) (lf 105557948629016) (lf 990899676335702084) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 1008923977160769600) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880243) (lf 122608700489796) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 819750800632234030) (lf 97861903990820) (lf 1171471)) (node (lf 102816619585683) (lf 123155771883548) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 860264503768612872) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 118760074543192) (lf 1056879) (lf 1056879))) (node (node (lf 98966516703364) (lf 123159933640794) (lf 8707691956389057855526) (lf 98966516703364)) (node (lf 31339772715033) (lf 119860458373160) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 860280997248581652) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 801715505831755784) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489084556) (lf 1134986279256653840) (lf 990893079265771576) (lf 990879889489084556)) (node (lf 1630403) (lf 123158993993780) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 882796792805621798) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 76971182948364) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 13086556184) (lf 945837291111677972) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 131955086458904) (lf 990900775847329862) (lf 12550791339)) (node (lf 62127843434569) (lf 1080977167783411784) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880247) (lf 909835982755938374) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 878307492667850806) (lf 5369200676) (lf 13892968591)) (node (lf 64324987412517) (lf 1135030261869674524) (lf 64324987412517) (lf 64324987412517)) (node (lf 15034163414) (lf 105012487913480) (lf 15034163414) (lf 15034163414)) (node (lf 2023663) (lf 7305541231908302716936) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846101) (lf 1080943082922508304) (lf 891803991053746214) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 6862999539014284247086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 945860935041040404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 74772159889416) (lf 3195173) (lf 3195173))) (node (node (lf 1564833) (lf 1135030261064368144) (lf 891813889074315320) (lf 1564833)) (node (lf 127008023109831) (lf 864791188845625398) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868452) (lf 93464864358442) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 828739302619283468) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p34408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a22b3c55b0acd15b62ad856c88170f7c205415f8abe057a0f1c23f03c54c2e1dd930a8bff08ec2ff475b90921d6a9ddd0e9099643da8c7c5c104c1097e2e5825e8ee71dcc0fb5043a08641348c784c122f91e36424878c8f5b21243d653a184fe0e229c5c19f03b1411e82393a08f174cec3c547d98b621f62205c0690b96102a8bac23f0d461a7417540f781f603dc01550498b1e007c9994bff97fe12a426184bf21192ffe5ff84b70966423a5ffd0a909964992593cbff209228841ae8b26a0930d9c9c54a0786ce0d6c5034bff94be2ffc1af8b40893f0f8c24f5043a08645dc2659048a087130c25f9042a08f4eec82384cb22e94eee25b84b320854ee610d8395276f06440e153b5896e499a3b7c7cb0edd4ece0cb869b091e14129d8c6a307150fb602383ec8c5318a4313859ca75f033c0f053ada75a4ebc0dd81bd1de94ebe78f81b71e094eb67888efb03723e129d5c045010d4ea68499271095649aa9d3d0b324e612d4956449f8cca127a9d2c19d018e07629d1c7110c161b429d0d04d231a12d48be539fa10e490c25a9230893f04ec24f539d87c217c42ce52ff80964bfa1c6c3b907191e5e3de879687df112c1f7539b826212829ccc017003e021a9cbc01b010d4e5602e8260a72717242e2870685a308e4168539187c604c424f538f8d460e32991c71126450f4e38a83d2a71b0f8c24f538b94920d6c52f473790421cda9c4c8cd111e0d9c48e5387808a02329c2c34f02e20232971c23b0b8209723ccc64525c61e629c1c0e5053d0e3e1dc838ea7030ee4351838ea6ff067c0ef537da6ea4de29bdc237012e09da318c6350c6216729bcc237012e09f22b7c71d0add4dde2ec8237012e4d5c13e9375a5be1cea96ac3d90bbe4b549b9c237013e09f23e9c8210fa51d564108754a6e3193c32587069f6f3edc7e184b31f294dbe9b784c909623ee29b7cfb7096e3f0a9b6c58b0b1a1aba963c5cb258d4dae0a681c2a6d316b42e0933684b31bf437c86f704b20d4410582ac88f3156c07a8478a6cf0edc38f822d07a54d9638f856ca6c720fc41e8644a6c3187c1da80e5053920ee427885110754d7e38583c88db3036c06780c70db20184015535d87aa168c1f3535b820a279a9acc5a100664c5a9abc097263920be2d086bf0bf91e3e2d2882d105e212c423878f0f024b6498b5355a5be1df29a9d3370e1e1c1a9a6c71f26994d46344868d0e0d4d3e04f827a8f47212c3d1534d8ab608b42b7534b81ea046a8abd15704d609a485f5157a2ae099c8745113a22616a42d29274a227444c2d09114a6934d2493085a725494d262d085a324c54d1e09d84a2866f0ecc19b53458e561f3a9a1c03507cd097e11d80690552097a9a0c33b258d4cfe0538442a67b1efc99dc8570f314ce60ff820f02351d9e4288766a66f1a7c34e859ca66b17a431c53338476097a963c23b258d4cc61339128a65f0edc1e9532d8326141a995c61f0c894ca630f824d053d4bae2b080ff25d54c9e0538446a64b14f436b53238c4e1c1a990c55d07721ab438341e38cca04ec17341e183c207e40f1531f86ce0d7c60043fb8b6e015c1fd530d84ce41be122807f0e671dfc395c84d0e6509262cf85af21e647b411980410e564c34124472ba3ba1e04395882f0b5e47b490e85ad2436167c35f85fd20de175c901530da1e64c3490e5307a61e1e02837c4cb098a12cc8379219242204c4983531d805e041405e53078b0e16142599306848708cc121531b846600e412453198bae17e298bc233262b0c4412453138bb217e2988c6bf0bf54c3e423882ea61b0c448ee530b8d0a05d41a6530984660922983d2110a1612823f4c7e910961f32982c0190022022a981c7e910961df2980c1d702ad4bfe22c83eea5fb198c35682e8a5f716a418a824882bf1a140ba84ea82b31fa4425873a8123057c0098158811f0244007808ea5f3156c2b752f78d0e4bd63458706a5df0f8497745ff8b820d0403282608bf717fc2b985faa5e74bb40aa52f18bae17f2977c5f101621112976c12d0256084a975c63708f14aee2b0863708f90fae1ee83ea8db3072c0e880c7042604ac95d46d78dae1bb436c52bb8476037401581cb03a24aea974c56108f11f7641087dca5cf17e4972c63b0ba14b8e42b8838a5c3212c3f447d787ba0fba391c7230fad1e9e097815a800f001c00282fb0f4d4b7e425878ea5bb00840ae52db8e4e1faa96cc0070006176413d47d988ae0fba3d3c37b0caa0b4a396c72d0f4d1c9e39387d8a5af0f741f652d5885a1cbe3978794a5a717f4968c7e9109620b23f7c7090c891e96097815c8e5f1cbc3f7478990961e223c8c7a5108e1e42967c13102b91d3641f874ca59b05bc0b9802aa59705c40b6802aa593039408652c780d209821e5c3af07954b1605482a305154b0e18d812f05cd4b060fd820303bd0b860cf82e107114afe0fe820503bd09161198244a3674afc96091b285df46dc96182ef0606437a961d1bd05e243fa960d2c122120bc48e152bfa57e0c1c177830321c94b0617a830b21b146ce8d992bfa57e0bec18890d6a57f43dc17b91b8a367439c8d982ff23c54af623f8c9aa36f46dc87782f723b14aee0328212a56b012c95a52b98092057295bd2b7257200bc0198fc6a5734adc78480391de94ade0188037007a3bda95ac44f07dd) (ReplayFast.packedGroup 6 0xa1c1c754478772511aa40c045262e00aaa3fd2472102132c915547d808a4f02a3dcf8522da099c882547988661182a3bc04707d551d63ad87c307994f9e35093e6a8e745bc1339106a8e34bb40ad546f834214dc0ef546d83560e32a35c53f0ad951a61138541286d519e1e581c528cb1db43e345438e26150aa31c42725d551860cd819d0055517e0b1818aa8bb06840ef545b8ea21f9aa2cc213068a0ab23b8c74d0ee1515e03b9364a8ab067c9c054538dde1bdc36a54518bfa513e3a28834a89b184c36b544b85160a52a24c67d0e0d11b6312846ca88f1a9c1c6865f8cbe1c1aa22c6250539510e2f7828aa8831aac1c7543f8d4214d436a543d8efa4c22a1dc191072a07129fcc3a327f150e61389360a86f1c742b654358e1650ce1e586c910561f02a18c80b09a950be03a810ca85b06849f3542b884e11b2a14c04b07d5502e386940aa84f1c4c29f93c8a84b1d6c3a554238f0e1f52a10d33b0e8d507e1e4941d8ebe062aa0dd2cb069d5066076846ea82f1ab42925415819a031401554138ce605ac26a53cf8c3a4f3aa08c42708c9503e02480dca81b0f2c9e2810aa8174f5c9e58642a8131dbc4295407832e1a6c1bf5405832e141aa01c5c12803017499953ff8b824cca9fec5b107d14fee0b2818aa7f31c2c1e553f78b7e11d29fac75903094fce0d08522a7e301dc08653ef8b9610229f6c20502354fae0c9852d27d31a5428353e78866148a9f2c5a527c74c6c9f0d3070bf94f7e21992eaa7bb089c2a0856ca7b706ac3568522a7b3051c0e14647830a1d8440e46418c8e1b7c32053d784364f5638683caa7a714dc2b653c58e9e1f1a2a1c54327894f463e083caa79f039c23653cd8c3a0fcc23753cb8f92210a9e4c22b0ad91d663b38758a78f0d9c1e253c5844e15b23afc75f0f8d4f0e1f98422a7834c5c04553b383261a549d4c48f0a094e8697d810ca72b1fcc3a353858572023a9c1c625053d4da62e09394a6cb043497d8644a6bf1a54282534f81a2076a9a1c22725f14cb623384630866152a991c165030d4c5e02c805b04254c360fb877aa5f71d4442152d58c5611ea411c69510454b26073810ca31f04ec33282e890bf003c00d815c8db3012436c485d8476463a42dc3bb27092166019930c90af2ffc9d4485587724e82428c5552765213e34f9322909b027c96a43ef87c20fba425c3b5270521262ad9364908f08ec9b44845875e4d7a41fc3d5268520f62ef934e904715549964821807a4bea40dc5a9262d0b3611c82cc848308cc12043cd875e0f3214ec3b5053909e611b827884fb08dc13e427b846e09ea218c3d908611f2e11092c885c30eec17043f587ae0fd219cc3b30671095611a825484a708d4129429f876a0a7a216c3d90859091e119824684ef08dc13b42d384720b4a167c239059d0f261d783c8878f0ebc1e343c5875e0f121f3c3d507cd0fde1eb83f687f30f5c1fc43fd87ae0ff2249c3db0925141e2aa850688db156423647638f961d8a3e4c7cb0f911e863e587a08ec31f2c3b047518f961d420fbc82303ed1db6411876c8ff3208c3fc47bd9046206a3a7c8230e9d1d7e411875e8f0f1ef43c347458f7a1d1239cc7bd0e71207e410881e8e8720843a14837907e20f23fbc83f0fed1f9641f87e48f3b20fc3ce4129909204a23d4c8490f51202e424880a8fc721243f1482b90a2213a40ac85110291ed642887b48ef3215c3bc472990ae1ca2409c8571025201e42b88068fe7215c3f947b390ae1eca3d5c8570f55066641b8198905320dc4224811906e20423ddc8370f751ec641b87b08fff211c3ff47ed908e1fb23dcc8470f711cfe423873e8ffb21343fe47af909a1eba3bbc84b0eed1c864258720900b212c40246eb90b61baa413c85f0dd5209642c86ea8ef72174375477990aa1baa2dcc82b0b7115fe413857e8eef20942bf4775905215fa0fbc77903ed1dc63bb81f68ec71dec0fb47538eea07da394c77103ed06663b1819882531d4c094400d8e520032392c72500191c86390800ca62b08cc2d09314a77f01343eb437d87620df21bfc3b106fd14262aa85088a0b155428244d38aae134a26ac55709a911be2ac846e88570f64215442f87b210ba214c3d908511f661ee87d8a7630ee49d843ed87ba0fb22b7c55b0add0f4e1db83d2a72b08ec9ca52ff87ba4bfa9cec23d27394e3e1dc938ea7370f8c9cd53418b964d029b9c5df26e54cfe1f0933ea68f19949a3532787c24c9a98dc5a526354bf611f92fc87f70f5c1fd53bd8b5e4b5a156c3bd055911f62b0847ca56b0f8495a451d8aba14721f4c3dd07d111261f0844888870f84221444187c21102961c23f258511de2b0847688eb158423a447b8ac211ea1a5c3bb06950d3e1dd834e86a30eec1a8449b87c6126a1c8c3b907210e2e1dc838a87130ee41c442618476098212ec23b04b9098e11d8262a58b08f496242e3847e0b8a173c23f05cd128e1f184a2893b0f8c24e425b8476096a204c3df081113be2af84ee89db157c27644eb8abe13aa1a4c3bb06910d361dd834c85d708fc17542e5847e0b92174c23f05d10a2e11e828a880f0f7c203440387be100a202c3df080911161f08444888f0f8422344a187c61282273c55f09cd13a62af84e88ad7156c2b545258aba1492290c55d0a41147e2ae851e8a47157429145698ab6)) (q (ReplayFast.packedGroup 6 0x17f2052c2f716fe0294265828d1c0d02962d580411abe179c0528d8d0ba64c243c0930f105e36425bfc2f70daa0ee41dd83bd161f0dec5bf8b0f1745366e6758da31b3636e417d8dce9b730ee46d18ceb1b36369c6918db9051a36641bd83bb17461b541de8b7f161f09345874db9aade355c6e78049096613146dc8dc502624c02ab7c13d064954a62299528955b0ee41dd83b717462e941ca8aacaadb0d4c18f5567a61e20ba6bfc78904a533ae67595671afe132ca9284b51d9d55ae009802101b955a61d18b349aff54946bf84b31b21559e6758d6d2a4a398425b8e769cd70a346fb4cebaa4a04bc6758d2f1cc2012473b84af260239aa774c3970cd934fe15e85d099d754946758d3f09663542052c3b9077a0292675d525025e33aa763c049260133ae0248ceb009212cc26293011d8d33ae76784ad26023ba222ac45519d5559608a80888bcf0ee41de85e70149558e1de83b7057d365e6cb9510aac34c1c2fc555f81a60afaaaec09908591e6604b877d0f0a1e0496f8743261e09ec05e931d0bf217f430f87090f32212aaadc37b2a2d4b6e96d842caab3003c96b5557877a0edc99c82beaaab104420d8e80aaa7164c1455551823e04846cd95251b71553e04b80991bee3794729554d8b161852aa5c327063e55261dc83bb2a8f04bc17554fba9f62c32a76c04129d9550e17b8e34aa7f003c00d815aa9db091c6f8c7850fa60f9a131c2e505c6163400d8262814b02941454def812e02f26f5c7230f9a20fa6f4d4ed07cd37961dc83bd1bc717c4058828a8dab349c36a4ddd801e1f5a6edc5df0859375617683769b2f3acc0dc8d7a9abb1ccc12244cf899e11ac4f54d2787760ef49714ceb8bca4c9a36acdf11aba54fc6ee86d5009a1f5ca9f85af1bb91b56a9f8ddd1b2e1b5401c8d2708b637bc2d28dd51bb64b4ca9f8ddd1b2e1b5401c8d2708b637bc6ea82071bc61bf422785231bca00cc67580031bd637c46ae842f0a0637a49cd858507d91b56a9f8ddd0daa37bc22d953f1bba16c41de83b70c9a0afc1f693388dab54fc6ee8d970daa0bb4aa18d27089e37946ed85a526124c1c9784ddb9bc6376c6f555439baa365c2d28de31bd61b54176931b0f024c3c2fe8ddb8d86376a6f3c01901b9378e6f88d5d1b2e1b541768de72a86378c6ee554580be0232aa1cdf11aba54ec6f38df11aba365c36a82ed2a7e377402687d9089611646f78de51a4e16946ea803926360264aa0c77d0f0a1e049708743261e10b405e84830bf154fe6f38df11aba365c36a82ed1bc716ac02093090f0a1f4c1f3840d0836378ca448ceaaa7b51940e1553b8b5e4efaa9cc0992a5b1e143a180c0aa53142c9934df19be213246f584cb1bba54b43c287432a5154de26b953580be1022a99c09f0bbe10baa98c099263954be04c80c0aa5b365c11988211be154ae1dc83bd0bce1f64008828aaa5316bca9492ff0896349c6f38de529fa026498e8ceaaa53132c6ee95278b5e0fa2a92c3b90776548e09d866505d554862f28614aa3f01349de550f8f0620a43364dd58bb2543c6ea551da61e17daa8dd5150481546622d87d6aa2f000c002827d0f220b4aa8ac7850e8602f2a89c3951771544604b80c0aa1f0ee41de85d30bae0a2c0588de4aa1b0deca85c5d926f1542639f8780aa0f075c95c550583b206dca81cab1155e0e5c55e55018b62115c1f454ff89ae4e42a7bc4d729eb16fc2044dd9808a375e098815a8dab0ee41dd86d51bae078ca518de91aba12dc6f846d59b2e0eec1db94f71bb2376c1dd83b7174a0ee45d186fd0dea0dec1cb83951baa2ebc556828f0daa15145d44dd987760edc1bb94f5076e53ec6ec54fd8b5e0fb2a7dd4fb06b60d7c51a54fb94320d7458854f987760edc1bb54f785e253daa7ad4f51bae0eec1db8df105ea53de1bb8dd8a9eb0ee41dd94a31aba37c418a8d96a9e7017412d54f1a9e22eec1cb8bb2a9e30e6c1d08c1ca81b0884a0654ef992231f424189daa9db508c12254eb93ea120465a465f8cc6197aa74c6970d91539e835920f062a43baa72c03d0481538e38e93c8a9c3187c2428644a9bf080c292446d81da11b2a6ec0d10446077aa6dc03304d616a418580810e66091aa6cc1ab0d5a1482a6bc7190d21535607780f10055533e38c94cea8d71c4ca3554d3a78a0f32a68c1910d2e0df2424c22d1091533e113856aa99b08ac97c54cb8ce605ac19c54c9a59600ac16b834ca98f05d427754c583360762a61c139026a084aa60c21f07421c2c1b183c8a97f0ee40cf8212a97b067c1c754bb80ea517aa5cc63701fe11eaa4dc16b293552de17694a3236552d6026815aa9670dfc3da87c0a67b4cf414e54058d365012a58c19f271d4dae0c9852b26d552be13f838e8ee31dc408547538ea61d6c0c154a5a94a069417154ad80ea062aa52c1e3294a0b9218cc66b063152ae0a28217038552a634a86c88f6f1edc0e154a78dee19fc34293910a4152963318520a5fb1bdc97e834ca94704bc17154a182ea13b2a4fc3e307c2147aa4dc673066d50c6219949a8eb31d640df47f5a8621fd2a4ec2e90699526e37686f10a46526610292e8a92f50240e247b78eda1edaa4ac1930a09524e1028522a92306541be548f817a52363a287d4a86f089ca1b548b81b64dfaa44c05f270d521e022815aa90b50741e654838d56) (ReplayFast.packedGroup 6 0x7940e4418d8df21bc43684189831a079c0c4541f83da070a88dc06504c1437610f941ea067446c819830121b9590e8c78350ac8314e4367563fac7e590420f84191e595906886841d1e6158fe79a912508364442b1ec1ab072158ee0349332ac73014cb1256379e1a3ceab16cf312c5a4432b1ac06709be1022b19c73100fd58c60088019011958be02e805b06a158b62089116ac5719ccb14c3f309a9030e09782e6817f030c00180beac4b00d4b12562780be55fab12c07f268b4d1441f562384460762b10c05f080d587e08f95dca8cf16142c0833b28ce006c17546d984761b626aec0331ab957ae24295ea8eeb196c3ba4d6385f2358ab0ec0972b8d55d60179574a9770874a5d56018b765802b0dc039048958662d192f0a79b11fc9e653b38a564eca9e3c21d278d4ca61da9328ac2f16acb0b4db9808236e2a68c39d29a14f4e11393d2a7f3086c9fc546f844e51ba9f3c53927cd50b629d942c907b08dc41e52d581ea4b52b0bc04107cd5856b0a961712260e5445b5617872e0e8c4525615921624b41ce88a6ac27432c81484cb217d584604b85d904f5583e2858446ac1b10dc07c8476a9431a14a50560b8b7616f438355778b8255dab04c27f2b05581e29b9436a9df581c64549ef93de53ba290c1a10a41581e4fb848119755816184830d1e7532f6033840493fb27f420d841524a527f67cf840d1f2527be4f78481090a32f24f7c9ef08fe27f2b01c5e9089158062f085ad0b3957fe031821293cf279c2408c9aabfb279c2428cacabf731642408c44abf3324c27c8a92abef088c07882128f3317643cc505da0ba0bfc17e909aa0bb417418a91c89abb099c6ae807aabeb197c17455f38ac203d41094893843e061a448c89111261672af8c21b0442087c4b555efabde05340a38a34abdf282c0a58ab0abdb0e4c1ca8ab8abd718749b155e98c5e1672a18c533086650c42b681f903fa148c37c92e8abcf039c241861d08dd1c7e116871f0ad557960578513088d578e11180d126955786112932eabbf130c2608e7aa877086ca1d4d439a8634ca704cea92b463822aeec65505a1576e18a83011b39575e02195d6904308cc410935510795766150838eab3b1134ace47dd8fba1e12aebc05d2ac9575619d82e70036519aae9c1d70121574618d87a6ab9f357404055cd863604bc024815aab97012c96b55c98ebe0f22ae3c1bd018121660298858ab8b1f543a28deeab8702d414a55c188d656b2adfc7a3059d567e0d7959e9c170c4470555bd8ab6157c27f55bbab1e3992adcc0452b6f017404655b5825e0ba2705c2ff1c1556ce6f6840b1d1d56c622895889be337c498455af88a64cfaad6c0570b6e0fe2a8cc04b0b625462ad5c00d0fda545aad4c55f0ac25612ad3c4570b624efaad2c5930945568e2ae85612b4302c42f88448ab3f1ac42a5559d8aba158422184410022160c3eb559b8abe15749a346f38df61bcc369544581da5112a75c55b0ac2157ca758c84a67b03b4312933cab331cfc39a55978e1a187411084832b2b4d8c1e655938e7e0032ac8c70d078d4d8e9b187c4ab1f157c2ae958c9a8712cc6a1558d826212729a3c3e3268d562e18a8246ab1315742b095878bca1102ac2c05f0809560e35681ab071d56061d1839d14a950ce385869528654fbe03493eea7db07e49f6536f8e324f22129c05704a53f162e8862b26a13c862e094668f6b20943da837c9e1b3c3417f83011e113c3678683151e4d15fe023802d091a549c2bf8f211e7612ac9b78fbf08ae112c7d98fc51f521694aa0931b06121a3c7bb55418132175caa0557f8b7e101a790c4b70aff549c2d78047009a003c1ed8f091e4608cc2d486532afe115c2258f191e423c5c2eb857f25ce545c234846b080e3c52973d2e1105a4b9a2bfc5d70b6616fc2bf8f150fda11aca8b557f809a011c79184af1e3d55f633c84e6aaf708cc41055798be2111aabbc2a1266555d608280c2824b026405e409587b6049404a8720aae755bc38b8706aae30684292556f8cf213faa8bc0992a2d55a60d7854eaa2f175c21654c785164342a33c33b04c14b4e35186d09cd71bdc37786d09c971a14a634e078132175c969842c8f734c241d587b90f0136e601c80331df92dfe14281a707111dd609382f705a61dd498445759b7215d4121877d25be1e8c5bf4db9859e545c39687830481358e01e837b023e09f43c992df0e5a1df416985752611357e2d5804104893476285939a96ff0b3c166857d001609f2587c5ab00824c223bac7a30ef91aee9fc87290f7d1ad626b847a8333086ca3340a5814a38d46b484cb1c9502960528d2f0332347232bc6d5046a0ee41de8251049e1dd439085d301260a2a0ccc4cb1aa102966cd8ceb014a06646758e0d05ee1b541dc83bb077a0a345878df6833335b401e8e0d05ee335418e82931ce21694984877d0f0a1e0c3c092df0f461d549878e6b0f760d4c08f86d5075a0dec2ec8d5f05a60b3413c827d0d761ad432b8333049a0a6c14c809d0ef62dfc0fb82170331357e08f86d5075a0dec2ec827904fa0b4c1d483ab059a17dc14d8299013a195c32c870d03660ccc98640a5864a02923bcc00b05a506661bd87bb074e087c38583cd0f8e1efc0fb87790246027434a819896ff0bb41dc83b72ad2053a052c0a51ac6132c70c45e78bb2))) (q (q (ReplayFast.packedGroup 6 0x1214a2b5459877a5162bb0c54528995c7637c86f10da21926324971cab8b57141f3575f8026006c046575d8b7616bc2e8575b84da1e343e14c3398a630cc1ca8aecaeb32a7c59c839516855a66b4c815eaeaf005400e808caeab16ec31c575390ae2ffc26084a721595d4610f8a7ca57b4af4656574f8b620fb2ba6c18b2e971d7c1e257498b8611c4b10574780ba5cb2a76c5ab29d95d1625b900cae470dc417541a7834e0e3a81bd0372e4640f281bc4b3099640daba1c22b269530c61ca8c308b8b171412e56fd89ea317a9e5d3cb2e01300e601835f14c545ae8b58f8304ce440a8afd1551eca099c87350f5adfa5c025b8c4f516e13d365118b4306ba2ca279ccf4d21ea5d0c79c4f4da2be5d0c1328f4ca2bf3dd4133915eae8709ac13490c88e6705f43995331a3124cc47d856f7a6ae4dd4b0853cba7965bdaba0c0f302355cfeb7e93d4ae7b01e40c5573b88fe2daab7ed3cb2df9376e04f8ddaae7312ac25e92aca157130c25d84a921555cde2618f129f7313142568fb8a2c309ac1339160ae6b09a48655733894e44ba836d06520ea12cc8365423961e508cb0b5731864e5be418f572f864e0cec1924733806601f43999308ae5b1714999572b8b8a0aa499957298c1e0632b93d727099612d490b5727a3e612dc8f557258a7206b278dd7251e263c6c2598f22ae4b5c9426584b51f715c967cc84b71f215c8e25a912eae430124b58571fa21e40c425b9114ae3b16ecb8dc5ad0ba15c667b890f304ce4572b8bcc8509ea29c2b87c3952e1d5c565a58aa3072a2cea959cfad224a099c8c250c3a1864aca957cc3d06ce29a2861d0c3255e3cc2861c26904d6430a959d15921de099c7b652af84ca3d1a954cb6308fe2d7293ac4a7097e3ee2934d2a924de49d42549268a5534aa425384bf255d4aa695984b325515c4e2eb93e2adab1994b6a551b812e546ab88c5a5048d51462ec809728a202f2b76c5a3222545fe02a805322fd5a8eb7696a2a6c71c349b193d6ae1f06440cc570d8d36141ab85d4c3093921662d28858ae13087c5385707843e2252b82d0ab09664242b2bcc452cae319ab81c46b12655c0638683ccadff16ac6f456fd8e1a190ab7dc21f0309306e60d835d15215be60978156adef1c3431f56f5886611dab79c70d0c7e5bc69e593d4addf07ec105811aaddb087c10d8a10add75bac1cb83a315915bae61c839515fd5ba60698462adcf09fca5e54098d2e0644a0456e58d2a064c2968504a813502436456e385d60c92b54c9bf13a91c0e38287030bd60a2cb5480a904255b861cd8c1eadbf27541d289aaadbb015c12a53d98a5e4f624dfc98713120e744df4ad787320e6c56b4b9f81ce03945cf4987872e0e8c4c356db861e429ab6cc21f042e2622b6bc60f0b395b5609d84a0ada73ddc20891f2ada358b418596cfa4c64a0c2088fb2ad9b279c4eb56cbad960e841d18984ad97264c1cf89baad9307e42b656c7880201aaafdd5fb13a15b1679a841522315b0e00a802301b9379e0078de6ad4f3eb4b539208ad833dc4904841523f15afe0a881d8acdb1be437f966cad7b29c423f8a86ad770e6460e4b7f85aa2dfab5cc70d07915aa605696a8ad6f2b4c610839d18d15ad61cb8ac6ad67473417b912aa37b43fc8de82ff247d5ac60988156ad5f0e5c56256ad81ea11da078c0f100d55aae02a906f806641bab54c5eb051549f64fe8fad24ba104493e56a782f64282b52c5c3080558962c09624984731ac56a839d184530260b28163181159c6b3e9670959b0e4c1cf83a115995a8e531821715a55a8692e9293095a4a6ab12c5830c71028e2d196248143028c05082128203003c0088100ad3f018c203569d8586526ab4dca11029a28fab4cc1752cf60d42b4bc02102ad5a5602d8176ad2708fc1a8536b873e4daab48c5bb0ba15a3e00e8406ad1b16342c98638830f05141cf8217030e0f22b45c147043e0e8c2978845030f1f0c3e3875b0eda061ab44c1fb09d551b616e946cad0f0d341a581712665507e11d823f0695061ea0f8186904b155c9d98695102a20923dbd4d1073a06443db53cd81da4f32af4c6332bd15a1616e838cad0715049e4437f872e0dfab40c04902ad59fe27584e702e6101ab3ec3e307be139ab3dc23f07c619942ce567985b20d32b3bc313226559d618090e0ace7019c1a85671a59a13b2b2ec4ed2cba139ab37d38d0a4959b6292820309dd1fd6076816b0fe95026a0481c2acd7059486e47f587e619cc3fa5669828e071aac9d5930181599e16a930aaccb05d41a85663845a51aab30c16b09a558de0a3814b15752cb60b18165165907960f296368feb1fd4237565f891e134aaf9c2232be559760b784a0acb7080c1a8472580fe1cac392505d8ebe224a819d05d20651d6610b8759030d596629a8522ac9b59347d8565788fe3162ae4c21f028a0e7cae48188acab04dc10952218d861afc91041a38356068c250565382ea0d3ab28c041048d35fe6bf877cac9f26e42408be69bd301046f4551daa3a1e0296cc82d106a4b7c3c392d90489593693084112501094e2db8252ac9747a47b6841123e9469e8d091a708223d5ab24c21b2c8f0e8c4225645902a1f02a54c039260637baa4bc039017e4c0ea8482449e1b064ca4b94a883cf05140c141e59e1a3c8c17e8f6283934c0c21741c7838e) (ReplayFast.packedGroup 6 0x15cabb8dde9aa716b47398da91aa634c46c9c039262a38da6a9cda919aa16242c385850aa6010cabd8d6f1aa639b42578e6302625ac49c681d10396136c05094809aa7010c0eb8811aebe055a400c4871002398c4088d19896e35ba408c4871002398c2d68e731b52522467a8d191a62204400d8049095e4c047364d198066194c2aa8557020a34643be8785100a1d0c249800b0179346698d976306160bfc1338e211c1e4d046ef48118ca60124408877d26b238da408c5890b0e15542ab92e1100a1f6c2498e55023a029c0154801890e138c733841f19ea017c40093871add200624384e30986399a27dc6bf1c6d138e2c285811001121e2c485870b0a16042a9841b0832103424384fb1a163a2466c962700be12cc76284e3099613146c3939b1dae0114098850f005603e410981d32d6113ee2c2858109f633e42598d071003135c20487df80364e3227dc4fb1b5e15c42598e868ae301042c2859f0ae234dc3ef8b0f2a8213142658e7f1d1a34746b947df85da0c546ec8d728ae313142658e8d2e4235ca27dc5812a6a135c25984cb29123602243c5ad0b023a4468a8edb2a6a135c2598ecc810715c473c808329fa3462041c4fb1c6215c473c97e11bd6364c2ac8083090e122431d81051aa6374440087df0b5e3a4a041c4fb1c62020c1358dd08107200c39c87fb25c213ec7188deb1b2605ec01885711cf25f842ac85550106020408280091aa610aca14844f1d4d20063c38031061209acb8895191de11f6e2ac85550bae10a227dcdeb1b263b4468c97e1100213ec3ed48018ae239e42d78ed11a325f846f58d930ab23a4c31d8487100213ee40885570d1e3b840be84fa9d275f9c2e885bf1d253b462b894fd1cf115c66f58d93007e5f847688ee10ae2167c1f387d50f0e37443478e3106122c3a768cdeb0982364a2b8cdeb1b2615c42638eea8ae337ac6c997e1096a3b442ac85550aae15c43e687cf0e461ff4243863b2fc65f9c74984d7190a14cc64157e78ab2155c1fa85b30ba15f9604c842a8ae337ac6c997e1096a3b4401f85590aaa155c9ae83e71de215cc2b897e308a211747538d5308521fac39387fd07ea122474981050b7e135ca9a8d18afc7155c63984fd18dd5f866f58d932fc239e420d8419081a34647708e930b7e54d426b84b51da15f866f58d930ab253f468c8415083e00c47498ee10b5e16fc96b800f009610246a984d7020a3b4425895271dd6115c2258ef102b23a9abefc04d25ad5f6638c93dc9bd737acbec57db8e3a159a6f9c05507ed37ae2ac85571ba216acbef8d192fb637cc74980551bd60fdabeec5592fc137ce6f997e31dc137ce6e897df1a325f746f9806907be08ecbed85590aaa585c3e687cf25c21ff424481051aa60124bf2802b0126029c2158ea6afcb04c42538ed0afc73744bef8d192fba37ccbed93ef0d1e38c427e826b16ad5f7ebef80451ba21564b0b87cd0f9e1c8c3fe84890206021c2ac855700a2017c1fb8e92afc3585c3ffc7ff09115f7e20694891d255f76bed82672dfd5f6e20d97d9aa3e39e26aec267006609143c2873700a602042428d5c832b4b7c04e827d032a1c82bebc65b05a15f56017807eab7f1afc2d085f68aeb099419582410aea1df42be95beafa7120c5f257d1877619ec38357cf8e1a5e62abcc0b12af1172e03485caaf9b173c2e6859caf971c74315856d03fa11eabe0d7c1062a0bfc82d57c9932a01d450c57c7946e01cc4d645cb8b96101abe2c07900ee25babe1c68109d940ce20b9032af8340c418090daaf7f197c17257bd953a01cc50654e58cc21974383503b898a132c81d414180f60504a7257bb94d2275c0398b508fff1ffc3e853f1844212049f857b982a2054c07b538381da4e0abdbc625049a212abdac1c32f671d9c3e083c4af6319dc33a859caf5f121438687cb25f65382a5dc22106ba51d4a5d56d78c065b5abd6c3f129715eae38d83752bc15ea630e84830c85534e11094d2a423484490e84b323d95e9e33d84fd02ea594c275835106e2463a0acc12502b2545abd2c22100e6534ea69810ca95b0874a56475f8ebe5c02bd1c6dd07995e8621f847caf3f17eca2780beaf3b008c22344e389c6019c204579b8cf213b2042c3a30331020e0428001010557261b195c8af33187c0729456af2f49f4bcac04b27795e3e2c585932f1d5e4e0a980d703c15e462c085852cfe5974bc7c4a10036101abc6c5e508915e2e20196a52f13171c3835779a9e25de2bc3c46508c25e162d892d6ada75b4c8ff564f802a007404549b1ac9e5e0c4d6847f13615e0e24284831799593eb278bd4af031504a67577f898e42c2bbec06308095dee11083caaef331241c98c2aaeef088438695eb07955dd6a69810aaee75dc423a568f8b225a3abb8c40900c64ba2b5fc1fd040a033cb1196bf02a65352bb7c61d08fe1912b21c1752942057cb1d96428f3f173c2e6933688db511423687f90f3d5db638c92f8aed716fc2e857698bc64d4254cc39715315d9e2d884570c29293e1b3835b149d5bae54d8b4f073a2cd2580c39716015adeb7596b6aecb324c62283a315bd069e14281a6ae43075cb9056ed8bea5bb2b6cc21d2db159663509658acf319fcb3c546d8d5a51b2a0cc62528315d8e2d2961aaca71a14b29563b8b9658ea973c5a525cd3f162b08fc4a8af)) (q (ReplayFast.packedGroup 6 0xfc42b681ff1512320c03a8147030a1d743f284210966131476494e50935199e2aa855719864dbc641848513e510de2aa8557086e199c6b58cc30a8214fc57b8cc71512051c2aa855719862a2464184f103d607d43478b6f00f206143ad87c327f24d9c62e4d6b8ab2155c29984331969354e2598cf49a9f15542ab8ca08ccf10dc2aa85570f6e199c65047b78aae328a333c5110a16353c21b85270002020c2b185350a6e0f842ac85530aae325c4a18ca715ce10f43358bdb2f6229e40a386672bd211ec10787068ccf07ac2ab866705820b743db8c2c9a9f10dc2aa855719463284289850b086e000404185530aca0fa427d84730b7e58d41098d6b19a913ee2df8402886f13ec6a984fb000215642aa843709fa32ec6668c8b1a8312144fb80f51a8110de21b844b09f6353c1f084fd000215642aa8cbb0c5617342aa895d0b3a33542aa855316e61a2c3478a8d0cbe3884985835f18313506bb58cd7ad2211ea21bc4fd09f6353c66b8437015e11241028d4109ae11ec31580012d21350627d8d4f19ae10dc0578449040a080c1f080010106350423d84dd07fe15544ae82070aa636a426584b3039a360266bc4fb07c2000404185590aaa154c0fd81fd03fe15944ae8cbb19ae350423d84dd07fe132c2598d8103a636a69a9854a9a831bfc23884ee99af000427d85590aaa159465d81fd09ae334e23d84db8c565a4221bc4fb1a9e020c2ac85550aa610dc26d8cd7089232ec22080110156150426596b119a6084a66bc43709ae335c107870508f5335e27d843709b6135c1f080830aaa154c10980ab09fa25742658c8b0aa6103420d8d7319f204c4a40443789f6353c0418437088212cc2aa855319ae36ec743840d18e110de6d484fb1a9e0f8400080830ab215542a984530966335c6a084fd12ba32ec6c784371b7613bc96680452dde341c08289f69b77137c23982129b53020c2598d6f8996360227dc4fd09f535ae2598cd689f735ac21f80830002353c27d8d6f0a22142c26584b31b02251c66b85531b5231cc022841b1a0d35ae04184fb1ad635be285855908a214cc29c8433197e12cc76686bf1c7d13ee04185591ade112c22885330a7210cc73984fb197d36ceb05859c9adf13f46b74daf802a009c0ab4d9380225a5a6b7cd6b0106000428583e91cc612dc6b78cd50a22353c1f08553087e251c6c78da9008a33d463984151b26393a6d4c3e11b1e4b342778d9388e24bd26c7c5bd0cfa16726a7cd4f087210f46b5c55909fa326a6a9c4fd0aaa32a26a7c5590aaa13f465d8d37886a32a2692c4d70a16583c2c9849a903f0a84b1d4803856258ea400c6bd0bf51ffeaf4847508f6029c07e802a8ffb1c642b347fb9a16130c67147db9b12130c76b47cf897613246c345718072206a218c5590aaa027c2ef84308a631c4ca6640018b5e0002271c4032c42342c26b8d0689133b2426b8ed6890f1ff43f5442b8036055a08ec5550a7615046454071905a4bc2000c5ad00e2000404184870ab239cc215811d0ff620b424484e308a614c2271c11d105a138c298ce550bae20bc71b44e38206160c05395291cc6354c40080dc823b160c97088050fb63954a94811d1cc510ae0008d31000239cc04184870ab210ac24488030f0e364c6d4442b800210aa1face070cd64c6a038c0010106155473685ad1ce636a435e80711a620fd44198835103e1e1c298931b2af606bc17680911add0fd62d68e73090e1af42578e630b3e15642ab85fd0aee10ac24487fb0e460fd472784bb09c6399a215c103020a023c67a40718002020c73685ad1ce612bc73186bd1b52167c2aa807119ea010c1468df90bb217f44198835103e1e1c298957b035e5ac46b740718002020c2d68e731b52167c0198e6d0d7a0a3471b8df9262a17649f0405f8ab21554bf240018106121c2c280010b5a15c43e687d500be4b843c380711a2a33a43ed84b319fa341c285939b2af6338a038c5270f9e1ff43e692e10b061564259842b0fb6122408280711a4a36eca948db280e3167c3ff80711bd11ffe3e680350faa155c391855907ee1e1c98a92e10fb612cc2c28b0f1ad60bb46e895d31a8253fc69b442b8b0615642aa8dcd2fba04146a78ddf0856027c1468e048ae3167c41f8d1519d201049ae405f80be1314687405f8f9a1c8c2c285590aae12cc25f84c509963b5c7648d8929fe37cc74640018106121c000805f00a21ffc2ac8557098a132c2598d8f0f9a1c8c1fb8daf0ae23a1a6c7d61726ba371c6ac8dbb00765c84692400180024eac6c74dd1897e131476b8ec51a3a3a726c7cd8f099635626c7c7ff0082585c3ea8787262a35aeb0b87d50f0e55ec6b547ff80023734b0b87cd0faa1e1c39185ad0ffe4eacabd8d8e8fff15642ab805100be0fdc7484001820616142ac8557097e132c25987ff2fba12243fd87fd0e461f3c9ae800107ee36bc6ac8dbb29fe37023ffc1030b3e15646e887ff07cd377e7728d4f1d4a54a47664dd1808237362d68dcc9aa7075c68c48018092346208ec6530aaa155c249811d02423b1c6b744878b5a121c7398da90b3e20047278413082a399c67a8d530efa1e143c087230e864c3c6e88d311bb304540474dd1882a33d42ac8557007237446f780bd1bf200241fe85b71bbe0174abb4dd18ab2155c24285f9262615dc6fc83fd00a2) (q (ReplayFast.packedGroup 6 0x2a3226ec555195215642aa8cbb086e4ba42ab8cc3084213841ff895d07c600042a984350b3a19842e887170e0e5f445b983bd0daa30641268ba0886f155433444218aaa156465d83e30002334c2aa895d0ab232ec2ab8cc303ea000410597c309da1bfc33e84751a6e16720fac5590aaa155c21b842103ea330c65d84dd09ae11d4b56862b13ee33342428c8a89bb10dc21085590aaa07d465d895d0aae330c4af80010106154c29084dd07fe322c35a92e9040a07f410780f513ee1214666894b0cce4cdc662494b9296253c96b804b03b1253e4a78d6f1cc5253e2598d18929715544fb8c8b2a3e2a3403a808f1aa6341a35ac555084207d4334c559197618ac0008cb28ccf155457d8ccf0a9614bc6b9452188ea11dc37f851d841613ba244c2050a4907d62448421086e00042ab81f50a3a0f8c29086671996259c35a4667891210dc21081f50a3a14841f180010cce19a429c87b7128e1ad2333c437091210840fa851d0a4218cc000855709ae102400792d7194614e4324845e8a43155c9748475040a135c66593e7194514760fa8489084210dc000851d0a420f7c4a592e90cce08144b386a10a49252e21b8489084207d428e85210c560004bb5451d8a3a155c6658539194507d621084ff086e253c4a18001084212244a584f10a420f7c4b18667002a24e448892d7112a251c0fa853b1169258e0008489086e253c290862b2ed5253e0008437084212241f184ff09ae125423a96ad0c5657a449c8877090a258a4a6c4752d5a18ac4fa84851991252e28e866909ae13fa334c47508ee1be4a49451d8a3a147c37c94988913108421b80010ab2155c65a894d129e19e433484890a3a147c24b82030b7e13ba244c0830002155c2ac8421196a252c65f8669150e31f421b84f1091a12544f183ed19c6132424484151a1d278e2ac93db186e31f44a7894d03ea2bd49f986a92f9a4af44f780d108c107d629781f48cd315642108557196a252c65f8a8718fa253c4a684f10002154c2938669092a143457889e30a762bd40fa8c3707722dbc345960b0ba12dbe314957283eb051c0fa4af18cd212342ac84210aae32d45438c7d00020fa429d8af5028e338a334c5270ab21084041894b197e2a1c63e866b0cd210dc278800103d61b844f1853b15ea051c4a18c37073a50240fa92ff25ae013468f802d1aee3564541d5412635250e0d5941683eb07c40f581f5073a070c4a193f493c710842ac8c9a929715642108437129614e464d494b8d42147429182070aae156465a849509b21a844a7894d0aa61a2c36796010e0d1ad624a95e8884310dc27e842112961ad42ac8557197250c4653494b8e3210849e984fd086e13c42ac8557129607e40fd81fd0aca08b4291851f0dee1be424f868f25d20d345418af118ae30541ae968a9297108438c84fd0aae15b42998a7909fa1c6421093d30ada14cc4f180830cd6155c4a587ff17b5278e2ab8ae692970004210853307d213f4278855712960e8c626494b828e07c40f581f50aae4f643b4875b030a31bc4a1c41b1c6d108638c84fd010615540f881eb0dc2155c5448ca1084215042b2853f15ee331c3358beb0ffe31741d193d90ece4f423ffc375265d1ad638985352d925962352d3370e0d199e23a92e909ae0ffc10284970a491486b368474892f1a94354859c887f18ac9744437928613f4333800107d200041f089430cce10dc04185210ffe1ad42ac866719361554654843f128e250c21b83e10002020c2a984d7092e145c24a95e919ae131423d8d8919ba35240fe80f526b6520468747ff8ab2326c2aa8ca9128e1ad426b8497092a1ffc66b84c50092362235ac4b3098a3b22290c083086e199c4a18e6d0ab2326c2aa8ca91c6e1b0465786a10dae1b4c37882931a6206f45758521257e1ad24a1c6670aae328c4a58667086e0f842aa85530aae250c6508c6f087a1c64343856d279207fc4f18485194a18acbe686a50e0d27ae35086d29297199c2ac8557192d199e5f884331a8210dc4a585570ab232d49b78a8318f227ac03a86669297155c2ac8bf10866350465a894b086e0f8438c936f27a631e44f58af1090a14bc65b8b6f1971350627e8bf1086610e421b8001010615642a9894d0d1635ac66e8d411ae73b2425984b71cda547c6c44d4187c235026b5c55917e210cc63e868b129a10e41f080010106154c26284af0992338c66a8e631a83145424a8db299af132c2648e6c998b1c443834489899212dc2448e8c98c703d423d4bf1886e10841f08001010615642aa855309fa2a344ae8cbb086a1a3c3458bf118c60edc659862b2f9a2dcca72865f261630641af8e2b095e38b2659c5551916156465d8d4119992fc60418001086e10842aa84fd0d1e156465d843519162a341f08cc513ee03d45f88cd7196638b266bc0010106131425784c919c6398c26b8cd699c70fb4a8f8ce31b02105426b8d7297e3155427e8c8b0ab232ec4ae92d516de137c1ff8ccf0b3a19ac5f88555151a13c40fa86e10d1e59e45b98a4f00f243743608e2c998b10dc210855509fa322c4ae8a8d07c213c404181f50dc2040c2428075199a199c5b78ccf0d824374659c36716e52dbe38b86090f3e1b3a333c08f1a1d108627880830ab215542a981eb03ea155c6598cc30cce3314a7194372f9618ac38e89f315ee) (ReplayFast.packedGroup 6 0x1a6c390850702420b140b484910252205a2dac1951a2216bc2b0855d0ba2162cb1884488aa7025c2ad85610f0a1e043a1930f017a4c4c08184438c7627ba205ceed099612cc4048d8a832b352c77685a912863a840ca95a31c0624e4a544195ab46380c04b884f0b52253401c823319b6157c2a9856104ce37b42058e8f07ae25147378939088611344a580bd1dce3adc39d85d928a21e649bb96f7032a1ddc35f86b70d664c6c16286230b6a1ed2221c5c12b46380c2ae85612b12110c773801926660a5cb7b8eb6928b568c70180970b5200e44a2494fa91e20fa4a1ceed0b52352c01c80991286099c6f685c1129e2514737494f884e01b46a585af127208442ad82010ac217443268eb702361194b664943813200e412287850e86250a4a6c55f0ac2014c02a95b2929700e4119800d0e7e250a4a2c853107e1f543a28943817a24e60828eb680bb11acb0b87cd0e464b84ad68ded0b8201749998ddb0542380a429c55f0ac2104427d8e8e90a3158475b840d08363a3cb138d109013563c76541218242047c404484f8caa194c404ce172b363b2a3fdc5b12a411f6e2d5841d1bd11f3e6bf82448f6f14a4428477180ea0612374c52b29291b8607287708dbb1b7436d848f09a6141431ac815101118061de86350e0d15a611180cf03bd06a606d8466834b06a40d2451da5ae1396007957e89c74b5c02681e0892b08ac2b444718a3a11ea214c3732bc110861a9936683eb06ac4a1849f03e90ffe0d581f58d5a0e320f8c8530f920f2a0f5c5bf2a69047631983ff08f5020e22886668003020c00081f5084204740f892f903fa07ac21484e483d704740fa81f125f207ec21085670a6a14cc9a194cd03d64d3400080830cf25e6ca6b962706a60fa42ac8a77193e27846258ae516ba5a2c03984bf19e907c638c811c83d7047438c811d03ea10842b3853326864d3423881f103d6155c6268ae714f20e8c9fc946527b111c608e81f50842159c29a85330aae329a214c42908661f5c02687cf0fb6142c23884c3096e3b12238cd87095236020d2c1a5005510a621484bf097612a4736850b1cc510a673384b3098a3b142858ed6823b07d40008559023a31f421487b707da11c4209841f19f111c674484151a1510a62df8559023a31f42ab8cb503ea10a421bc6792cfd10a6203800f2c4207d4000848d25ae1804271841b1ccd047621081f500021ba42a981eb0dc210dc1f18471092a10a449c95e90ff613841ff84970b3a10f497592e9172e081410780f50a461c1c4ed8717192231cc08e93e70e363114bb296f32ef617d43df85f3267650e23fdd5e908ea11ec21e820b2f861672214c437084211c424a83e303ea000421487b707d24b5c21980152bd211d23dbc7b71cce103474447b7882610647274429886e1084238849507c600041ff8429086610f44a3859c885311c41ff8437084212541f181f5000215642aa87b707d20fb496b80152bd2125c2ce92e90ba6081429184570ff6107c74e8dc108523b6a3fdc5590aaa33f46748d1508534b9c21447b788e20ffc21b84e108420f8c00087fb0832180426d92e901ea174466a85530f6d1fee23883ff086e138421083e303ea00042a98cd91cce106c68584db25d203d42e887b78e2e1c1cb27849688e310840fa8557190a1edc219884f08e216fca9a87fa88e3155c64284210f6e10cc238884f8aae2532238c0010b7e556420444378842155c21b84710866328a3fdc6011cce106c6854601883e106467a4471884200042388525040a139626d92e888e310842ab843712aa255c00086f927ee125a21bc42103ea10dc27286ff0df211c4a6f84ea89cb07d421b83ff07be1084000860104164ba421984e5128e125a272c1f5086e180427283ff0aa6083438380010e2e1742300c1f5093110de27484e704161bfc23d4421886e10840fa80010c02020a352c223269518062aa8a8d191613e476284b3096e399cbef8d86886f07d42aa85570c021a9421b8cc68d6b5db433c96888d4b19e40fa842109d607ecbb64667af3a1672300c1f508421c4c2b392f90a7e07ec6a784998cf213aa21bc719269a155c2aa8c5d26862bdc1d184370ece1f049fc44378aaa155c54481f103d64f62210c42103ea126438c9343086e153c2b344378aaa12640fa8421086e1374300871925f207fc00086670ab2155464c466787c615542a9862b29ca11ec24d84e107fe2514352460198e227942428caa893310840fa849909bb1c64a664499884207d43fe8421086e07d400085590aaa154c2a0849925f207fc30084dd150a2bcc4f686b509f2051c03a8d871a160114b5844dd8c561372300c42103ea126429f8541086e00042aa86b50cce2a3c30084f9011e342a35ad2f903fe07ec2ac85550aa6155c6418c7b0cf25e6c26e94d707fe1be47e2466783ea4d342aa8557090a27ec4f989cf131e25ec33c84f929ae0d4cb454601991a27e403a8a8e89bb0f8ca72847b25d2126c25083ff086a009c2ce44998e32108221bc1f503fa5db2210c1f50002020c2ac85550aae330c65d8c8b084210041ff84e1086e137410780f501f211cc4fb8485195233343338499002612842a9871729c912662aa895d0aae330c1f1855300561264098859d0f9e180442787db08c619a606d854a8ccf155464592d70aaa013402387fb00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x15ae19a8d8505220ee40ff8207076e54146a24335866a36fa1f7c0db03bd0cd61dc82910776528c70a82f70246025402686fd0dea07fc1038edf066a3b0c098815d07de3b5436981df0d82036c5f143ef8246025419a8ec302623b7c2d483b905220eeca518e150caa0bdc37e86f5077a569ca838ed90da2351435f8bb90072206c4fd88fb175e2e2c163877d0f0e0eb632b8e00866b3b7c1dc82910776528c70a82f70246025410686fd0dea1c041de83b7091a13ac2578ed52b4e3b6436886bf17722f245f78395091e0eb455e8bf51bc655c2148c2911c2a549476183351daa12bc76f43359c863b7c1488e152a4a3b0c0918095066a0fbcaa4858506651156091951901290cd676f82911c2a54947618123012a351419a8ed92b4e0fbe25b8d84866b3b7c1488e152a4a3b0c1768123012a1afc2d084b71b0a0134aa48dbf0b0a0fbcb898e9a852336fc1608291066a0c941d6c123012a569c14a83a78b5e4bfa19aced503fe1bd42b58e43052238041bd86fd07723b7c36986c118710a461488039051a3512199c459277d0a461de83b91bc63a6c1478ed90bae0a4214cc0992b8d0a4672182ed0b4a4c243c0930f105e3b7a128c103057d048e6df8a831c2a01042d58edf05fe19541488e4310361e0c41481230d6219b2091c2511db2048c1478e008247010440d8785098a3b543c187bb0e861df43d192df1506385432a82ff04a23b6466c86d5075a025c1bd894526f24dec9b982d306660cd42ed85dd05323a6c09183a708a227e4ab442919b7e351472182511db20a447008a831c2a010440d837b0efa4b7c9b98e9b13f21152541d5251d8612cc76f425184a23b7a4fdd50d05ee4b7c3be931a84a3390c6df804109663b0ca928e1513f619542d185f507aa1b5411a86fd07721bd41de86bf262a1b443be87810f464c3cb0c8e9b1bca38042ec837b128a1ddc1288b8e93f70bec72149f989661314761850b1da927de3e387f909061874073942b01ce120c3e387c50e9e20dc08597a9016a17d423249f58abe51224f9c65f05d527b62c2861493cb120cb9f49e38b82043e1539332821304240f4810e8ec70ecc0b18762931f080c1c649638e16064c296819892bf0e549eb819129650df6371837c92bb1a9cb4249578e365782214c71b085125362a286d692970934072861f1096508408649458caa0dec16749438a1a126a1e1c5a5078524e6b93906c90a718cca9a48518b16164c1749686909f5b5472548099232245c01547f583121e6610f94748ef7049cbeb47538dfe5d1c1a746eb94c230041ac8bbc8d7308f414a46b788c25e342334643adaa0c7a2bac0bf291a585a2a9d7c1238e0bf484943db894e12fc81140b980724c24a8480b8878700e45414331844e5db216bd4a12c76594a14dc3bb02da595413bc67b0699093e16b834882cf51840ec40959c6a1adc1768da707720ef404a8df71bc60a3c1468e531ce234bc2eb85a527c61afc73b40959cee02541bd8e0d19d6369c01c83bb0772548c73086b705da1b542d4881b0ca61e0c41487b1096e35b418d8e1f04ca059c774836882cf369c04a837b1c1a33ac1dd83b92a46398401c881b096e35b435b82ed0636387c36a82650f0620a43be92df0ca616a41ed954f046a3ba40b3877704a209ea0b3c3bd076e09d458240958d6e0ee41dd81671c1a548c730809506361e6204ac3bb0772059c70695231cc2369c67580392a9e1adc17686d5046a33541d68e1f04ca09043be87850f064b7c3a187bb04ee09f414d82990bba154c1278331065e025473b83a7036a07dc3bd83c30d720ea21d3c3ab01720e9c35c82212619154e6d386d51c3e09941dc83bb1645059e0b38da7077a0edc2a9882d0aea00e40198d2f19e60a4c08a8e71057e39dc2ec863b2b7d15d66d3881b1ced154e35b82ed1b4e1e8c2a985730afa4c2400282d282cf1adc1768da70daa1df496f87a30aea387c2a981670afa0b4c167800b049a09da2bac32b0aea001416641678efa154c2b981668aa71e8c96f86b705da09f4005855305a5059e1a9877d0f464b7c35b82ed19aa1b541dc83ad076e15f42ed85dd0bb20b4c167800b02ce047c091833504ee0a6459a8643143a087c3a94643876e0ee459a8e71052634bc6d38cd50daa0eb43218b3d057a265c0828e5a8c871c34375877b106e07dc321821f1ab91ade35b8da72a861adc6d386d5077653e470f826506562c3235bc3b90776383473b952329461adc73047b5806e06dc06047999cee1ade25b8d6c8d670e7460f45b587720eec18d82e28aa7195473b4491843e08844be44438c4a1fd2205d6d70da1017602e8dc8832b08dc04b872082d3157c2b084fa825317042e8412188d62d4a02ec12100ba5e54737405d80ba344442985ab107e1f543c38b0f1dda0c44723405d824204544288eb70ac216ac02081210ab6157402e8ea12b4611547018ee707ce1f449878443262501764288eb70ac2589c02e8e8e824304842058e6e824315840ca8d111a9600e4b138e8f28ee048475b8d4b1d4202642358465025202f439d92e11bb60a3c70141298ab61584081864d13dd04860ca8d111a9600e402385612c4e3a3c1eb82330ab6157421395a32b3a380c7738eb7012e16942ec8553263616d431d9313105a20cc96f874304fa02f40608103032253ac04594ef00a2) (ReplayFast.packedGroup 6 0x2214499846b259221d2454d39901120f7c43f8869118a22a467c4d4f81120f7c1f08f691ed611ac7b64cf980ea3da248ac3f31ed1233e4678024910b10347b640898b2a163c04485870b320f7c1f1891510fe0d6c4428e4b1122353c00b801f011a35ac6ac8cf9057a223c43183f309023e6a6acc5871ab135ae044858f0b0e21fc6a780771a7e218a6aecfa109663e7248ac587122a35662c785d09aa733e44664d4f911602262c3858f0ba20af40444d4b8e3608a499748cf8e36230c6a548bb83f64cba044c5870b1e022401282bb0ba10226044904906a60efc1ae8367057e233c43488c5117622f426680751a92082c662938911521204a0c93950f95022600f801701120f7c66688c3077e0d741b39389119e21a4462848107e601d47cd47af86d21dfe3d7877e8d770ebc0c986ba9a974cbc0fd90491a9319ec1a74081806a02026a2d2910d7e48da31acd310c6a1eda6a0c21f2e0134de8058d2f9a5e405a698c48f2cc134be259901e9a3f0a4c2304d19a5820d4268ac2d50639344612593829a1f0e749db48cf87be0f8c4678e4b1179342e06d81e093cb18744f24d078746258a5b7cb6f097e129c90b41278cb6049a67ec70b29a53366138829499af1c343224cd599aa13d4279888a99ab13c466b85990b0e16542c7889109f224d265dc3a329565194a604ca1a486129c918494b80e6252a57bd53d2ef52b3633d8690931f086c0c981c28d8f1a5438586c6925f02642ef827c925708243834927960a403a491c35305a51e462d5965085a719ec1a54127824e0dec169879126e51fa6206846b15ee1fa4a8b491f833e0e2248ec303161d2466188830f2161245615d802491ff328456648e580661694ab082449153233c1f988cc90e70f741ef927d10e5222616a834b06921bdc4c7487390e60f847d283df1f3e161c2c785d119f25c0c7d64873918a161c2c78d3f10ea01cc4454081a68a020240ac6f70dda1a42404c70f0d211ca62db96dc8c1342c425a92aa804b009449344d187be0f84b564025804a134449794271231009646182bf09a224bc00f80170052009440486090a7e249a304c4d1125e007c00b8029004a202430487288fef13c4ba944d1924e134445483dd07c224642a080db08c11ca61ee83e108bd13464938919118623941ef83e10e5224ac669891f102a248c26893b310e620643fb89152d5a4f3448e48158e3214cc65d44d18326155410c88c311ca039430f8709076a0f7c1f083e32766123c4128819102a33643b9879d0fee0e7426893612bce213493c47299232230c47283b507ba0f7c1f083e319f22474444855901da085c66a85270a6618344918463032602d40a381c10eca204c39493b302c623fa67cc3df07c232da461c2b1118533d627f956f09dd33ce336865699d30d0c1304ce3844a0f4a461c2af1185337632080772741336e1ba936699b320743b793d91111335e33c967c91ff23fc725891e91870acc4614cd587ba0f84306845e997314dc65c4cd38cf213f4b3e48c3999a2474495861d10e6120c0738cd3125e1c244618cd526c9334e9cc8873118624ac666891d0906334c4934cd5843a2222669c029003e009400b88090a7e0f741f18f8f1f5612b47d74ccd8c6e0f7c1f080ff08f9230e439888900e6230a663c1fd055933161ef83e10c5611f2661d2a724da12cc9584cbbad92527a65cc1a1293d32de3158474996b03fc95d4cb385aa09da655c31121c1329e33d834b0b825a1a0cdc19b02a20772652c661093532861d18290959b0a445669512993f14bc5754c9ba41e44ac181923e99330dc4b334c97a10a441c18a924c9907320c18886569907320c81e82fb2055320e17c831321c931ee383851511f531e636686cb0e0d317692e929f0996428262bd0a7096a4a6261dc39729d1154ebe08552964b0d8c1ac8b24984b17842f1870698471a14b4c4c19a16240e417f905e982b1844302859c942758dc509814d14812fd694f90a12516449441091aa9603142c2a54acb98462c0456583a318752c061ca8b0097e3075ca674bef950a04ec0af4beb82de12625dcd47f177241dc25f908697731304261923097430e946124b8f82de13aa5c5c71525a52dbe8f584a923e52c3684984bb21212c161ed90210966409a57bc03b07cd2bce33d835095e303d4077844495871c4c29f8566955f031c6c9477986f61de413e4a8f88a25482546c03b012e02f439d874525be1f5413d857307cd2a2613f82ac950f43fc1358f7e90771c6427e94cc8d8b1b1441d863e950b1a14b3245538aa64452541c50b2da9278e03089e293f717b4288844693f3173cbd84945871a378a47dd4e5094120a628584a08cdb0bfc188831520b1195e32b82fd061e470a32bd08705ee41820d8c0e70ab21f0c3e3875b0e9e07dc0c181b1020d17769e281088bb70e549eb456b86ba43d222ac191073a07121d6c52d1e190cd61ae945e8247048c7214291aa062b3456b8ac282470cd46c2829107720eec1de8edf062636fc01e85a902464c243be878708aa3b6435f84b7177223ec5d78b8b1d86549470a811f0caa0dec1d64455866a361476f8313024611542b541238246025437e86f50da61b442d892ff0dfa1bd436886d3066a361476f83130522048c04a83b903fe081c6a281d9036e2abc25b8ec32a4a3854a95837b1c01)) (q (ReplayFast.packedGroup 6 0xe6c1d28911123e22d2043c877003a08ec00a8895117a021c7a048bd90ee225400e8015117a021c795489591aa01cc44a48bd91aa0cdc00e8015049a09941338905010e0dcc7b248b984d24312454c0e729a5228645a83951221225e438886f072a2192448c21f06ce03b2014c2210e1a00a2447c2212e0122062a092be866f220419b488580e6221a440c2b310ff16242c885d090f314cc224486b9fd23f641338ef890af1c642b6484584160ab23fbc22113c91d661cb977a8d730d9cbd246358ce618d21acc2fd037d0cde1ac83370aa7193435c43378eb223cc19b88e30aa622849fc87c70e9e1db41ac82bd10d60e8c477821b075e02d4b61896311da0e44a1888e111d606442ac80e7037e07dc083817911011d661ac88ef0e3a154c450833711c608fc11d823d10ae182c4708295072a064405a82bd2d8622e429f8ac30ada514c44084f103f6051c1b3875906a2058c46f455386b223a41e4c0db0c1a1ae21acc3591142154cbb088e886fb492c88282ff23810d662a9885711c20cdc47188f10e1a08fc10d8359072a0c9418f813d06a60df21acc8dd06b2154c42b88e1066e238c46e839f043623c4386887906fb0f243e3876d2772149c2a9837d0dad154e478833711c623cc2a988a10746211446e88850f8e1efc3e2876d0f6620dc43f88ed07222384a68888f0fee23ba447c13d060221ca43fc33711c6064c2968cbb11012116479833711c6154c45083a3043623c411f88452c8e1f1c3e2876d106e0c9409e88ef0fee23841c888ed0a5a263a3fbc33711c60e8c10d870d03224ee40df852d016a23a447686b9286217d447597a90fee21aa422c23f2ad9154e11f884506a6154c43cc33711c60d8c440484591e621fc4708697066e238c1cb88f10e1a21e4440821f108a1f0441586c90a5223bc47488ed1117036ca374885866e238ca60888090ff08fc11e891e8cdb184c06d86b886fb184c474433790ea237c1be83370cda238411f91c3058621a446e4879847a17d414a80db11d121d61b9823f04760d2c1a486ef11750df6440837d10ea0dcc46f48758cda238443a88dd003a005415c8087117221ac0398337047e0b0c7b1487586ea0df633688e1047e21d446e831d10f223cc1ce837c90f3338c6d748758cda23841cc839b1142338c4794337847e0cdc8d98553863e237219bc33706ea23720c1c21d00e6060a19bc33706220bec15c886b117208fc00e80151102021c0398f26866f0ae419b88dd047e007411d80151172154c17f914b04ce021c7ad4553917221ac00e80151102021c0398f2a866f0cdc1bed7ab11410cde43488dd066e0d660a28880866f00540d7802710d2057446e866d11c2064411f858911020cdc10b81c3098a4b5c2a943378eca1ecc3b487ad11ba19b44708191035e009c00a888102aa0d641a9837311be058c161837d066d21a611f8375063d0d6611f823b05a60c8c46f88dd06b20b0c0a290568cdb08fc11e866d071207e41c586ed0ffd19b611f823d123e228446e93b1071223cc0fc820504120e94336886910e708fc32b910890d30edc00a92f290c745c488482671f1119b645088dd074a08fc0138015110205540a2866d205d0e460d5839090af08fc11e93b08fef509c29788f288df005c3cf937087e70fcc3f9880708de1b9cb14479b828e052c55a42cfa7da01b4136425584aa15e416746ab89ae4fba312c1d7014e503a304cbff10ae1fdc304458fa4fa161e2c785870832103c7cd459987422bba2cac0170d4e1aacbe6458f8b0e3e2c2098f8e8b0f105c20f841d249d134625f84a924cd129625d84b9094a49aa1f1c52b0a5e333a1f0c39d17910f7e803923b037241f21eec21b043227421c8c23f047a1ab41c842b78436086443840ed8e1a5652044c5ad0c2900a6af59700802f161c2c792e5002d009610f875f1125007e87590ed08d643ba00bc0250052218c2ca83e10112007c00b808d10d1022604483df120221d496a82b71266239c0768625049a0a7c3cd87ad299624d4669893a804b24fc014887907c2241c2ca808919aa225c0b183dd004a087c4b2818b19a613443ab895912a2201cb1543dd80520ae443c40298206165400f83e1002e022c0148869120100a600b801f0206022c431859507c2163c130808910e624fc0148f3f049a0acc4734029802e007c081808b0b1e09842cc802907ba230c01288e706ea093417388f51e9e3c9417f8f3c87bb335400b801f0206022c044802907ba0f8c110893b19a6222c49a8c09031619cc78d875702ae201c65c8d31126d21ce2ca8017003e040c045886999aa21cc04483dd07be1a3c44248638b2a0f8446c88bd10c621a4462887f0902354a43fc8c510fe022466a8163295a08743ae874d021a4b2406f8cc51199218e1ef92d5119a335400f8017011a21cc3478d4e8b2b165415e8d588b2b165443f886311150f861f0801719aa007c046868f10e516562ca887500e623122cac07900ea21a21f0cd59119e0af42ca8d49209233349cc83df07c6392c45483e1111e01e4431c07710c5223e04483dd07be22167b388851ed10f86445893502ca0f822cad39907be0f8c72580890b32161c2ca858f02c2082c66288a907c22244431888f111601dc48a43e1843e0f8403c807310e90f860448cd507ba0f7c1f08f671ed23dac0c5875d0e9a) (q (ReplayFast.packedGroup 6 0x8f461d88cd0331008e0438007035e5854489802312cd01c630f96f2804701c401181af01060af40c88087125a16242cb823d12d21c349eb81990f8e02d43de82950c2a50c4b86896081070cdc0438297057e21ec46d964f112a08f47be8f850c9a0a5422996c28047008c2cb8967010648dc91d88790889020e46d81af010621ecb27889900e636bc0a38f108107254c15e896908fe2502038c52700e224244b38087125a020c4a983bb047e162411d859110ae07ec1a883490dee3f12041c23f04762a144ad821b11b60cdc1da885703f608ac1a4887b11320d4c9e3807302ca06c2038c087125a086c46d8337047609341ad9167078a1efc99d938312a614ac4b084331291001e0438337047e08f41c8838b0712236434986ed031e07e40cf8083125a236c4848961116e0d6c10d824d000e01c40e0850680e3205c40e87ad0f92532cb80895b12ce25a427e856e800f0cdc04188db11b224241268087125a08fc11e8389033e22dc0fc838b0dda0de42c4823b084e001c14a8085073e23e40e088a300e2431c3ec92df105a586485f8333064901c6451823f047a0e441bc859b0b1208ec0389145110e0c94199939b227a12cc8a141c18a4e15b44b34085847608f489d90bd22de01c69b985a525be01c2003c3790106236c46c8909047a109c19b824d010e08ec1498007227642f47f5937326ea0702003c08311b62364484823f047a0e240cf88b70526109c19b824d010e24b411d839f000e42dc7f281bd038245143a1879d0f0a2c3c89e40078106021c1bc88db11b224241498427066e093411d93730f2a1d0c00380851fea070601c88e11291021611d90ca800f0de49b992df0efa1e4c39687950e86020c043892d047e08f41c4819f116e0e7c46d88d912120a4c2138337049a0e4411d808521723f5c00381bd11c2153c46e4085847e08ec40d800700723f9a041c23f047a0e240cf81f907161bb446c8087066e02141e3884d049a0704453835b01061424149823f047a0e2c37c8389033e021c453870b084e0e841c8820511a2196c19b86c5079a1efc99d938325d222c2362c22111be219232dc23b11461afc8c9450987420cdc1c8824d052614243b786c48a130e441bc859b047e009c11d823d2306430489f914f0b4a176432d84a12301020e043823f047a0e240cf8085078e236442681c1066e0e4412681f9031e0e2c376869306f20a5428480830d8b15b445a4509847e08ec11e85091fae3f9c7f288e30f264b7c396877d1fea001c40d4509914e0e8419b88b3047e08ec11e86c50fb200e4473913f229e025c9bc85730c421dd405c850910961e8440e48e7807208ec11e9373013223448a2879d227a54b458748d18a5222ca3ecc23b047a42dc9b990c08d8b22cc11d87950e861b143ce87d90a52431a3ecc03911c222b2362c7950e8616242cb86c50072238432686148d8b08ec11e90b70d8a42fa3cec0150fb11b1601d951083830cdc043823f047a0e240cf8085078e2364426824d07161a4c1c8837904760e8c1d289210a5a070446882950f3a020c36290b721823f5c9b989170f2a115c3a190bf00762382362c3a5047e08ec11e86c51fce3f947f788e30bbe027c96f8d630efa3f2458795a71fd91b161d183370072245c30688e112521d0c30f87090f0a206c36248e3847608f47f293731fdd238619b8297047608f430682bf020637bc05e8099227d020e00b859b0b12165c2c880828f3b08f41d182950722248429683a5066e08fc1c4819f078e2364426824d06f208ec8a290c71fe6025c01c88dd0efa1e1496f8743125e4de4411862110321e7442580bc91bb08ec863820503f20cdc14b8b0f22f21934a7e811b057d234614988a387220de411f8589047608f48649151228e46443b791830bbe027c9b98d6325be412c3be8333161e45ea0e0c391010e0e8c490852d074a236411f823d0712067c42685f50d7e0a5444381c1056e034c48b4887847608f48a441c184760704865476f802e166c2c485970b221dba0e0c5d9047a17d414a80b5047e08ec2d281c122a51dbe229866683830e4404389210aaa08fc11e8389031e0e2c3498379066e196c282881d0ede07046b180e90ec6221a32dc65b2ab61dd2426c8fd0746228a1e3c8c107462272042c087066e0f1c042824d10990f1e11f823d0712067c1c5869311b20e4447e8903078e228a042c23b11b2021c426808505da0d5c1bb9154909b08fc11e8389033e0e2c34983911182234444e83c7843614b44b188cd286902160438379072208fc11e8389033e08ec89d818f066e021445388b30e160d6c1e387c70f7e1ef499d93830a5221349f44085847642f411e913b047e0e2c3498379010e02148b7852f22da237448b845108ae459c8b1937326aa2c3a46ec21b286902162978087072208fc11e83890bea0a5405a818f11ba2484385808491bb08ec8b68087072208fc11e8389033e17d414a88dd016a063c0e282b711bf034c2a748dd816a258c11e823f071208141c586f9066e1d9499d88132706208c48d842725d1021e15c808691b308fc11d823d07160e2437b965a810f1fe404348cf81b60894a2e48cd8bea570a462c23b047a44ec13390ce912b01cc44c47f9a6ce1a3c9a6478b8ff25062136c24d26521e2c136408792ce021c44a88c390d223da44ac23f047a) (ReplayFast.packedGroup 6 0x1ffe00b941a8ff7005cbe647f9802e57a23f4c0172c011f6600b94d48f93005ca644631802e18c23cec01729011e5600b94148c53005c31446d9802e1b623c9c017108d1dd600b93528edf005c99b4765802e4b2a3acc017259900ae00b802a8b3b005c2ce474988a2561a013c6610a1a128a00ac027002a056a397d5091bdd1cb621981c48dbf087cba6408b8116118a364c20712551b1611f823b15e51ad611083cc8ce31c2c3ac44d189761342336c70b1875199e30f8cd68cb7168c3f44623877e23fa30ac9e718e516e611097ce8b6b039c9f8459b86e232ca2cbc6611285162638d87fe849f05b4127455389fa1ad2284c44d0ff5141e09785b4800300046be445580023972222c0011a010f260008eb4878f00047144391800236da1acc0011a790d260008eba866f000474c433380023ab2167c0011d7d0b260008e82858f000475740f7802e0a5c19b80f6856f00e4a8d4275842e4f620c3c363030d09ce2d292d884a3130cb9c423d87262b5a118c21b26d5022e233853b0891021e8a082671ead001e04580870cda001a0e2c0f525d106c629e856881d708843a3874d26761f1442586df0799022e4a380870a86001a043c3c7038a0cdc14b808704620afa043c0870116001a043c087078e0712043c3c7010e06c443680eb047e009c00a815d029a416481782ff10e506c619b83c7052e21a415f40eb878e021c11f823d000e4ec443781b1112d021e04387f901d508c60438007045a08f414a946b2d8503ae08180eb038b001c043823d0c160a54b61853f0dad06fe389943e833300046ff418f8002384a043c23f047a001c9d88087033224440c788b483630e64434886c8333249411f823d000e4ec4450808681d70cdc14b82508117184c4564087811624140438337047e08f400393b1122209cc0cc81b104ea2184358801d0476005414988d5049a452c85e916f05920b1c16180eb2aca3d02075c5a5066e0934118803326121df43c087210eee4c3c07580550c4619c42fb93290f4216e20d8c33704763fac12688d48333001c11e80b5052a184c4a3408b90ea249445a8947047e08ec54289550aae086c11e8007276224440c883370c260a5405a80d310ee039404587c712460f12045c007066e0ed411f823b0eda07dc0e2816106a2149ca294087810e08fc11e800727620ae448888b50116063e1cc88c2811708ec11e88bd2275021e492818f010e0e5445a4087831e08ec11e913b219e22d446a821b04ca0f143e3876d0116251c0438006811708f4867823f232a001c358863b057a182c14a919f016a16942fd88350f0e022c44e824303220d62045c23d003a0054462808b1ea5063e11f823d000e4ec448840878c260662041c52d2955008e0008e3c800f0f1c0c78007010e0cdc14b823d057e0f243069615052a02d40d88023114e22dc432870b01ca08841e587c70e9e0e42011c007066e0a5c04382bf031e0f240d8823d0c1a0a5405a96150c76008c15b8083122621ec0c880e5066606fc08388c5059e54cc18ed2d10bf506fe043892d047e1d243a687670f8a06fc1e2813d06a60d8418e88f886670cdc041887b01ca001c4898087125a0adc14b82bf031e08f43068295016a0ccc08387490ece14aca1d4333800e020c43d8337052e021c15f818f079222540d84083810e001c19b8297057e063c1e481b1010621c4442833710e2039448582b7052e08f415f860d052a02d408387490ece14bc22a4083810e0adc0038337052e0afc0c783c9036208f43068295016a585401193f912c61f1c3a7808310de039408388c50bbe027ca99872f04f906c604396151182236c45f80831139063e0c78007078e021c2cd85970d5e0cdc14b82bf128e156c38e81b1268650dc2a9952703ae02d432580a525ed063e43f82bd047a063c14a96c32c0e251a0c7c2930aa5008e0038087066e0a5c011818f0666229c22282bf0792245a199c333010e58542228337052e0d2415f4445844e00742c48597047a033c15e82950c2a150444093af270e046a199c333010e0cdc14b88b7078e0afc1e4894886670ccc1e3c2bd10fd0cce3858087066e0a5c15f8333113a219407282212ef61f1c2a9874f016a0e46083807310f90cce00b964f0b3616242cb823b0b220f24b03866722ce43f47be82671191063e003818f0666259c1cb891086930f244a4839712190cce04389248383068429d8568831f021c4928967004607040c742cf847651ca0c7c023116a1c2c19987c11056063c46a85270f861e3411f823b25820d242b48af3066e0e44482824d059d0e461b3835b11050d2611e8295010e0cdc14b864d057d0cceb8383ca831f1c2c0118007047a063c36485f5052a070645a80db128d063e0438337052e1a5434b890f114a068448683c90a76537415f4023810e001c0d796150046063c49280831221063e0118007031e21fa0ccc337052e08f4aaf8294831f021c0d79615031e242c45f93f90f8e1ef429781991046243c29982bd036308f4b618084831f021c04181b1038214bc460818f03310706043823d016a0a5430689168363021c15e82b6833308ec8b6910529c6099cb278f84831f064422a876510264fa4490876b0e9a06bc19b823b0a660af443896c301ca041c7f582671fb5020e2978082810b193414a4083a7f21f04415870b0322)))) (q (q (ReplayFast.packedGroup 6 0x2426484890b215a1314846490b895a12bc8494909ae0a42ca483c0ad0425079e10d836303cd2416073861d28ad214e3c980888487169412140438086214a459c0431165170e02185c288df010c237490380865efa480c043184923fe0218c7a91f7010c47d48fd808631e247cc04328e123de02192f691eb010c4f946018086180214dc043053523ce021970a91e3010cafa40a180860282477c04329c923b6021978a91c7010c9e048e180865da246fc0432fa11e7602192f28eeb010cafb47498086582a383c04326e1197e021865e8de7010ca5f46d98086530a32ec0430f3916de021947c8af3010ca2c45778086511a2b0c043262d157e02193928abb010c36c455b80864d42216c0430ee90fbe02192ec85a3010c38342138086084a118c21b073e5ecc118423796e228aa108c8230d21080602181cb25e505a60218853080d00160058005017905762c6865d28020d42021c0432b7a156a02ec5770859010e10885ab008600ec0ae95bd1be215840b49627046e084420684191d15010e168821107ca010c690958f1a863552021c2d1046e08440b485610402589c0218d791aea1034235805d2c2e1f349708ddb051a358202ec2d11ab5010e1f7805d03ae05a40219681003655922adc2d10422238c2538dc285a3084425a8579042200fc2ad855d26ba1f342af8ea91da60b444704579842200fc2ad855d26ba1f543a2855f084e08047048d55012e1ed4726455d8abe15742af855b04223b4cacd8e1b05a21f34b0b8dd285a3047c11b855f0ac205a4b138e9508d6156c0ae87230f464b84ae085791bea1bcc16845798afa15e42db46f386524da22dbc42d00120fe22afc4cb042115761f7805d0aba158477987491d51156e108823702d2157c2b0840d2b0a132c74a4237846e56f4758423784220f9446f42118de605a446f8e692b5239442ad85611cbe084472b846b046e16dc34785ad1b56388c2e885c11bc209945b548c1836e02e22dbc64d046f05a46ec82371cbe08442ad856108c60f5615e8614846f05a4ad48e511cbe084472b846b0ab615844f7811508c64af46364211ab4637ec1f7805d2b6239d42ec8e7b046e20b41084237ab4637ec1f7805d2b6239d42ec8e7b0b4208dc1008d3302d256a472883d511824b7c3bb96110b6616dc14b94011bc123ae98d80392a2923a62c685850ba1236e605824d172d23662db87768de753f40b443e7aa1e091a108c82f1c7108061f7805d0aba1584ad74169ab7a236c6e1815d07de01742ad85611d620f9c3c281690c2a080473483a708ae351c98d8edc8403057458741699d6223640b48e8b07de0174108855b0402158408d86f308a63a7c2358c7c8de715742b0933f0de631b21f3ceb11b86343446c803307de017410882010fa63b8c2d483e702360e9cb0b8e6887cf05741f7805d0ab615844f786150c9a0f9c76e8e69074e112c6a383c31d3d23660b488d91d15236e46d8d1b11d2130c67248e9ab1e12a468448e785420a52471cdbd2b1e356a46fd5df11be39ec6ca84a72b1e3b4a46fd5df097e12a4add8d7091b7236c2ad855f2e2d236e20b841f02d23a12461c6130a951bee4e3898713bd0f561ea83d71ca10826133824482bb236c17683ef00ba230c4718dd31c3639341878d95025e23a477195071aaa521c68d82090df605740d784a71cf6569c7798ec10b4a0414a4b46fb809a129c73d420991c6374c726830f1b2a236c70d88df05da1bec104826711ce37d2474c68f11bd238e46f88e311d21a3c72248e98952230a471c8c30622238c2598daa91cf0cec97195d92945238e18883131ab6236c6ce812f05da52d2461c8c31b7a3b4c1888e4091871234ac788c291c3566c70d48df91be38cc70e83111b41236e46d82fb05ee374a46dc2c111b6369246fc8df06160c0c72648df9ba60c1c6d248dd91ba0d941b08a5e91bb28841b18b4091b3236468684151d61236e7058e4d05ee386a46cc4170826340a468d5a508912316082894e918715742af88c3268e23146c148bd917a2b8a379c46b1d3d0fbe37983ef0ab615741f188d10a522bfa468c55d0ab60f8c57d43ef91a2149c100820907dd234637988d091ab0d7460948d18ab615744688ca88de7149c37948d18a5232ba464ccaf195214b457548c59da60c546de48c3918636546ad82ff1ac9230eaed8e1b05fa374a460c6530caa3994acd8e10917f1bfc3788690917b5abc56748bbab0228241cb8a0a916f1c6c45d8276916b13e453e48b380864f02458d63b2941229e2dd85af2ab2101a452d58305d521ee43d816f09d1228e18a905691431a84b20489d8cf21a42041c19301052206296888091331c64974847503fa4be427e8408912f14ec0d0889690a7019caff447981ea5d0c23c885308ed225e111934e912b442418090d8910f03f4015488583e6062a065c0cb2c45220e06a80c70eb122060c9935f2c8a592243ed63b25d6172a43dc4e7294219f417348778566378a43acfbd24de106c94e45918b2217042df806b005521ce2e78595092e06b2438c6a10da121be0a5836309ea059482e83c490db01346eb45c38b865e2200bc017182921a600b96d690cb005c4fc440b802e102a24bc017092d218600b8d8e834b005c0d24167802e059a426c01728c1211e00b96be8f3f005c3cf4823802e5ec240bc0172f71) (ReplayFast.packedGroup 6 0x2bfc634839f17f11ffea0f87fe9ccf47bc8fd84111ee5399647784ea91ab235453e4e63981629c41ae8c449cc304dc1094e3d86ce22ec71e4e5f85ba0e2a72ed1ed23f2400490d92090cb6480a092c125289e4c6272dc7171caf21943484e5594c20d6c5254e019c0247a420791f49ca7001c3ec4b3f962a0e845b24a99967e2a62602cc0514cd38f61b38e3d14b92cce5998a2e95932b247298bc507323082729d5ed073e2eda564cad32bda2b2259fd6eb07460e5459f4a99954e2a6454d4e51995e5a2c5754bb1ad1632ba46dc8db16ad2be650884f715f12e8627b8ca287c30f845d8423d847a2e82727c75909d539361ca8c2a8be718a42f94e4b8f3e4e8a723c0ad051527d69d389f5276a2422722cab317760e8c5eb4e438eb2135c0354e41897e3bba71fc6d911f538f61ca8d949c7310548f24e37a806594c0f546818d020b4271ac79f0ab538ce8b490ff04ce3dfa718c62d0b8938b635f8fb29ad706846b547118f3e1c42715c6a105a138a60a881530055388e0b294849ad7081c364819f1ad5388611180d10235387ea6e80d127d93876b778d489c373caca118f789c2f385c13582692179385e79582651e81385626584b72451384e788904104ce40ba708c6d519e2099c6d14e0f9c1e37066e0841f082a48d2707cf7f2472105c9194e078daa381c134826519cd3836135962d0836382e20a910a9c133d0c1328f2c9c0f1b5467782671b3d38168ab8f66902301144084e03aa3a4c22700c419082647926ffc26b04ca3d226fdc24b04ba157e36a855e9bf358ec2df96730811170e2e18d609bef1c5c32586890b2922c64588a8490df087c4374df58456046a6f9c20301661d926f8c3251bdb127c3044deb870a04dc1754de98d5a59ba6f0c3bb0eca00ac109813706a130165a7835f180935669f68d588dbf058c36f4ddf94562d2c1ae8b2e9bb30fbc0ab4ccb8ac2332a6e9c24d270532a6654852b15d536ce5a88db3172900fe01f8fc69ba3011caa24dcd904616526e4c3b90425371e1f796809b87112428984669b4f369c88b9125082e3cc26dec41b1b79028e20d80a29b833dec2098f829b7f3d242098f449b7b16ac13396389b77431488c91211b6f177c04f846b25b65702051c05304ce028a6d9c24d180d36ae9578b509b5317bc2454da7ad8a107c2098f2e9b4b0154029916489170eec2ce86830cbe5a1a243c46b2a2e121c2454da19f6209ac89445498a9221c42a84d9d87060c7a6cac8bb14291c4638886d09b1f197c1924d8b8cc60c7a668ca7514be28346838a6e95e73344579830b214d362610592e89b0f0134bc24d859e36106c78d841524aa42246c1c4b724a13606713841b19dd35fe34183509afb138416845f38be6167234bcb3b0d2e2de266ac5c1122e33526bcc5a70b565bb489b4d779a4242ca681cd031ee935d62df97c29ae71c0410684ec90eb21d46b98f9708323ec26b9c41d083e49826b8cd6f1ece10647b64d6f883a107c8f44d6d8d5a58f26b5c9010d5d359698593ee9ac723bc9c64d61808610226adc91704b5356611181da860343dc86b83012059355638788de96670d74599487b83c621ea6a9c4c7099644d260cc4c7121127d648484cb274d1a064fa86810b390bf660c82fd2cea44ca6a7d6fd14c5351e28595a09a8712d426590229a7b1b649c64d339f9e3f542598fd29603154458084629a63132c264926c9a43130426184bd24e51a0e341867f0b39346e2f682d09a1b197c9614d098cc61aba65dccbb1a123dec2068f789a13105420d92249a0747c420d920c9a03001c3b78cd699f347647b2841b23ad33a63ac8cbc99cb1a8c66b45c98b9233a21a3c24b0daa197c1a389010b39335e38786d099ab098442687650425334e0ea81cf042533465799034999f0b6c0154ccda1fa32ccaae4ccb82ee084a662d1e3062a418a4b2c965247d32ee9198f7f0822489a65cc823085932ce87e846b21f531ee186910898f304bc0154c5f822e04441094c3b987625bc0a6896a9877051c0a58984984b4df46f74c1582da35225ffc75909dd2dc6b8e842c957b06ec3618abc95eb04cc0bb4af386120c348954ad7aa5a0902549c6c30d824a92547c5a9007a562a504c1b90b4a525a3a0c7bb0e8127e6983880093e716942d490b493cf00e498189e489d31d6427449e5807204920e4c5d70391261e61f8483188d25a64b484f714222a4c1d18a6292d32be462f83a3199506566f781950e75259e1c0829492cb0c5483e4963862a491a4b0c65f05cd21cea8f8320803b006c00e80190b9a21ca4adc47f19a1256623f8af492ab2f4c5f2847f17ed254e28d894e92a3192cb48494f8bda112228cc5190d9125268c491690d86461a4a1d129224e1b0c87f4941849a1c2c1ad893faeb60f3249dccbf090227fa495c92b0b6924de24b8522870f0e1c1454595877216541684935813223aa0d2c1a5087602ca17ecc19062a0bf48e84933934612045b5492f9f06104491a492d8b5a2a3a495c35b049a03aa494c7d902352496ac196d4912b33cc44a902e9247106c8ab448996ee2d5c23f89a318c62daa23ec8612ce110f621e86a9091211f2490c631123703dc156491780ca01841094915aaee0a52462c0351189244e1c082129223594c24f490f8602587a486c02102b5242e022879c91b70ef41dd88db0da9)) (q (ReplayFast.packedGroup 6 0x23c08a8e6d052a3794a7e96e89cdb05741dd808f057a040c1bb82ed051e184434781232ed653f404a85a7081e106474045a7812a508c73685a71b9d39b604a94231b363a6c6cc4d219a422c324a7c46708c614444a74dd198ee30f41d18ad892cf30d462a839515dd22961d0839f15c50576452808f0562046408981152ebe58c4bab8dd106ee19ec0ae8045121656e43b286f31cda0ba4aa9829482bb37441bb808f05620464089868f12ce057c0ba868502ba068c1094967811e1a3c26e88a51ba20ddc33d89671d86328c7798bde92cf023c08c8113022a5d7cb189757008e0fb401595b71cda16142b0896705d13b0e6e88377114a023c1588115057a5d7cb1884672dd23b0c3478ec90e1e14e477888e90942057c0f58c630df21b42764cec90c113b0eb748e731ca3378c14a4dd186e22294baf900d10223b0c45283710d1e4034408808f09ba0bb41a98dd128ee15446a988b51ca231426e8c08f0d1e13744528371201a0454b1897571fea403c6e884672dd2152cba485110ab5403e33c957d2ce2011c7644ff59022023c158811902260454baf963119963fd414a500d811e0ac408c8115057a5d7cb189757052a403432e819f1d9a0a2a806c1d91feb0e041924ec39d860c92452c08f057a22948068ff5200d4036307976aa00f0af476c4ff5811e229415e86112ed53086610839b18d13d16ac1854a914b5d3c4524f25a9e25de45eb48a5aebe22941b894870d1e2294a50808f057a5d7c474938d0c112f3e479860892a72f445eb8bbb179e2acc440c48f11012296147808f057a5d7cb18975706ee23a434786490d1a1a2426e855b12a655f4b388045064a2294b6a4953811e0af47928649056253cc147811902265d7cb188ccb1bd6254c1928045011e04640898115057a3fd47a28811039a5e1c45a8ee52d413fd6176808f022a58c46f88811039a068435b978d19463fb275dc08b1d753fce18896da92cb259487f4e519ca229f24ffc4cb2255270e4ff839713853fbe81b971e93eb158c4fa854e920324040444fed9b6e508c6dd4ec386e23b0a7f5c0451fd3074c0e688e2897b12f425d90a69fcf498c17f91c49557187c30e8aaa9fcb05340a58a0e8b3316645de8ab507462f8a7eccfd906220bdc8e34fd9a22a0bec86d4fd39fa644527ebc4a920193f4e88884a9221d320e25f84a92451225664188948b33166462a83a515a116661cf85989947328c27a8a7c9f9f55e49754821a24e428c94691ad10424a8a745c2031d153f2643b82949f8f1c641d3856c8c5f11dc631862f2bc93e2e13296fe9cc30ba4b4688f0983304cc73049f5892e0b42484c9f51212132460c4f4d8d461d227a0ca1b06aa287a592c36516493c367868f408883346c2204f49ac1e164c4144f458a3238fa7a0ca3906ce2ef26e4c137026637241724a479a36111a1abc36506c20d5c52345e98bd217b42ad4edf9dbe449279ec53326dd3c962d686492ed6318a786c36506c22982715c7151c55346e2f48d1a9de737b417e4ef1929e580c46f4eefad7a2a42776c14503111fe63fc8c629dd7142c24e4ee9a5522d42773d2632dfe44aa772d2bd18e53b8e5fb97d3136d39ce111938a9cdf0bec18890de91bb39bc46e8e73177535566aa83769dc3001c2164edfadfe49725f6c4f517d91c0e23b8475297207f410587029dbb1d6c0c14edb8b025532763c0411d8d3b6676680888da71c3c3694ed7a476406c0db90a294a70d9c1ad8a528a7b14f40f04b33966630121c0c3811dab554c17547c98cf61f22769cb3916860e5c5b24ed18d8606f4bcf4ecd8b16160c2e84ba1974229f2765cb571a9e0d9c5384cc9952213d46644ec989ba3aea01fc03b007d3b1e01c803d1f9d3b160cf8e469d8745d466b4eb79d6e378a760d57907fe378a75fd0a1203206dc91c4ebb9602119a75bc3ff2b41351e2318d4708cd21e643c84669d6b12b49554eb1944a2cac1ae8b449d5f0e5c59d4ead943a0e5c5174ea9844607840ec820711fa35aa4accadf12b22bf260ec3a318393a9e6a48e559caa3d32752d423098a44ca6a9cb0d284640ec6a9903c9d4307fc0ec4e9fa4ba508c8924e9d8ff211ea74dc03b2b893a6623f8b449d2b057cb6a88b09d272bb465883a318a527b62c989ec9d23004c9cb4e8f8e1622a2746c31128453a2e0fd81d88b2b1c5c2ca48c588362312460c30f1181155610d85548ad7087c2b54167800e059a698c4c31a6133a6b478ce890a7178c429415d8cca0572744c5a50bcd3a1e386976e9cbf1a9c72f443d8c5e10f245bc373116d189622986249d0b120c9e74deb8cc637aa66ec50b0896160c22380210b0a12822afc24b0abd2bde1b397b48d77086457b45558aaa1aea470c48519b915ae30f856a8d0b1a14b2145e18bc223823e4d41f0f913a0e5c88b43049a30026bbc30f062241d2690c4b91aed2c367418d2116193a0e93692710992423a6dbd1a324b245dc9298db724b921e643c84629b77434c6dd91248be7001c2f94d77897e35da579caf329cd39fe91f9227099641f273dd1e920d6132c9074dc39b86118a73cc4970a9d395698f8e549cdb58bc6f04e699cd239b41d083a3157139de18882fb21c539d673a836306c228aa73aca3f06ce2c72739c367146d39c61a6941f0ec930662588c1924d539be46e8b129cdb2f141d28ad29cd3) (q (ReplayFast.packedGroup 6 0x5cc6f948db80ea287a18ec64d063a415c15d90cd209233e404a8e2719de106c46d4cf985764334824864d0e2e0c74343864b000e165415985cf0b9a10b44818cf9052a46cc6f1846317bd33e68d98bd319f239a406d8bdea19b0aec32685cf0b9a0bb443290cd012a433c5938a5321a6106c75c8ebd0d7e38ea869ccf11a2e1afc68950cf812a389c677841b2846367a7d0c40d1f414336003864b0e2e193418e868705a216546c550c7816a362c18f8ceb11ed362e6c58ecaa0af594c27f4ead8bb2408a722cf1d09963efa4e1c9c313a138260eb940e9be703f4b634d95ad965b7c4c445a78b4e3912667c99913060e8c4d3493392662d5a59fcb3f16852bd61058df292272bd44894b8fa2ae3822599d1e929da43ba0d3c1a7199e0e2a57cc2b32c752b0eab592b885d70baca918b8e9467035406387fe90cb001c3b793a290b33ab450f44cf8b9e173443292d7001e2164432831d0b9e4b5c02684cf0e3a0aec97c81fb12a73524193904890cb219418e82b320ad2196267831d0e3a0aec97c81fb1a922c9c2c78a331ca9133e2e685cf15f24b5c00784cf10b30acc99944cf95f20c7438e92f903fe07f40fd93430ace192c15d8b330b9e0af4003863b1a92547c96b9527256e004c561844b0a6628cc47d92e91b2a216426794d70cea219419385d305ce22544a990231b4d2be618e82b315f2415e97190378cf6535a57cc31d0e3a4be40fd82b3057a352481b8af91b7d40de18e871d25f2159c0ff864b0a6636546b890369467192c51994d69b2b1c7497c81ff03fa07ec32585cf000e19e42a98d951cca346c974978ea06f2dbc9084e659aea16744308e64a0471694ab093089ea33ddc18a8f0e9ae323bc24d4af99ae22be27a0cf4106160bd47934f419ec60bc479d4f3fa48e48ac25992409d970c7caa38326925f24bc9154ea782a2157272dc0690ffd3626a508f40863b0aec15982bd063a173c2e683e91b122be472d8ecb0b1e58ec20480671d4d3b2e15e831d0576173c1f48d891b562be272dc2d71ca9362615982bb063a173c1f485cd0c96193c0038ecb2c76396c7a883bb0cf6122c2e3834f1a36362272dc2b3063a173c1f48ecb2c76396a6dfd7bb1b7d396e6b882b3057a328cbdd82d71b7f36cc79f48599ee2486c90491f922ba40048798415020a216257cd1ed1ee2482420d97ba863b192c32782bb063a547c6df8e5b15f2163c5668b269cb7001c31d91ed1ee2486c90485a3006a106c9ae87d1261e17e42e98e5a9b7f0c74a8f8dbf1d953d4659384f91bbe293c5314ecb8b1e5c5cbcd820d1b2b17342e7864b0c9e001c7658d949b7f193c3258af98d2228ce2e680070cf2395c43249f995f22b7a2f6c5a513f2091218ec0071cb617b42d792d7001e408c18e82b327fe193c15d8dbf064e2b345194ecbaf3608347a84dbf8576381c45c90c31ea23b2c6d3841f04ca36fa7a8c5930b9a193c00386792f3659747a88d1b040624da811c5cd0c9e415a18ec64f0c9617b415985af25ae003c9ff90230c760c7444e8236a04716bc96b80132b960af470388b9218621ac81186910afe19e46b18f6ea047107c08289da9ea319e4abe965d0a1a1c1a72bc40909f6018c21a92e8863b5b0418e45ed8c96193c15d80070b9a3d4472b8e5b0bda431c46f90369caf193c7a885cd000e408c5ab858f1cae431e21a843908065e3c21b5057913a1022811c5cd0c96193c159881511be097445c90231c093d462e685cf0c96001c231845f016a0a3406d80a5218e10b47a88706a0930d5c519ca3329f54016bb884fa899f133c9064f51892e152a267cf75200a485490291fd020a133a18ecf71243648248fc8f5124320c7495a9001020a3b4676891dc863b4864904921b08ca480c146846b23ba4674361831d1bb53d4622c844b2002415c9014d958b3a218447784e694cf47b4b7f90f294bb22ec6ca8a67072a2972602d0cd2272099c7a8477f803641221b6cf6d02fa41aa123c36d0efe091a599c3a70ff9294e6028a531665432e2f786aea19308acba045c78b96171a863c6f70cea17ca6b0c5bf1ac1431624b88faa18309947a150bf85a21d2431c50b9a2b6099c87850b7895a131c7da939b1e3942ce2df858ea12343cca1191eca11f11ec07e93fea11b408c83284c323e522e645c9718997b1a0c1a745c7aca6100c65e85c7069d41b631b906ca113205446f506d81fe0ab282fc41b24114176a20859ca0af0414243504bafbe118a824c019035a245a215c00f085540ee341834aa06f163c5935027ad0e4b8a7a5d0271e6e09947a5502784d609a48635023897e130483a502199ae1bdc404500f840a0ab27a0d11b09d937fe1339154964b0c448ec4a33964a3d021abc3571bfe28d41ad8a329bff0d9c1af8ba4917337fc45c500d9eee3fd68b090f69de709947854ef1922e4ffa428d3ff00362142764cf730d7a3dd245cc8b91e693b0e30e96f29d0304dc1c74cc5998a439a736cc1905d1379638d932e986b5b8462a4ba1976e0e5c5fc48a587260e8461a45a7914a31241d28ace82bb05741dd837705da083438286f51cda023c08a85a7052a37940e2868f02465334a7e9627012a5e6c5d094231b3636d46d68dcb0cb636c22d3ce6d011e0a3ca3b82bd02ba0eec1bb82ed041a1a3c2d6976b2f36040c09186f5299a2e842d34e6d82ba) (ReplayFast.packedGroup 6 0x1a3c61b819d198613742a84cc38c1e1b2cb8e855b11d217441068095024616fcbe184a7097e4e447674cb5839a054c5f68ca5184132a6423811a994b02cc3ac4a8d897e508c7f18f3b21aa44ac0828a8c987316a4a879308986f0c9449286089843074c0e6821317db211c40b82be974304146734afb812a3af42598eaa95934a6c94f84c524b9296e87c91bb05fe48c24e1d4a32586198e33194bc870b084c1c28e6c937b1d941a8491f8d423292429c9df192a120c640419d833a20ae34787fc8f8313f420246fb9fb6041487f44d191de4e420e0c1c109a11a065eb852f156515a65248073137912e67268c48894b297454c807900e61bea1f1d105284648b21becfb91f2212bc7cc42e1996a0afa0e0c4a5038213147f941c1894a3ad4938419d8d1e07042b4819d17da0a3c1bb83bb07c6354c19d8609012204bc25c8293257e0ddc003828f0d02067c17087e906f91e4e15682be89731c3c36994550df223c21f1c569051e0f8c25c891f0d031f0461083a1072630e225cc091112a0e2a1f1c67b05261b4c56487931a3106760e0868f033a0c6c58684c509725dfa0cec19d17da0a3c34781c107c60a4c95f86810edf16b409446818b5a1a2434688e912a235ac1bec2ad06f90f8e1f18568833b07040ce8ca88ad315a425c84bb246115a692384c524550676309860f064a2fb482e8007051e0a4c96092bf02a2054c36986f90ede214c1568591057e06742b4437d8ad20afa12cc6ef0d010706147868f09a2068c86e8bed04b207046a9837d0f832e845e241c18526330c0f0831b05da096409e81af051e1a3c26881a321ba2fb482e835306e2296c57d81c08cdb2de47578b4a83830a4c0f08131051e068c2fa8cc9272212746a7870d13da19840e084912e0250b44e187c113ee20ac65f866d186d2bee96085ad1aea174252dcfbb204a46c4936913115f6473c04b85ab06f6296c05c42598d1e13445f68007051e183c73b83771aa61b4c3b786a1194a09644584cc3851e1a3c26881a321ba2fb485b96b68347560cb6a81a289a3330c2689273094e4ab286ed245249612fc91650b78d1e2fb473b80910da62b245dc4e77851e42dc73b8324a16f180c309860f0d1e001c41186d30d3a1dbc35085bf273659746518cc287172ae42978bf90c262f7a0d1c38b071219840d1500f8c3e43d2654c61319521a843694affa52a4a8c259925e95f72cbc5158b771696058c0124a5b80e6296a28fc1a10a3d0f8eb5b958307c62bfc2948afa9cef0dc473b4e5f800e397c1c48631201d248616d892095931a8c5644f2780e61fd25f6c37517d93a9688a8f9904ce45f2340c6f70dfe1a0273bc31b124a24226a9ce772da92fb61e882b9079e417414782930d1e0dcc7938b1d1aa607840ef81a1258242dc24c8bed1d4a330a85bc8e927353a9675297c511d242dc7c94d538122354cbe293ad15713c9e1db8f27195622541be8091094a077c0d092bf0c9238fa73bd583231d0df673b837c9e4f2494484809126fe528a370cf3b05f63c9a1dac3b50dc1435e172968d1205049e8d091c524ae049c92d50d386ea0572867c03b1fbd39be73796b29cef39dc89a82f723a532ae86790d305f632aa869d1d105ee44ca867d247237e0bfc8814bb797f22ae41ce8bb69b93372417350c7a9724b1c8364cb5a0da4b1c65a505da70a0572752cea524e23fce2579264924b2494a914e09a20a40bc0dc8fda92cb38244b24f2f912a382e0f1860897db2fb451f4e099fe644ac18990349bd3498c261908a9b7f02c41c1828a9b534bf4ab84c3198a230c45754d81892e14925edcbdb0641350e32585949a6734cc6a19745202132be102820f0b85327eac1946d25de06ac1ff82db1bd12f768f484b3240d2afe2978aa2920f2d942978a9e9177327c65748658ede1b4231aca9507462c82054c0a9120d15de2bb905c899f17ec983824286bf0d7c7058f2c86bf103420d8f2e863b04bc478401d8c9a18d418e84cf057600741af83bb1ca90d7e38e8d810b9a1a1c3258bdd0b9e0acc00385951b5100762e684cf05761a1c31a864b0b9e0c746c088650566001c2ca84fd0e3a51a423184670aca00741dd86d5012a2c9c52990d304d2106c54c8e3a803b001c32585950b9e17343838d1b003a122c5938a53197622ec54c836706be29141ce8abe9abb35742598fab081a3e726aecfa11f652e3e4918b8f081a357200ec5cd081200746b04d818d0e192c5ee80070b2a431a5eed04907760b4c6a4816d19f12f6e24f89388c6b0acc2678687057a001c3258595063a13f42e684f10b9e1c7470490cf21ae2f6c3cf863505292f6e46f88f71b7e360404a4635892e32942f78939091652dc5d48bb517b62f7431a8be2a1af3f2423150cf9c120acc2678687000e192c2ca831d0b9a173c38e82ed219e36a638382951b52362a704c4cf0d0e0af4003864b0b2a0c7427e85cd0b9e1c7405a90c721ba382486b50dd899e173418e864b0d0e001c2ca90c7016a13f42e794690122435e0528707092e329449c50c78d0e431c193824f14665a027f1cfe328464042704caaf1c1202440e8856c91ff136447f4f15881a3c52866c40d1ed12ff69c6893891ab23546284a55a442488c360921e948b29141b3835f17f9291652a835b148939a61c190ca9be70ffc2a34cf98e2e001c2ca88f082e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e488950e1a3b6478c25991d69bc303c46f050dd8dae4ec4b9246398c723b8228dd6252d21111e28d8446a1b721842774de1ad26378286ad6bb159d42562089094a16f12dc7d546e18dc20bdc1888f62a16753d42c74e399c723d9a468c2bd11a140ce9f782ad20da5a92468d34b1dc9145e057851711a140962d4906e982f11fc60b500f92ca2c727fdc00712ba4e04a418edb0b393f6637e86d0892312447ec821d13a13fce2968b72986b4c8419f83fe914b229461a4fd98922298a43dd4a110f5296e7ec8a5a9d4f3f7c80f83151fa125867538960941757c45054fb58afe3ed255fcabf16f13fb690591e9095a481a601d247248212dc84045238df2148a527ca4f18053f9e10294ae9b0336042a54fe395ea35227e7c04d2e6139ce18295b52365049ea1181268eef173c3bb4201840e08021afc35f2c5936fea5b83049a4313c46904225800e08921c0c0ad070106c60d081b08f930dc43e442ab80c20aaa2f8c5f11b7d38ae1db8e2a9c87033c7394c79847e31e266ac23b19a937360078e4295ef086c57b47778e2e37321a3c23f068d08060fc82008817001c20546df86ba1b7a30cc6190c361dda56bc09915ad1e2e3c5858527213ee618287a72365329657a8cbc908b036cb40463185b21a0c1a7863110892486101820b194906ee7db81bd03763f2a16ec2dd12412b5e01c8ad69daf21340ef4e8180224b72173c2e71d020b921efc3df1dad3ede83191df03723fea6bbc22703bd198e0978662998b43bca1191e88cc7030c33182e2993715040f04c7b897e5cca4f5cfcf20d905fe0bf81811e3114d6389853513d519fe2c6867f2d0d2f765ee920e8abb092c36a855c8aeb2f8c5de839717690c1e2ba8bc4860b326c60c830518f640ba182c307060a40f264dccc51aee43dc189902c964b2c9464d8307061643fa592cc9b164a43ba60cc30906060c2c843437d86fa3eda4e2cf771ece12cc7b7496398320b8a48cc963123259dc81c438b871620ae0598edd08ae20aa4dfc39d159612144c9d6a9137e27141ca89929dbb4ff4059456b94722ea45de8b850ad62f82685d009020a3e125fac013009a5b8a410c70d079a1ae43e181f31db912f632482ac871702cc14785b107d24b5c2268457009a342c25e82bf052e4bac4f7838a897b0dc415f82e1052e27bc3478bf5097a20824b1d08112c6440a1c5c38b10413aae7558bd283cb079481982fc9d9f3b3c26484af213d2106975963b10812b6e4c58ae109062b6a6ddc4ab0986490a1efcdbb07bd3d1681a9123096e44aa797cecf252a12dc8514ecfa14e4a6425892a29d6b42bc95884b7254d1e2eac681a10f150aae155825a9b8b37140dc8d56910f221c23d4eaf9fce4432755cbf7090a26da753c3b905c539de6c996b11c9d39be87f81bd1fbd0e2e4b2838a9cbf1c4c9e447c180861f023bfc77f266533de04a8e5f081a106c67b4e5f812a555467f4e4d820a52a2381cde30e0536ee0dd81bd1fa136de7df84b31f691d660a987591985089640b84b882cf08940b34d7d8c3e2e22650c49b0c1131c656c852b18e1320e6418ca0951b23bc5464d75844e1504a454ce986360ffa663c091177130760ef937f1c8d2ece661842a8057031c06a802a9213092c36a8ea684c70cec13148bd97662eec1ca8ab2908311dc23a80fd2e591e2e9c8958d0b1a24da311c23d0346242225cc20503fa07621c2c90d02b61d940978350867b0cf419f83850d92084a1cec8bd097230741bc839d11790f866238c9507462b82148c78b108108f61f082910c4608f21f0c62307c20a42443c0f9110d32be5de8ad10732307a5d3d16304ce3de25c1cfb304ce462a562c39315892c26afe8c7293872594ada8cb4925b306447a45c3987a0e7c56c457597ee403c5c4419d8c3e187458440b3a0ba1a3c674868f0aea02cc0ce828f198e0ae49a689c317a63cbc2e18cb513de16b44a885d1125a4fda4e1c3b70c1e1b2c4a8855a92972e0c51b8bd5135a2e9c58988f3843a252a2e1c9c31e8a528a287c597195e170c28788f2998f02cc2ba8376894f49d425384bf198d35ae89684b32265331e8c68267225d32d673791bc8aeb15d4347905d19d118062d6976a8aeb15d4158868f0166067482e8007051e180465a87190b5a25442e885c1198e4be265ac5ad0ba224b42e092eb196a27bc68cd71725662d5a2bac3730d1e15d426e82be8aeb1a3c82e857519d316b4610d0b30ba115d634783bb0166067414782930b5a25442e882bf184219ec2ad85c10b7e040cb8b88fd0b2e24b430480911b6e36ec0d785751609330e0e981cd042532d65428d5302bd308634281a302bd2436008890c81670dd40594bed9eba453413390da951b4e6c2868d7d09a102ce176819d20ba001c147829306e21a3c61b8a8d039a05440a98bed19860afc1de860118423b64bc08451016632d4975802b19d2019468c4cc3833a0a3c1b8868f186e2a340e9800702a6054482e829312512a3614783710d1e30dc18d82ed033a4174149842b1986184c30884511ad60afc14b92eb10ba2544abf8e5f055a163c0fe976d13de3a7c54696b7244d35ae0ce84510c0a184482e8007051e0a4c15884dd2dde4ce412d89510ba21a3473285bf1a33163cb8b8fec998706740038cc3057e3b64300c60f0c061b2c38788230c021742661c28f06e2) (ReplayFast.packedGroup 6 0x8340d594fd0226045415b90d3060e0ac414a92ef16c239747008cc5173a0e3400f90bb049a30421c6d4231ffa47c41e191e6860f22fc23d42b78232032cbb6802d17bd083610680cb29fa001c38785ad057a02cc3018210841b00b480341ab805a083433d81aa841b0ac4a018353019600b4348871b1caa04d46a4805b270e0c9a0d5c2b91ca9069668d90be8197046408a82b128060ae406582bd0d1e3b34b18975f2eae13c40168113034a0a2c0d5820d290e0c146048a39177a2f8cb458ab4841b0ee418f832711120e0432e41ab9caa222409a41a5822a0af4766802d0196022414a41359e1a2d0c51183631629032e08980cb2e3a11ea065c0cb057a3b34b18811505625d5409a88f70d46512a09ac0cb0d163f62065c2bd0d1e23a4baf9757005a53f408985ad05723a7406583bb012a552c82494871049032e15e8115056216b40948649057217d4343868f11ee23f472f86a31dca2c94065804510b6362c2b540cb964a078419383df156900b606581350d1600b430994fd022a118c45081aa805b04d415e86871d9a58c406594fd022a00b44a788791d7613fc277820d11ee0ac428d402d826a0af434586870d1e23a4baf9757034a032ca7e8119022a01b42fa86491d520ae41588327060a00b42b696a312aa2f1473a8306805b0af43478ecd060a0c9c14782b90d161a1c47486491d5216b40948451071a0ca4b2984e9207600b41dd82bd0d1623a408188f7004e39841bc8fef1a660adc2b985a90b56438a1c6d049128220ec5fe4135800e0464bb694fd022a0e3423185ad026a188c28b84a3057a3b34324882311fa152a1c6c135019606ae15e847c826b0ae40ae83ff096a188c29c85330a4e145c25181a5019653f421d8451026a5e6c101832710f60e34b5b8bb8826b17d4b51815d0232044c15e8d4f199204d410981ab2d6e5bcc372861d286a32fa09ac1190226080c02d8525026a34f424f8177056219fa21dc6230a7214cc28b81a5019653f408a8463160255f415882951bda3ada1ffc2b909460464089862329fa045406581a50a2e14cc29c864308c6144c2b0843908762c0415e810302ba1d4cac183ff2aee18d4abe891311120c144aa4753822a0ac4a254643a9fa0af415c80b3051e560c1938511847a331a25ac6230a7214cc2938517034a53f408a86f70d26144428686ad08c6139c2fa82b90c865adc840922b096a4902321d6a31a9e5adca1a95f88c6b49749049019230a449475f85ab04ca525a311c517034a53f408a84670572057431a828f064e188c5dc4635a9fa045430984668a2f069425194fd0232044c08a88971d165e6c5e744a3834a53f408c8115076e081c37a815d299a0764091809507721c041db88092d6e13046b441a5894606941db83bb0772057415e88e91d95069615c811902260fbc251804501960af40ae82b128060694bab96310a361a1c47b865d10b637ac18f447dac623b3422441a5823204540ae811307de128c02280cb29fa0af40d2847d19965a54b1888e91d9a02346e185171766118228bd78d0a2e1144a6c8eca88fb0ac4a01815d08f913a6b7485ad051e329223ec0450cf6216a0d2c007022a05742518045019653f408984e9052a16b4302847d10c200640d2864309cd13a61478d4708c602c427444a3808a032ca7e811902260454003890d09460edc1dd94f9012a412460b8d9f1c4e38942cfc40d2845128e1f7890b0cba06840e686b6807f3b1c01f40cba0ba1d4c022802d29fa044c23d82bd2d22167c474975f0de21bfca5c94032dea1a4441483292ca635242518203064e35ac06587af060a18d487a8a9514322c6458d8147091e41fa31acbfd1fde411c13286349ad7509c27f47afadea128c18287ae856f2ff47f78d33208e4c24132877d056e1e2439490531ad646a23d7cbfd1fde411c98482650f5d20a63a98045064e044c23d82bd0ea6011408a94fd0c9223a4baf84672d5a20a449c82b920911d4e08a94fd022611ec3248467057a23a4baf887f0e0a52e4b0696ad011a016c4148bb317fe41743a98327057241245fe4941ad462e245fc8b1d178a25045d54fb9ade2199a60dd75118a1305e1768fb898170af4b2b82bd1dde0d7460d8c1718152ffe33c8bfea21f0d741b18ba8a21713dc9e14e5f91fa397a86ac60f0ba216f440450c18066573a488c911124915162a281e0a02331d44eb848318d93f5e30580b2960b0d0c12e43db87b62c148084fd38caa30e22e4c9170b91360e11181df02a2054c6c14f91941a0e8c52f4f2f8b6202ca767cc4715c232346838c949cd33b3c7974c099d161bca392c11f0e49292632f8e6905a11c961eb80550e4905ae6048a6d02d62922729cecd10fe16b43248ed9104623f26f9d4b11be5360e7298cc2870f0ac41c34d6b8996360a562cac51ad63f4a723c5a527c25d8a717c7130da12c165828fd696df22e45b78ac5094e09ac8604c7b8b4e4e3c45e4ac598f63f4a45ec8bd21aa0e7c5624d6789523e42412cd67099638ba364c3af0e1a2092223d06723fe12dc8fb40af815e111c36443879c8e0a52056c0ad0d9217bc1c345c38b862f2a87bc795023538e61af90f71c720c2c7a082f10836471a71cd6d31c720bfc20691b4a1ef5b448db50f59272411c1328feea1e33a74772484f909e4c2a875d30f0bcd438e61291a49af3)) (q (ReplayFast.packedGroup 6 0x85c2958307028e191a12cc0b519b108ce11996b515a108ce1d186b284034c6c3c287430efa4b8401c85d7013210bc9f280c10a02567a05ec573261102ee12c84e6810304146de405180a2454c3d78f6321ca099c8e68081238e106cb7f4081aa3e02043d78f62810341848e6805122a64394133805301021774028915300a643941339061239a08048e580bb23a6116424340bba0c2177410091cb07b201448a9805321ca099c01e91cd04665e547fc8105013206e405e80ba840301448a990e504ce4734226844f04011776028915300a643941339061239a549c040d1c7083616ac040814b29d9121e7fc8105028109ce32686008403112c7fc91d523a60414504414187b200f4119809913ca02f639d873d0e861c843958785028101468728051052e0a848cb85c105660abcb8d91d5017a3d8c1008ff9090e13a48e382730d1e474420e961684e7470c2ec90e50b4a46e48d9831f04d609cc2fe8b1501b612e2243c5c100a20accb8d91d5017a3d8c8e190e500660a848cb85d90b4a0a5c3e687d50fa24b7c3c3930f04f24c241cd8e888403121c02840bd80a20ac4047405180a202f47fc93ff00360c94484968080a3439405e8ff9052647542d2963b23924ffc030806500a2003ca018f630b82097411d8e1904ee1a3c1b991d1082e470c10082bf0c9638d46fb8f248403439470c810318be080483088950e6502f6a018f63017a4ffc03285c104ba0dc413b40bda1ca16448ea85a50bba4ffcb1d80bd00a247248dc826b239a041420a906e8bbb16448ea8487852e0a848cb96f7239902f62c880b5052a58ec8e493ff0036003c05e859123aa08ec2ee82bf0c76032c8e68eb7020a105424391ca8bbb17041b9825c8197192c44340bd816a08ec03682b105724ffcb1d868f2392474420b80bd0132025c8e591971d82470c75b95e327da31ea05ec01b00a2003c08180b521ca00cc05e873d0e56032c03e822302fa217c83045918b821516326971a8a7b04149ab95992fa913be30680b2897312e41d283a3162112e654a83a1153510b68c78a84870f1eec1d542838bba223a0e6c67b02cf28cc9608d48809f184c9fe4045808a0a4c027406b851a1e4a027c0450dae073c0ea80cf0a4a558c45981d7264a031c06a80db0c86150c7668b0919ae4c9c37b806b0b02059c15f92eb02d2013c1538cd482cf011436b81d70a4a150c06780db161225940e781d52ac622cc67182af2f5610a43478ef1163a252c45a92b280d701142a18525019e036c5848643025217442df804f91d2013c19390c3201d013e3478622808b01142d6858319ae1a8c0e6804f070e588a027c08f039a3a2c02285ad264a5d8414a86430a4a150c027806b00320a040b382be80d72c242d682950b06335c35192c52af2063497486f70b0a001c14582af054201acabf84fb2f223734347834f1caa2f72035c04f00d614f43e48327064a1a3c1758df0839b01142d682950b06160466b86a3258a1bf499297612af21b5c0c686430a4a001c0e981cd085a0fbc14182bf25d20a040b4865d0a890a0e02285ad052a160c66b86a3258a1b5c0e981b1803e046a022c4b90c861494003870f008a180c7eb88230362174447495630e92435435082828363149400f9557000e011430188230c863f5c387852504461a4400f82b1036212e4141858d269618e2141c0070a8621a43f4939b0b7e23f427f92c109dd011625c8295008a10b4141822319ae1a8c34f92c5023510b615797ab121a335c5c5869f05150a0e2929563008a0a5425c8643000e0afc14182a5104610b42df8545852a0a041518525000e150cbb086d7161214f41768759194613fc2c78e9e808b149400f95630972011400f8fe90dad12e629285430a8a07843a988250972007c729853d99ae1a8c34e8b0913862f7a25cc75303c215142928e530c86013c3878e8b0972001c29e8223274a53142c888648a7b190c41486890a7920a62a28295104a3a2c414453d8e1e14f4003868f19ae219434e85bf0c4520a63218525000e150c67182bf05060a8465e9049161239ea412c643064e3f5c2a2854321a6340434785bf0b1e31ca3d7c01f011d1d4e1038ea08c8716bc32195272fbe1512321c0db01aa1f5a31ac2b327fd041e11081068c475974650456b9e363fbc13390468a4b182c28bc0070e21144e03a899c89d316bc09444b5807254e4b0d43e78b520c2c1f343db87b6249a251d171217a0bfc8a5447da71a070221dc153009d0cf619e8dc8880316142c095d487ff078ca6c94a487e7001c32785af0b7e23bc2ce8d1b09c2102472b8ddc871b09fc863430783264ea216bc987138d0ade0eb8dc6841b139c6b982d103d7143471f41ab86ce0f320adc16509ee5cf208cc37305ad044e07392c907e61d1a065c01f125102366eb8beb02b500b64a78463266a0b4200fd05d005a007cb1381eb0802023402282bd2ed653f415c83272092032c00f94fd057200b4b1381eb080202340228327209216fca9b893881974234124402d803e0ac471b401f8232044c15e802d019606acbb68007003e52840b788e91946482412490f082df0dcc0ae401f803e0bb4065820d2f3605bc43d948711290836106802d0232032cbb68ca2841b007c17680cb0232044c091891919560fbc485887b12c65a54379401fa6d200b408c80cb2eda) (q (ReplayFast.packedGroup 6 0x187c14f48fd86e23522467ccdd0fae00440098f488a0f141c68641c98b4a072231cc5eb0c711c062d193188357087c0d543078a560c1a2e4c7010b9122d61158fc68dff16bc28e45c38c26170a19fc6ff067d043e030810e807f0f9401f40f981f25e821c0c01f1c4104de09b83809167181c797463193ea154211fc23f0c61214642892e285bb08fc16e43859b5e39da00ac0150709229647f8d6291430bb44e14577800e15da0d3c007034d22261df8e3c9103001c76b487ba4ea36da434c5bf2009219600388648c5f08143174575914a15d242dc53b119d17ce29f944c8873167421c85f29053109c9f54825809a4b3a31fc2170432086c4b8460b9c2e457a25cc4b9169e2c841cf8aa6837706ec7db9003036e41c22e1c5730c7e2094305860f0e1e01142e888e90466170caa58f4c8c7f209431f8dab2f7620a231fc825187a182c63a870d008a2b6410d83cb0f8a20dc2fa863e9053023c7b2463f98ea18fc30f82b11729209615d8edd26ce31ca3e8cc9312b632fa0f3c21f073e5d2c0f34793aa3202ca3bdc52708ca2322398ca27145228bc5018881143d1ca6019803d1e3117c61ba82be8a7b0d74012425384a61c343858cb084a7314c3848c54834b094475a405da14e40f43d78f2300ba424c3e896ff04ce09ac826877b20e901763d78f230b5e1e4c853805d2162107c81e88290ba25d7451085bf030241d434681a51336041429e41a582065334244405da14e16bc3c9868b0d0e0174bb5909a80bb1a3c83a82530f5e3c8c2d78055082a069484e805d0a7b572c7ea42538f5e3c8c2d7879304d220920d2c7af1e46549c2278fd5020a105402a87931b225f5429e873120aa1c8c3c481a509d241320d2d5ad0e52094c234832b052e01442f881a490531ebc79185af0f26099c412c1292099072604c97630392175c25a852d1c8d017604c802f020a0174b194793904a193485a87af1e460af431d87931faa00bc81e89f3048a1e143c08743261e429caba8105035e17ec35882bb199e421a3c9c7930c9a42d42ec88250f5e3c8c31d88e5207920963d78f23104a41d4135903c904b1ebc791877b209a099c81e477b8ef60acc414477b8b82097419d80510ef642d4326828f10b6209482a477b90d2170412e833b00a20ca49ff801b2c76426c582823b0f5e3c8c6c8864b0c9e1c1c8538415207a225401985a526121df43c287a30fa61dec9ae90ad212616bc86248299b220aa4150905510b60de4414882500a1216e2e0885b2e3642d242dc85b10d3170412e963b0bfe04a43d78f23213616bc84984110d1e5e6c1b990b1057e1374b8b485b8bea1ebc7918297054241542ec903d006627cc13c92df0efa4c24176812908022252414c33b1e42006c34688f4904b0dec84347d188361ebc79147cd9a8e4bba3c9c28d20a91d66082841f20dd1cce27e979a8e57092c36a8de700c2019466946f59af6132c75e43f9936e12045f2405da5c21c8c02a846b00ba0fe2377d3ef20da5df481946cf8e2e1a42051c0b50e56366c39580950dde1b3c0eb873301451b3e1db83bd0dde0afc367872b016a33ac37a94cd01221a3c18f46fd8262541a367c6ef0d9e075c37a83bd076e0a4caaf85488d9f1ccc05a872b012a1bbc0518d9a822b3af42628eb281471b5437e83b90dea0edcab18103022a033c14986cf153238ec72480a319e11cce37783b9076e558c08a80cf01a61cca395c72b0e7b034ca14473384663842395d5630ddf547c37a82930dde048c38080b5012a366c6bc869100821cac3ea878726120bb4a7c472b9c8212fc75e841926b91bbe36a824b0f5e547c368c68f00391ace15e808e8d3729548f191df0d7a478234cc7090e1a0ea2165c69905965242323c6871a8518e615297548bbb3ddc17f8f58867b197c19e455f807237ba282c14702962a5216cc2d90cfd139e37b86ef0abe2c1219fc6ef067e2582243c71b06e62b32119c53104660e54273423394b230c41198967090e14142b9c60b1db91416bac8531090e139c1ca823312ce309c03c8535185e064c0ae835319ae1b5c3498527028e13e40c4842f0eae30b440984fd0a0a3efca9384b31f25121e29884e7072a309c618823312ce001c29a84870c1e180c411880909fa14c42738395185e30b42478573171a0ef411989670e1e182c29597590c92394c1b38d712425121e29884e7072a08cc4b38535185e13e466b90210d2613f461684872eb114c631c898d141e2b642ee8639131a283c56c84f915a2087c15e8c330e1a14c41a9837115825d640b181ab00f250722eec2b10bb918e611989670a4a5d64568863906ce283a31ccad118662b1c11989670c86223cacb863915c9190e2428ad88c731c3c3e288370f8e1ef43338641155217d497586d710e2109c293940515d117f603c821f0e1a5d6c0d545dd955208cc4b3870f0a622b4400385730da24084a9384f10f3e30ccbac870d06ce01e43fa8aeb027a13f45ed4573843e08cc4b385f50c1630cc30f93cb06ce5d62298ccaf0a622b1c1c98ab48a630e541cf8bb489cf30c461e823312ce2b4429a870f0a6238bc34e84e72a4e3134bac84fd113a0574530807909f2051c7c98f1d273636da298c23312ce182c38784e7189a13f444e85310715139e61e975914c2307c119896715a214d4627869b09ee121e03c842f82ca) (ReplayFast.packedGroup 6 0x23da3ccc09511e91dd604a88f081430254050475f812a23ba3acc09511d9178604a85e08ea702543ce4749812a1dd239fc0950e911c1e04a87068e6b02547e2465f812a197a36cc0950db1197604a865c8b6f02542db455b812a156a1f7c09507dd0b4604a82d084270254109453d85525d1a279d71709f213cc545416b82d631d461e8c070a7a29a2382c999168212045a244c7812a072c71481d100850ef626383bc8deb4e3436ac0952d1a23ba31fc09501520a2a303c21d285d141e5ab89a3090a2dda19ac21f066905fe0bf96a685f30be417d805c87ab181c30683e8867f29840398b42863b0f54772416faa0202ca09bc095063a04bc18d833f0ac218e4346816f026e07e40fd83cf057e57cc0484137826e0c7604a868d0636156c18e86a3012a0c6c097833f0a0e0c7461a8a48826f0c6c346816f026e0a34097833f0ac218e49a582bf06e623a49614561812a192c67c416f812a09fc152831c826f025400f815d275605bc1e781370ac11476b5c8cac89cb086c530435594720d545254493a21e1baa1f9c48508fe27821ebc1af028e3f9451c43bb88e6118a131c4bf0982017205ec73b0e864b7c3c280bd26f1097e187803d0f71028e49780a3082e103c7bc40a3a44a10747bd407f8c5652e48474005877641dc2d795cb077641dc7e6800529fa3c42002d07d012a01b403f9085205e0014bb18e1304d6418c2ff83bb20ee028c83c887d050e097c9f7868f07e61262051d02f00fe4214002976304d6418c0368e132636028c2499050814701541eb810500fe421481780052ec609ac831931b05da01b470980390bb24ddcb7b80a306f20a5c131905889270a84971833b112900163c2874300fe421483e935720a240bc98e80090b4a00e4aa0907b020a0014aba877d100a0eec83b85af09ca1d648379081082a41e42df939d0ca255641dd907729ea53dc266907f092614aca93844b2105139603683bb20ee16bc817800704d6384c83184e90d1225442ca887687770eec3d78f1087770eec81743bd898a01721ddc3bb083641f21ddc3bb2dfe09ac83143bb8d1e0f945dc43b988225aaa143c5af2ed501fe83e807f20ee19342d680b320c640bcbb59079025210347c5904080ff41f432694fd1e2216c4094904100a6384ca8c8fcd050e40bc019810500fe1cd439f855f051e4142143d4fd050d0ede0278508850f3c441399079082a41f2107c367097107fe52183a3140907263158869196d065610e875f2959050613f82872ea90486501814d143102963cc8892812b18fc37a93390dea18fc04a80a503921d4c0ff81950242337c68983b7089633ec1dd83c2824307fc04a8207028218fc04a85af0e0a083c97481210a3a34d2090c20f0e0a072497481410c7e34e405286d504ce10540904141814a05042d286d504ce014c0ff86f50c7e1d4c95b81c9012a16bc382820f020a5d8c1db906f2a82112c20a92d725d2139473e4141832a18fc6a686d5014a099c02981ff0ea6072404a8105076e115c2258d8d02823a8a1dbd527012907fe04a95272ac60ef41dc863f0c9a394423241c9814a0ef41db81ff057e18ec3a986d50dea33fc133863f1a765d8c3c0930f0066169404a81c92a4e025422593191d2d072669d97630f0a1d0c75981c91d2e0ee41de8de31b2e37f23a9d51f0129081e225952683ff3ae40cac64d2ac502960ca86f50c7e02541dc81ff040e0edc6918dcb014a368c02789930ea6569c0ef41958dea18fc04a85af0daa08d4382820f1b6a547c96b81951aae4adc6918ce7001e4ba46d8955100a655fc3c8846b1b591e461ec80992b551bd6a7e8094832b0ef41dc8de30c7e02542d786d503fe081cbef95271a4602946738d991aae4adc22580532aa2076c6e28867032918febca8094877733841878cf0858b18fcb6c8a0a8247112c46740a3984a0b140ca4095812a028c36a824b022a2824aab4115857a023c00e4095812a04543478123097e373a08ac0a30daa0ee41dd83b7022a35446968ceb1a520bfc37a8d2b063e0cac5568ba517460e5c0228bae8deb04540518d51012a1a3c25f8122822b028c04a86d507721c1410783bb077a0edc37a8dbf022a007c504864d052a378c23192e928463a0c9828e911daa0c7c58a8bd9135e2ea44958b84822b1bd408a80950daa092c00e83bb077236fc70387910f0a1d0c3be87a319e233bc68b86d5077a0edc74684b31a0a549418f8ced06562df4aee8ba5175a5ebc00246f5822a025452a86f50d1e048a52ac3b702b91bd625f8d16822b025436a808104ce01b438296ff0fb6048c67b811515f61bd426b81311dd621a2504c3bd076e007c15f40a5974236d2051c0b5014602924facd271de127ce2e090268cff08ec314862d0cfe38c24e1d7bb00ee01e44ba4987857a28b24b1c4d712c5259e285957892c73bac0108d2492c33e142258f7c92b7175c04c882f289e1ed24a0c07314e124e67c18fbf0d7e3ef2258cd33036e38549cf42518b2e18220d2c1a504a2132425892aa92532c346988d21098e4ac23a0d7bd13151b0636081bd2c3a1d041d547398e72106c84a47399e2a3c6203ec105005e1ce43a2807d00124c722f3c6bf0b4217642f3882d12274b7c3d18912924f106c41f49138caa1de246cc3d711b10d061a08d5a8e531ca481a80311e61242e2c7971691ff)))) (q (q (ReplayFast.packedGroup 6 0x1e143a180bf040e06ea2c4c02f262a01722b7c55920e640b4082802f067241942d2812502b218ec235828720cd156619c9065205a19342d78129207e099c02e85a91c9a0a3c82743398f5e3c3c20d83388a63025c2d588c4867340b48318e8d00b90936335805c8077093442586e7067100d601d803500823bda245c48b18323d42245cf292c0a3c221e3c5590bca28321a3c3c708363e8215ad2a10d7e4a8a144c5c10b5a0d1a141c64b0c9e001c1a985cd0b9e0a0c2ca828905660ad426c82c78c96001c2ca864f10ce30542b042b586a60aec159968720910a2632580070506165432782d10b9e17341a982b505660b1c245828928850b1e2e68353008a1934327864b0b9e0a0c00382d1092e0ad429882b32666003c00c864d058e0a52298c2d3149228cc14a42b585060d4c15a42cb949e377a15ac64b000e16543278d8b05a10a0e15e808f0c9e0d4c37b867b05760acc8248dfb003a06aea8f832682b70594b2f411382ca087403a811282332bac507815b057a263456c807503562bbc1658ae50902039c54f811915a21c2c1b394d282330b2c57282bd131a2b642408a0f00ea0874964874b0fc6442c5738a9f0e8e4cec14182b515520464bdb8ac085970a0c56c8a0f0e3215bc315934d03f607f4568843f08f60fc445685cf153e0d9c4038ae70cf223e452a4283941e0af44c68ad900ea087427884fd15ce05940898ae50d1e549c08a826fa7de01fa07ed2e901fa2262116c79f0f39044e2408112835722b4725415b95d6283c576822d153e056c56c898d00e62bb4568870d03561f1441b87bf0f661f0c3c68367043e22ac45785b9090a17f4482826f15521ae4322864110420a0c1258ae520da038407185a5007a030439d827f0c321c8456385310595056e1168ad10e1a283c0d587c30eb60d9c10f8ad902b620ec573422d953e0ae41168a0f0b121e6c048898d0c8601cc0478f188bcb051c0a68a368ab3051c0a58ab280b712749a38a47003605b4b96835080b3016402d8aac8aaf28741ae8b228a33245c30445058032396a090c5050241136612e88510915115657c801c882f105c78084131dfd105e20f84172025111631588a6886340e4265913287f359fc275820b087d0fd61688497125504ee003813b2cf6189c1c843c98d7a1b0c91843c7a4c6495420a8f98876b3ecc35e8fb0872322945058805126e136428c40a9815206b21acc049025e1574b7c434987f22f4a16fc02105be0a2a19bc0070c51000600083b4866700043b1432b80021dca0fbc00103ed0b3e0008826859331e4738426191c60982163c32712121ffa104cd21161a24a41de90ae83b70cf444a4199844e5ac20c7c0070fd1017e0198208804714dc0d0822703b5000601182cf06b2017c2188333031e115426597210001063e02f8023074e0d6202fc3c900be0b3a011c2cf00460f2402fc4c508aa13241fa4023859e017c1a484310666008c1638391078e1154265800102620cac19b8a831dd6063c26b82ff05920664a11432b8ab20caa1e3c4310666048c1e383368047155c21883330ab2048c19b85d72a2e4b84416882f00450f1e2ac95170fe21e1c3a28431066600e4abd931b2a5e0f1c00044318966115425b83f5aa3e00021e3c2ed035e2092195d5170fe21e1c2d083f4833310443d78444817322749c8405f85260d6401182cf01720a4c02f93fd0aae0b3c1e393fd072215c43be828f08aa4b8439184b303320b1c1998431066e1794b078963260a0b2419584448aaf12fc22a43c7859e4ff41e484c508a9017e147835903320e4401180390ae21df43c292e10e86017cb0e833708a20f2205cc293059e02e415e80b3059e0a4c14781030f5e0d641c885a9033211141e3826b295102e6147810306b206641c88023012e16a418880b9118206f400095a707910fde27e871911390cae2ac855700aa10441fb42f18fba0ff212ac32b05e209525d2c0750c0e50940c24ba384ee41225d0c67b0ffd2e361508de286af007c11180cf000e2e3415c8ca906ad2e365c682b1019e088c5ced3ed13e92e361a980cf1c392e1653a836718912df60028dbb180507661468ec503b12dc611097748087010c2024b1b8c263b72367c1f30c0d19d647486750d9d19de33b971a962f010cabf48a38c3a11fca054807843e05940ad84f70eae1d6c40387c32f46135232bc07906ca3bb20d2cb17034a42ac02e43018602195c17f88a2963326b45e68bbb2b2e2f5258bc1a51d6a017425790a8960b5ddc58b4341828a001204ac09506812c0604a8dd8856f025415b40a9812a02a20f5c09503d51f0604a87c0805b025401640bb812a02ea57dc0951b050cf604a833c95d302546e34acd812a394a524c09514912ad604a90d68eff02543bf450f812a143a268c09509a12ab604a8bb2951b02545464a8b812a330a496c0951259229604a88a494ab02547324a47812a35c2480c0951201282e04a8d629413025473649e1812a3faa497c0951ac118c604a86309257025452345e9812a17a248bc0951a79240e04a8e6091f702545b848f9812a346a47bc0951dc1110604a844091eb025471a48f1812a363a477c0951ab523b604a8cb891c7025448b48cf812a317a0b4c09502d1010e04a804291270254471446f812a11ba433c0951205201604a88fa8f73025447c479d812a) (ReplayFast.packedGroup 6 0xa451187af04da3d9408ac68f09b900a60cb8a61022a00a4511808f0a260afc09a8e5503d209b61008f2a83d3027c54083970746296408c81c3833e0b5442a4029832e25d408a8a7f14c2223c3df87b3005229dc1108485013e2a043848a230a260afca69893f01fe18dc07681ef04960ab4372827104fe0dfc52c4197822a29fc04f8a810e124d9c15c8975090a0abc0cb8a23146207a4995883926764ca41b98a4a832f045453f809f15021c241578a232f3228c204fc26d032e04d404f80450ae6046404883d6813f09b40cb81351472288c08a8a7f14d21c3c5308cd70dae063443886a30a4e29ec52c83932b221f1c3df87c50f7a1ecc41b9405280e3a1c213809f1bb6177c53b87f10f2e09ec2dc81c512e9065e534870f04da16d466b86d7031a21c4351852714f629640cb835306e2070c119854314f9070e530811514fe56443e387bf0f8a1ef43d98837280a501c743842704e229dc0e282e0832f1c3c2da887114f6335c3518a59032e1b5c293818d022a29fc1368a610e1a0114a93811904661394b8785db016a1f1c53e876d07ee070c523813d096116d608a8a7f14d21c3c1368a61111a17d4022860f0c0615cc08c82112e3a04a43ce84e50d261a8c52c823312be228cb79827114ee187c8368a3084db288c2da8353022a29fc1b982b90a26292c4ba82af1462039413645b5a6ce29f208ac2bb14fa298444685cf0b9a0454343884f14f6125c3834115911a193438885cd0b9e1c74a9382bd0a2629a4511897514c208844468a810e16219c1e6893f0f8e092c3a781150b6a29dc39a87fd268639e2433c353206e3952427c2bd0a26023c51189750442223427e868f14f2549c00e824b109e2a043858695127e0a0c08c830710a359149fc484f8d0e11ba425c0731151209e02a94da87af0f5c0dd4825863a318c584481f8b5216949524807a4b65bfc89147e39f26359c7cc47dd844e15049bf46eb98a612144e44493843608844c243558dd6124c1aa42d39aca0b4a2f5c5eb0bde156a2abca450aae2cd23eac7bd2dc91f2e13f82948f432f0c5e496e515611e7e3cf80410072402a3cfd0cf22191e6e158822e806b00d46dc8f2d005e3f72230c4611186118a01fc03f0f3653f495b43c584420f143e3874f25921f2c5c3479b9d8e3f7401b90308f2b107c20d926c8def08840f845bd96c229f41b38c508817202438786f70b7a102a36ac6d509410fce80883f3193a12044f44615961232dc30a46c7802620120f8c70b03e21b1a3c6c2270a8207723a5d63b0b8a11ea39dc305064e3aaa2acc55905291c56a7f858d2c6a53dc0318aac89b716fc26b94f70806006c9c685850cc2136c3ce436d8b7e58d20bfd6a702fe0db21e9c3d303fa1c54324860108f51c569b389ef0b5a04a41e981fb1a921ebc38a971b0e7e1a8c15790c31b162c7455a82ee8403385c2c88e1704d63e1c3c6874b1ef20d4c7c4830b09961cec00284b31f0a23a47c0813104011e361358f871c2e1d2c31d8f8906163de40208e1b1d5a32ec40f8f528ee713147c24201961e1df49708d1d272212847be83f70a020804a998efb051a3d4a3b1c4cb00091d2ea938f8906161d2cbca8efa8e9717043a585451f0d1d2e98d8781261e1d2c7c2844b1efa0f0c7bf474b8b5e4b94400473b898a3e22391ce171bfe3d92298c1fb04164b045804445996643fa1dbc84f10fa594a124c163174904966a49048810302441e381ba80fb27ac15090c680bf017c3d78f7080bf017cbca91ed2412106c036824914ce22e439d812880bf01f432690f320020924094915d2412017c04083b723d901f60368125243643cc800802f00da47b439188b9088a4d7484887d505da1d14904853100fa55d48ce81af028a55dc42f81ba8e4701b42228a6680bf40048799209020a480c4f287430f0a017c2d4921c824b48247b890f300660494146829323ba467490d921d10361afc3c0930f1d1104967b89001020a43cc092828723f201542228249243a1c8c8124125824a1d2c8004125a412193490d876324063dc4017863b020a04942d290f28ec74824326921b057a18ec2228f71020a275c2258ed124311cee45c84558566193c325908925c511167b88455000e1d8c800802f2412105408291f9050e18ec222864d24360accb1d90f311721694a5488e5024a46742e992030eee378a22acf7123da104439d845523f11d8e7b8874b20be47b23a5c2492b951cee12484112ed647e2391c12911711c8635f93e50afa30e2381c5f519b1093e47e8171049e1b9e3ca96ee8a33019431a806510ba17fc28c83f702da1b9c2ff88e909d22ff228cc6e7041607ec381817509fe13a428c858502511c0e032885c8dcf170403293ff2aee04ac10581fb04760accb8d829500562ba2361d64b166517762ee8f288d7313f4bc04513af76270c2898a22868f0d1cb674643ac6e18a604880048c4f2f4c4db8b8917f22fdc51f80e50fde4bec3034619a6da1cfa2f2d7c52f91162615e82868adf32d4ae88b2483b70bb40ed830482af055c095812d119e55aa187c30f062201722acd4b90e0511d691e86bd2475110e26d8474867328945108a17144e08dc2218a1a859f1e8416741bba0d60ce483285af0376572c7e541bb83763c3c19c94fd20c906ee2ac9073205a15bc834833920ca041405a90630b12)) (q (ReplayFast.packedGroup 6 0x55dc15880dd052920ae2d68ce480d3149427487af0a4a20ac9f792c72c7601a443e81751d9a1b5c14b868f093254a448a482b8a4a1c3c11d858f0d1e1a1c3ff8839001e006c0c68cd71056221c351890313e520e69ff882b8a4a163c410c68f052d1ffe3478045064e10ac9ff829785620a5a3f8d3ff0d2600644a7451985061462116c00704590bae17583248fd3001c47a47e38b1a164c2c288ec8e73132c39c479389fe017a3c7c091142606ea360c0b528210e06003884707011a0e1b3826c8c3302cc24a450388ea5b94281943289c754642d8950109c5100e26b84028bc3098c62e40b38c9a20ac05944ef8d0629246bf438b9e0206f47d7416f879e08ba059c64d016605bc22b8acc82df05bc1c58375016653f43c984ef0bc20de4147861912ca0c0465a461983d23c047d78f7f1e623ecc7ab80390d8117860b7838b06ea0dcc34680b329fa23a4300868f2e3617842778b1b0112186442d82af1142252c5db8e0e8c1b005404844ef8f1e22cc0b784ef0c1a11343c589ee8f1f05bc3268b0882df1f8c15c816f0f1e057415e80b308ae1e4c9f694dd2d460ac4b778613089a22cc1a985f50d1e18042748d3f2f865ab43f4826d033a4f2c5a547e99c664acc4fc89691a9e0e8c64947e3857205bc3c7815d057a02cc22b879327da5374b518613089a17d434786012d5a1f7cb2b8e0f19223b0c63e47dfacae25641d187d08f930e8c5bc416f82de4dba3c7c2bd1db905be15e816e86830e941a04297808a0f4c66b86d70d461c3c43887c90a7e23a435887e3064e1cec14b808f0fbd0a5e157829709d20a8414a84532bae21f473f88bd068e0d7c8d3964d0f1e3a223f1c815000e01649cd87e305420a5431280d9019221f45ff84fe8fc71f7c82b8d8a8fbf39cc75587d9a1862c723e4c7e32a4e0abc3e494b90f5e1f643ef47c98f9213ea3f1c3f70a911f7e11983f31b5647623ecc23319750f4e022870f0c025c6c39f86a30f5e0f4c309804f046632ec2e147c9a7de27aa3dcc091187606ea3d9c27f20d91e5e27e8fac8e97120c96443b5876a3eba19bc4fd0ff90b665a9899b09062d6212dd2e30e2e0b6419b88de80c3096c030874a8f17180422147358e360842376d63f107d0e6eb29867b069e13fc0fd885684db1cd43768b1f16ee0e6c1368b768c872ddc321895715490e6e1d2839b154a2cf46ba8b628ddb1bb45bb471181aa031c3e446ed8f1609b63888aa50f2e1bb43d7826d1f0a15045b147978e6a14a45b1888b16e91e2e3888aa50e6a1bb43c58b4d072e2cf43cb81c3057d1e5e516879709f22d623cbca2d16621e2c39a8b4d0e161bb44d294bb16b11e2e38897ab15491c463888a2d0e6a1bb45a6878b167a06c40c98b752c120afa3c5c735145a0a745a6473596ee2dec2f98b628e23190c5bb4671ac8a19c2321c1af19b62c7c516871116f60e943214711acc62d8a376c6ed05722d32376cb7704561c644c3856d16c64f74a358533154a2dec5ba86e5832606c214ec1910361096699d825905391b8e007801904ae1ffa02cc05927551a4eb1d807e8cc7001c34485948cbb25f42428a908c73320c79f45fd9e12132c79d41a383464ff224ac1292185068e14985fd2e9e115c0d184950c71068e22696ad052617f4ba784571c3e5bbc30986050b620a3c2fa82b105725f7c1ef936f000e0af4b5184ff21b6068c57e8aab15a65adcb9f463988ae387c2d897df02fe0f7c50845fd8b620fb42d8829305720af408196ef02523b34b48804f1a925d9c63180891c3e4dbc2f3c95918161224b2b87d10746457a2dbcb612e863ba2172cecb05c9131e1768e72880b10ac1934403880610142c687de860304bca5a42f5844e13f4bb642f386020bcc18582f488fb1a541c94475a7f259149f5415b860e1b8c0ad44298fd21e721f5c475247d023621481370cc5005602480152f561a3c6eb81d70382012406d83ea802b1a3c00384c7011a1a3c0eb801502565e54474847c802b1a2402481d10396023434781d7042616dc00a81d10396084c003804902a2205c3ec82be8b6f16349c8951f0381131e441800703a20124bcd80a10932131c6eb401586ee043c00a408d8d1e01242db808d0d1e16dc00380490cf22abc26396708b6f0124ae8800703a216dc3dc890d05760ddc33d89bd0b9a043a2dbc2bd039607442db868f0bce2fc40e581d10bfa50a4497890a8bfb2fc400385fd155e131a2fed79718e5179e0a888448bcb21ec3f1451f8f16147a17dc2fb0bcd176e0e08d87034916e603a860728b610921ebc36707ad16d6bec809081070e94041415b89ea056a089c4f70225025610180948ae708d446c41eb8dda07aa287c3670bf902be47c80ae8a0b003c28244e5842e1392258c64b0c7110e64a690dc885f001c21c43d7843e20820f3c36303cd07ae37c81ea872713d4217430d95f6588a17ac2f5061a40aa179c05d00a20bcc180437f899606ea170c059270d09ee242807519fa07cc0ca426d945a269403a8b5883d31794be38b1283634fe41d1946504e900a60148a7c832f088c07a80cf0361027e06a890903a21ee2014ca69032e298404f8a81111a00a411581e907420e5c1d18a3914b20464423819f1c86033c0a88df52c6219720f4c1e900da00a451182b10456549c38c8cbb2eda20ec2b6963b0a1e1a3c70b90e083d3) (q (ReplayFast.packedGroup 6 0x3e3c3818001002a2042004d227221a090c01985a501d247a413582450efa4b7c01e85d904f2187c3c187bb0f461e24000807b2016396418186990012471409791e9221a0c0c01985a504d609143c187bb24c6042c35f83ab035e4ae2004c30304fa026c005800904f21de41668255065a1964167829e821747a488683030066169413582450f061eec93186bf075606bc25340e9a21a00cc00085d90b4a489c07482ed06364c248e2926312261df2074d263000201ec8059227002a012488680330bb2206c188877d12261e948e2407ba21a00cc121950b25be1df403d9262807b443401985d9007a498a03dc81b244d00f6886803d035a0c44913403d8d7e489a000c2430bb244342d2908b007a1ebc7c781b323d20c24093826b26121df43c287830f024b7c3aa87370f624c3ca85827d04f2002400580e9013a01ec0a782190002042c3a3933b0bf223fc197836a8367422c1a982430bb244342d29263062a55ec3be87830f024b7c3dd930f04f2489c35f95bf04be0ea430f81b301d9078e194832703c5090e1bc837b0916090c243925b064e463a243d263096e422a121c4872016012424591e9221a090c13582651f1e56dc8b944a78092498c25396b124be12bc92d4243a21a498c24591e90616090c3c0930f0bb220bc91344a783ae0124b98448b86f6121c80595cd2116498c1bd8379096e496c8c783712a450dee8e2837b244d121e13888cc88b720b4417444d9332236c5a0444384c640c4261911485c7548c5f582e280b30a4c7fe90e9051e46648eb84430f0a1d0c02c44438ae247ca02cc039012e157cb0e87b5020647bc0dd805923d204147b343b5a7fa115c226845b01660ed46c3848b0886121c2d484a7275a12d2253cfa709923c5a243d3fd08ae11347e1805d1f5206e456b4443a7fa361c22b8f091e76132479b43b5aa3e4ff422d8f0708ae3c142648ef48717017c0dd84ab0986485a199c14b0499083662e85e11bd104065fb8d7d0c4d023615d820d1a964d9c04681010f5e0c9c18281e91d563e3c7d984cb1e310bf6baa879c841b0dd41b9868f011a0404705820c85f32ee417e82f904c60144189905a841b0ae41ba808d112a07a415d87af0d1e04049a68eab0bc23e3a0ecd7351fe905de00a92b8811b02341ba97ab063e04bcb40808d06ea0abc15d871b1a96336c0bb8487113a4b8c04781d91612430c11b85131f59076604683751a961c6c18f8177117e121c32f808f102a1cfc15d971b055e4b8c44e97ab19b6040423184671a3a10ac8598b6f16ad05de0468375055e0aec6a5831f2f56336c08087af02ee0a3c1068cd70f3a12c4996855102322c2428981d8841b0e0c6c9944283b30e2c7bf417786ea1ebc15782bb0e364cbc0fe81fb042a352cbd58cdb052a17d42d6971b0c921804094873f08f635246c586ad13de12543218aa3145619044218b2f13462dcc5cf8193066502360ec82b902ee0404059868f011a4d341e782bb055e183414a85eb0122307476289e117be118c6f189450d4e07a47558d1d10f63e3a0bbc177011a07664ab8090811b023404841ab826e0a520bbc8b723660abc97182bb057232d40808a5b0d1e32ac9a687af11d2141c584809110b64e6c253410185760404059817682030abc080951f02ee1a3c1b98375035622540f181a4835705dc1b992e302021b5c1ba884929fa06ac58e8bf9076a250c133894883570dd4080884905723aaa0bbc1011092547c15c8327060a53f42d786a0820306ac34483730d1e02cca8f871b057216bc97f934d052a17ac15d82af079e0a1c0ec854908964ef44a88443001e004c08080ad041a05dc10941abaa3e53f415c85af26ce0aec0d583050d432c7439d84948b070a0448d4517af2a0a5212cc0e50d6a2dc412c87be88735a6c0a3814b15710d3647c84628147028c593915f16ad086e0fd820b02da43da0d6c5a51c050556110821b1321049e7c7817b211503762d78f6d1df2549c22b844b1eea3dacbef8f2909160f0a064c05f01531c547b44069819201a441c80a8819301a428b85ad0b5e20ac06480d9008a5cc2064c295171a118a054c0690b82043c2d686d7105601142ff9467064a145c3ff85390be608bc10983ef01520a54064843880d30374034815481bb161441585ad031a39ac42285c1021e011409382e91412006c06e93ff0be61e6a093c5ad1cd627cc159829680d316b415082b10b0a20ac0c68e6b108a01a40d685ad052a1b5c0c685af008a049c561822f0e2606fc2b288050c1106b603485ad05621614415818d1cd6211402280dd024f17cc1174069880217fc2d682a1052a0ac415985851056063473588450b82043c36b85af008a06b41f786d901ba225422985f300d221047718e7f024e3fba0d6c0a1042606342c181ac82ab161441585ad031a39ac42285c1008a4ffc971801b00ca0ba41a681550efe160e3508d5482ab16b42c2882b27fe006c174858300320a2c14a800f0dae01a4022811702aa1cac44a85f317a521162e08045055e38ac9ff92e30efe006c03283cf293920e6157836f25c5145e28b831f064a011406e85ad0dae20ac2c187ff0e562026150968105291cae9ff80190e56512a3ffc5ff1071145e41594670b5a39ac2c2804501ba0ba428b87ff101120e62e0810f05622ab49ff40dd8b5a004c010801b27fe) (ReplayFast.packedGroup 6 0x3114b8480ec836b015c036809705620ae415e81b7036a06e605985ad092906d600483e508ce06d403c8028836f040c02b806d012e0ae415e826d036e0a1c27485af2eba318c158819d1a7e16cc1f2809b1ab245fc12a827904be3f7c0dc903484f3407c02e81b983722a6c501821f02f603b212fc103012e015c15c82bd04da06dc27483e501360a1c8bf975d18c616bc69f85b30562067412a85a90992040c04b81b707ca026c7e883df292d095680d91272546461c01b90a2836f015c00082bd11d206dc8938249898a44aa0dbc00100da16acb7f87db159206dc12484db15fd06de00084ad098a0ef494c94ff068d025e15881b72c76025c15c80d3019e033402b806d285216fc12a963f2c6a1a3c87797310249095606982b9056206d20dbc09705720ac4069805700da50a41af81b4817f045c467876511dd025e02b8097017e200c15c82b100120f9413580d300da06d42c7868f2c9502fe133826b001201b48ac868f231612fc959409781a6033c15e811905620ae41498b0704da2d0c30f809704660e8c6728b64812f034c06793630231015e04b80010e7a025c00482bd003e09b4780809b1e320ac415c8001020613a414385af1a7e5d747a38fb31f3616cc6318057033a3cc401bc0370b521f3c4f394a9292e11b40db93631689025e00f8f311f66025c1888f7e812f09541f2825f1f623c0415893ed1f663cc4081931b126a23ac3c28fa3012e12cc26287431eae3eac7d780bf1bc61f345418967035e4e3cba1932c84bf09547808f310082040c059828f1eda3d5c7bf872f1239095606680cf1f6612cc7d584cb2d623c62124c103224e0ee493f416ba4f612cc941413593fe40d2079c74910bd027604e8b6101e61a9408c809d05725bbc01482bd00f2314436f8cad1826143c386824b2b9223f45ef40f3813a00a415e92bd16c201e47bf409d9bea0ae411582bd1d9a1c64578856d2a4e2b3409a4031826a31cc09a824918da30f4014821f057a31d49ea87bf267609540798b952706092ca22820b01be1f0c3d6880b0f8e0ebc4988103107631bc0b281f7013a1374278886f179623f4603816b06ba1b7ca4d94131ba600c43924255826a095441d8c6e84ab04d46fa806d187a00a410f82bd18ea4f543e1875b09ba13c46d593fa849308ac61e802901ea4ba4ba1847904921bc4036853d2ca64be460384f10dbd04d601482bd02061ebc09a83530d1e21d426e8c1b006a58fc12a8b6118a20c7403c851d08d21a943e181190eb6097c20c8fa51e06195c1e1425f9dfa05647c642558052095427c8fac84ab01e45b041358f5e00a412f9349026a3db403c8254826b097c2de87af27da08ac8649743162e592c13c813484bf1ebc9f6825f04565d0c58b8cba84f31ebc9f680071caa27d4127425f8f5e040c18e84692d5a00d42de8d0310062d84491886b02b23daa12ac10321de3ffc4f3920084930574ba14247878e001211ec23d0009091604884390375090e52983970aad08365858b4b2e2a3ee209cc2bd14e231145cb8c9118fa4cf46a040438eb2010c09c8026836b0af40148b51172a30f463a861f112106ce00a936681ef03dc4268212829f5cc404841278a621262085cd93051503a654982b481730ddcb7783508013002404dd51f000100f635f8fd28067329c971400b9f6238b47bf4009800253f40048001001600f4861400b801644ac34780332249002e0048001007a1a3c959800b0136099c261918a8137130c7d9403d8b5e0acc094400b9e3240d41339044801300040058009007a00449de403d800e00f404d85af12a217ac346808d0d12156c9de828b0d46012c1c193211bee0c9415f83772dde13ba04dc5af12a255dc27384e900321c1c2f58777288500f6861957725c6006c032832709d209dc33d85608013002c000803d21864ffc9718065013602e40048a8723b102e66d0920c813716bc3268618801301ec19389650b42026c78c8f571e6217640048f5f1aa642da04dc07b064e2594394809b1e8a354c13b409b8d7e1684984826b0f0243ac8cd407ba2563ecc135920e807b000405985168067130c81a400ba9fa0006931910d001647a4185800123420a3c146922700664982005c0b324c2002c93180012342443414692270067402c3cf87208017498c00091a1221a0c5475781372115000e31d93108003489c001800124c2001c005808d0da61a8c02286130465002e3589263016647a488686cd0d961ebc7c7803304d60f9c32886530852496c05c820c8007000493080030526402a001d10d24c615c43be92df007a4dcc92b800b0f0a1d0c01c80010006498201ec00b0002498401e826d016647a488682650ede45ca01ed10d0072025c93185710f0a1d0c1bc803d00f603040d7823280f700f4000926106f2443493185710f061ec43c287430efa4b7c04b80390b5202cc8f483030f6a0304b0e8def035e06d41ca925f073a114492b883d01ca23841b4824709f2092201ec00124c2002c88692630ae21e143a18039007a000e76c8451000500f6000926101664d9c005910d24c615c43c287430efa4b8401c92570532497c5668097016a0304a9981af0a021182005c0010c9a4982001d61d24bd00068868243244e00048f4830324c617642d2845b25be09f400193092ace1e02004c6552ab6244ca1e40018012))))) (q (q (q (ReplayFast.packedGroup 6 0xaf41598965064e26545898b0301ca16e450c417fa9fa03040bf8965064e2862074c0010182178412d85251cfe1a3c15d83270972036c59f40c181d203040f140e9837a030432681ad26921ebc00080e9106620d43e987871abe44ac798883f09660d7c26d912281d3193415e863b0e0217ec07486251a8906f632681ad0f5e03040009129254a5bfcb2684b309b64a5a0d6c0c10002012432681ad22524a74b7f8875081e551494041ad818200042d181ad03ae0af431280490c7606f43808833106a1f4c3c38d5f102200043768f30837b447494596ff0fb6103c7d1954524ed06b60608001009202b4893929b2dfe1f6c2078faf2a8a49fa060c3e5013502b606080012f2a02b2060c64d077a02b40248249008218ec14684c5254a46bc2b78eac815b02b435981ad0426193429380e90c76030489592a504b6002426741ad807200bc79840c18426193429380e90c7606b406087450e8620d43c284c5100200241209128835b02b4326863b037a39bc91e825b001217b2060c2130c9a0a5415980ad2a5e030404981ad06f20c0c87f838705f10c0e109864d0c76096c40f930900121e0c26787bb075648f20d6c64d0c7621dc145911d251e174c0d642f9815a193431d8783106215c498891288427193414a8213164909e6ac194bd0a9903a607483ea84b70f940f1421392ca04dc65a41e385661acc15e864d03c64b8c00e868f0426118c01485131e8e3eb427c8db284271acc0f192e3003a001c6fb8de30109078e2e787170b9a001c33d81e306a61a3c1b9837108de1c1c6fb84970d0a0214325864d057a21dc5248463039232d4289857504f1078e33d86b3003a078c9ff801b0ac21acc00e93ff0032173c0f1825b05aa510c04241e380660072056c0ad03c64062056c0ad09b60c0a056d0131fbe084c056868f203e3ffc17c87af1e010be6208882684271ebc0f18f0104263ffc0bd8fd11fbe3ffc17c9018860734bc05642f9a03e0c2c13580ad07ca131469b901b0e2a404c20894ec8427078c347901883c7407c25f80ada03e02b480c809b09863f42056cfdf203e402c05690172a3e12dc7e840ada016547c80f80091fa22a3c3be8ea70f0602b4a7e8f010f621a3c7ff817b03c60daa056d3bd001e53dc80987a32a3e3f442d48ff7009e1954487901d09920ca480d8123202a175c2b9885d1fe1025604a80ad04250b3e2418a6a853301c414c861316110b3632e8a70853317cc9fe40718166361c39d8d8700e202cc19340718b620fb46c3950101660c1403841559b0e013e02783d52a020b3ca8c80b306460a641f281e102aa3aac1664155ae9e54640f082cf01660c8c14c83e5059a01c6424951903c214242fa89b125d60be40aa89b9135636544d4849300e105560f085f5090a4ff45fd8bc715760554a18870b07464eb45f9810507590be60f089ad0b4e1a0468542cf8a1202cc19182990b6200dc1678955038a18cc69f42cfaa024dba166c3df00122a5215ac93b19250a660598d8705e50a46bec8bca84fb262c4e389df08ea276213cc9af078a2ef2132ceab00122c72030d4b900c1098e01080110b0509564e3899b06ce25ca0fbc19103ed08361068255212e130c9434255895612a402e420da1324a2425b9284812f132c259909e80b71ebc02b9043041a170408786090412095434682630686528404b82a92e56016c00d850b08ee1bd2131c68d0c124b8c42e82a90036025c33c8a0a84ab193c3258689012d083696393412c7606d4b9782f9056207a20dac1b51f323c4c2618f92812f1824104875f05a2143431140578496025c133820d00ae1a3c3d7825484bf1afc0d642559f265cdc752420d812e099c125820d04aa1ebc0da42558f5e15ac26d82158e720d1a106c09700ae1a3c13189192845015e1258056836b098c7224097812e1a3c0474097a77606ea047c4430862444202bc057012e1ebc04781b504ca3d0c2658f0a836b17f4796408f812e023c752409784d609a4b09408f8bfa01b61328f4e80af06ec036808f00ad01b60dd801f00af3814265900c806f015c04b806d05720ac40da8255006e097c13c8001057a09b4b77827d26961a9410a820d18c6200c6a48b4b0522187c5854291859603b2106c2bd04aa09b415882b90c922c2c5a5820d15463ee467287c884fb2d5c5858b6b16961044148866684f3000415e806d2dde4fb411597432eda20ec4fa87c10a361e742cb8d4917ba2c9c208816a84bf00dc12a81b500ae01b404b82bd10fe3b3415882b92dde0f9414384e90b5e5d7404d8d491046318c579825f29ae549c2f997d909e20c9c5908a9516224124b458a1884bf13a46a483e501365d74143825f0d161e749de8cf50026143436a425f82fe5e6c19c403780ae01b404b82bd04aa09b415882b92dde040c34784dd16ae097c1f2828709d216bcbae809b22fe5e6c6d38d3f18c608dc2d9819d253e461480c80372141097e15e8057036a095434784dd16ae02cc4748001083a4a7c5b08c5d2dd212cc68e929284ab00241f2805700da025c15e8ecd05620ae4b7793ed020606e46bc825f2186200c4fa93ff25c608ac00c827904aa09ac46e8fdf0b363a6ca63427980120f940368e0d2c95097e00483e500ae01b415882b906a61a3c26e8255083a163c40192b284ab09540db861f172d095615e8c90836f) (ReplayFast.packedGroup 6 0x311c1838c8701260e9466d8bd48127085c0c982750ece13f426e815f09322774606816101ce0ecc195406f95c2085c29681930e16015c1d193f9006e1f1c4ee874f01ce1aec96481790aa9015602b803713ba087c38586b1077e0f841e587c70e9e2b843de8c9118ea024c086806f00aa02dc3b6893d08d250c464693eb0a0614b44c7813f0f21024e07380e518fe2e64a1892eb1052323202ac0570e161ac41df83e1006e277463a940d00aa039c63f4057843e1c2c35883bf07c20f2c3e3876d15c2015c297966880af2b8402b86e51919015e648821f0e161ac41df83e107961f0c3ad8ae118ea14cc79e89dd020a1ff419b84f1190e051c0b296fa80ab1ac41df8ecf28623242017c6730d9100960128093014602cc14a801f05620ae4b7793ed061a001c2f5859d0b5e01546f196e9005d015600380b3052a04542f5859d0b5e1a34344868f0162007c15882b92dde4fb4186828519ca02f4639801f2dde4fb418696a3003e16bc1a982bd0052094c03c805500ae1794674939a817b0af4016d32d005902c608a80b3052a007c15882b92dde4fb418682bd000e1a2434685eb0b3a16bc04e8463084e378c0588b4b154633940168b79086611d45b940a796822a745ad855516a9028e2c5802501660a5404982b101460a2c010801f2dde4fb41868d932e460c92051c5bb0b7e318c0598037050a1a3c2ad84dd07060c74192951f129d009604982b9003e5bbc9f6830d006e0af41768007014e16042c585c10b7e16ec193831f197a318c09e8ecb06f2028c14781a31ff64e041c79583006a205427880e926de20ecb6a8451004a2c9c5c780c6804b00dc15e80bd04da1cc459680251d322d0205ec01f020630144358c251bde177c05e90ec81d3318c01b801f057a040c2f340a38126029c2c0858b000e007cb7785c1197a3b2c2df80f1063e0c9c14a828518f2013405140c7857a09b401b801f164e11fc75897430595029e15e971b052a007c00380a7049e024c15882b92dde4fb41868037064e3b2c6728d9d290616742d780ad014610acabf932d013a154445d947b1ba239544918f728183007c02f8d6f1ecd028e00f82b1052a36749f69483015a001c12796ef061a028a056c01f057a5d0c17e84dc8147339414a82b9003e0af40518141265a154445d8e551cce31ca051c037003e0af4631879d0fbe028a053c01f05625bbc9f6830d080a4cca04ec037003e0af42db40999f9e0c9a049c58d003e024c9f6895d0b265bbc18682bd064e5c6c158810b0529024e04c801f27da25742c285930b1a0ac415c96ef061a040c176800701660a5431f8de3051608ac49b8465012634043bd82332012441447592488133163400f82b10b264fb44ae809901660a5414596ef0c7e08ac6f18585061a001c6808d93064a59ec6c040998b1a0af404c971b0529026600f82b127da25742c996ef061a0a2c0089730812f007c11180d12bc64fb40b4405380a619ec15e82b9018a033c0668ba11ce204a4034824b006e007c15e80290232094c27280551076127cb7c93ef1b0901565b08c5100f20d9c49f4053803e0af4b778d4904961704094810f1bea046c1118229100601a45b08c510b0e00a404e850f1d2500c633d8505283e007c401821b1a9100be1198030801b53f4795800d220600bc88380b30c9a439c0c090ff083e0a6426e8a70805f003488194fd1e56014c006910329fa3cac2d78055074e5f7c01786fb000a05f42c4897280ab0034881910909764412029c41f21fd00be87f800d220653f47958fdb0df600bc091910109524422017c02f21fa32cc0ac400d801a5e547ed400daa4e547c0068457012d0036884951f000a02d4a7e8f2b220e0034225910503c2382436b86bd142a1a3c0bd90e6801b547c00294fd1e5602d40069101096e4422006d10721fa175c7ed800d2a2e11a42018ccd21fd00360298fdb21fa026401787eb0fda1c9c006811f21b2127c26684d721f64ef40078915217a0fec20a90fe80a7014c02a90bd0d5643ea006d0fd07b2003411a82390af642f486c86ab093e43ec266844507f9025e882800509924422043c2a304fe282203dc64d0531010618e80028017025c62b40038f5e03a4001804101820242001c00b0012193400190a509964a92001c00b001225940bf8b0f0f024c3c31d870100f6000c3b1407b8566002c05692a300f64a445c184e7014e114c4fd87068007002c00180088083002c00483e50c9a4d2431d82ed018e4cc48618e3301d20a34020912b21a21afc2ec85f7105a244c86f831b02690106074828d0016031c719864d26620bb4004863b0082021c5c185d904bd031e15993ff0182170412e842b2e5d030632680c101d2035406380db0016002405682bd0c7625940de8b0f0f024c3c0f192a3254a073c0ea8701252227ec449800b00f62e0c2e4870683c7002c00480c10426078c3b142138016002432680c1099642920f1c00b001203044b281bd00072c3c3c0930f000506f6060817f801604d400440e98016096c00440c18016002412d8283015a075c00a920a8017030432680e902fe192c327800b2f2a23c414a81ad800e17ac3fd400b85760acc0bf835301d203044b2864d29fa0af431d8b15132a2c0c5888b1d0be651a459084b900161c2c87f923d04b21884472417f81d205fc27883e50182)) (q (ReplayFast.packedGroup 6 0x1a6034802c80af015c0b0802d012e02761a9805a812f007c02982bd11d20ae4003808100de00dc2c485af0ff21f7c6e040818e1e020415c82b1005a02cc0128377012e063466b87750d3e0b7c14a4097803e00b415c802506ee19ecb7782bd014e0d42040c02d0166339202bc68f0059014e01682bd00ae014c037c1150059014e029802d05720d4c01b831d01a60ac409c827100d302cc14a4053803e02743528adf14e2051c01682b92d460d4c62297010f861d6c0378c850f7e4cec3e3876d0f521c349f682b1172e187c012805316ae2e5c5388147005a0ae4622835317a60ddc1188c8b00d2061ca5584f103de07b4458829f03ce0b04133831680d3149c0518c7280a700b415c80b30b4e339445e4031806209a4135902880633bcc784402f8092053a016c02d057a0a1c018802d003e014c06982b9010200bc01b82bd0206068c2d7887f11d25d743fc84891dde01e47bb80dd1d9251343e84031805a007c02980d32dde0ae401782bd059613a46a4402d803e014c06996ef057200bc15e809705961b146a488e90b82005c02996e9084e0ae400f8081005e025c06996ef006e0af42e8802d04da031cb9d8d49032e10cc5a58aa316e601a423a8b78805b014c069801f057a0ae404085d1005e025c15896ef06ae0b2c33d8d49006201a49ff858f00321a2c016409780a60af443f88e9017e005c04b40bf8572020400f82bd006e21fc01781030b0216fc2dd80bf09123bbc03c90cd1ecd025e02980d308ce149c00f82b90102340c06084f1006e00bc06f80971246106c20a880323c9025e15c8081006e007c02980d31ece3ddc20684cb1ed206ec04b816081bf034c01b82bd04da5cec31e8197169628ac5518187004a2c72029c2b9010200bca93805311aa0ae40409527005e00dc18e8197023200a407a82bd128e314400f80c109e21a1c056811d1762051c47d972900d21f8c5b081bb104a53fc0ac40c1806e017c20c80c0817f0af4474976b0ff102060178081013b034c6394081857a00bc6488037003e0ac4003809d0102088c02286a502361f44b2b8b57108e1c24b8483cd17a61efc335933b00da2e5c6888c7c815b13cc3c94081813a009404040a780d204a204ec02511b900be017822b003e0ac45ce82b1057200bc41d93ef0456215c38c823b022222d406980cd018a0adc05f862f25c6034c06280cf019a044433d829b00a639c404e8d1511ba020204ec2b1057a0c9c481402f815a08ac15c8133056200bc06680cf02222ba4b989049024206ea017c83b057a09b401b801f2e8637d4063809d033a037ca138f3d2fb21cc459680a708fe2cac5a28b6716da2a840178b6882cf280c6ba8858826719eca0f8132815b08ac15e83f710ae23a405683a70222245c15b90f4815b007c15e8ecd0456215c1fb974321925bbc9f68b17015a165c0b395272a3e5f640b482b912a505a600f8037037603742238415064e0f1a0b3c2bd003e08ac42b83f71d9a4324056859721ea0af400f822b10ae0fdc76690c9015a165c0ac835702c30094048415980da381425990b9138904ce00f834b069e05c409986e682831afc3054135876207da036c1351eee01b479d4135a2c2076208fc3ef02ed012e1478d5280733cac01c8f791f121dcc01c8f791f1205042658005023e3d6c17f9423097e12cc65d804b1f05047e01c8f79026a047c7b28f89099606ac002414d8cca34720a0c0391ef23e2426580050092075c25996b11f0104d60598f65023f080401c8f791efe3e2426596ff000a106465d84c509663e0c7c2804b8e2a3e0201cc0391f0e02cc7b28201076900e67c480391efe012c2d793bf1f12001418a81348073012c77d8f7f0b4a00e4a8f80052af6550408f8960809754647c3804b0b5e3e243eb85a508b2113c7c28f7d0d7a4bc441a87872af6547c00240958542139c15f836f079e0f4415585c5012904d60028efb07863df408f82071f09047e2648f888217089c0d085370216529c0ee410b83be07740cd855d02cd03c64ef8c9318ee08841df8b5b170a0f343e1875b14ea01cca348ae3028e1fd40c1806f09e2058c64487fd181e14cc1598e9481d31c5c9a195270da102f610e8a5e8163322c2948c9281270244123406f89ea4c8a02ac26d18ea01bc64a805719224d9c623870b14e6087c1b383cd0f8e1ef40588ae107c2015429780930a66477a058ca7306ce01bc64a870b19221c64b4180db2f02277464d84f1027a3c9a037ca731922015c2a18ae1028e01bc62383f7190e059427a85f30a6a323463881930dba1a0c052406f94e632442a1805719b62f543c7836504d9015e02b8c951922150c57080b3037e32340c9852b14e6051c0588cdb19ae311c13686a315ee0e546144057992231d453980b106a6015c278806f0a8202f4623821f0e160f343e1875b06e24dbc1368c0d13ba01cc19a40bd99b602c2037cae12d1602f202bca730162015c646978100de02f666d8c4680af14cc38f8c470e1650c463f8a7306a65e0426e826d00ae212c4ee40b181622b845ea8a73011a311c0748c950666005405e40e98a86324205ec21f0cd60e84648946f0a86323464a852903e102c65ea80b1073e311c1cc8c2901660e945c58c9481632f540a681af0c5101be037805518fd028e21985230e59024e5708c8d2dca123434a8c7f00de) (q (ReplayFast.packedGroup 6 0x4a40e8828f023602ac3d78071042a02cc0dc845d0a96035c11c815511d20b7417241b99a3e0852055c64d00e25684bc680ab0b5a04a425e411ba9724fbc08d40d781ae10ea038c2150c260a4c0dc864d039e01c4a3c81a0839f1ebc10a86130c2219340598495046e073c27184ff18423b7a0e7c237157e13fc94d41b9842a14e422884570a7606e430881cf0c9a1e2a0e7c7af042a1844147864d0166068424a81cb055e1bbc54c8cbb16ad06e610a845103e90556059831f024b0854326808d00161844094819b02370a3c836405d890a01ba027c181090a2f1a005c00b0c9a09740d0804f2fb216d415a812502aa017433580a38236028c2408cc08237121423f811a82ab284c24281ce824b0ad41e3824d0451013e005864d0c260972025c0b300871ebc861400b8526013c32685f5001601544b2817f179a2f4c0aa8bbb0fee2f2c2e18c9b0b4d002e027800b0086012c734400b82025404000804f03c6002a027c0430c9a02cc02782e101361e9c592800f051e354c2d681250252430c0b58b12824b171c203858d0185013e02181010602193405987a70022085430886b707fe04a41cd4043824a1c64021856d044e024402780b303f621240dc8e7a83c7100c0f14043820204942b280b307ee1c6402185b50122150c32686871201010ea8082a30002002c02181e38f5e078a151d5010166379446e8e7a837302cc5d1415581664d9a092c5910f5e02cc17787d88203040415181550b5a193409487af016622fc1478ecd05be46cc0cd8231055a082c61081b9024a2cca15ec8690b1d0a8e32680b30cee535a0e8c6130429040614781010c9a02cc474881505cd040608080b3206d040610a864d01660a3c308861302523524b29820303f6082c49788bf0af211ec0d081d10201098686381a0842b193410a80b30579085610a80898c9a27b4044818f0bc61e7210ac64d1db202cc301860f0e1e0842030d2c700c1078e10a800082d705ac2088d5c83a302cc592400d801a43e20e5c08d0335028634780a0827729d4098cb5b00e603d2050c7af2a3e00743438131027601242e081d10396146413080a111c60b2209dc42b0c6904c62e7868b0d0e1ebca8f801d0b8204c423188f9034604ec3ce82b30fe104ee718862d0cfe0d14b3c953f266504c6098951f0b9e1a2c34387af003a1704432864b0b82078c0878519151504c6a8f85cf0d161ebc00e85c108ce07dc1be8131027619fc1514093917a024a00fc01f05ad025600f809481e3007c078407b803e01ea13ec01f04f90b3600f82cc84cb007c13242b5803e26c212ac01f056901c600f807081ef007c12a4007800e03da17cc01f0899040600f810083d3007c0f442df800e1cd216cc01f0dd50b1600f82d882df007c0b742bf803e1ee215ec01f07a50ae6003851e856f007c30a4211800e0842158c01f137d0aae00f8ac28547001c1c8429f800e0fd2015c00700550a6e00384d88533007c1a44285803e2c62141c01f0e0909e600f82c484d3001c714425f803e57ea12ec01f07e5096e00f89c284b3007c3a0424f800e191a124c01f0be101ae00f806a848f001c4de40cb800e032a05dc0070175090600f84908477001c4904239800e3f8a11ac007207508c600f8eaa845f007c584422b803e2b6a114c01f10a5088e00f85688437001c4304217803e141a109c01f0949080600f893283ef007c28941e3800e18c20efc01f13250776003877683b3001c57a41d5800e37da0e7c01f187507160038594837f007c1ee4017800e005a0dec007092d06ae0038822834f001c40b41a3800e1fea0d0c01f13dd067600387648337007c15f4197803e08ba0c3c01f12fd060e00f89ba8303007c4d5417f803e26b20bcc01f136505de00f89b682e7007c4b74169803e26720b0c01f1329053e00f89828273007c4cc4133803e2702090c01f132d047600f899e8237007c4f84117803e25da08ac01f1395044600f89808207007c4e340f5803e277a079c01f133503be00f897281bf007c4ed40dd803e274a069c01f1371034600f89a2819f007c4b640cd803e26ba063c01f1309031600f897c8183007c4bc40bf803e269a05cc01f131102be00f896a8147007c5004097803e25c2045c01f139901be00f89d080d3007c4e44057803e2752029c01f136900de00f89a0805b007c4bd4025939e007e037803700ae009402280d1005a0ae400f82bd0d1a1a24274975d2a3e014c76682d1112e390c68480b880af007c0128e2101de578c068802d0166015a01bc025044600dc00f80cf11a1015e04585e908c5014e1c0802580de00940698037063a02bc37c806f004a034c0628097014600b41b8868f2f2a01a496380cd0572015c01b801f00a60a3405f82332b06069c13c88c902e61e544b48fba817f00dc00f8039083e45aa057c007005a1a3c012979500d21a2434680c5019a034c2ad80bf038a02bc49585151c9e045c49740bf804a034c037831d006d028e01680b3006e5c7436b8cd713f6071418e4097805a0af43478097100613a40344097805a1a3c0128111019a045c3a982b906ee031400387650cf6015c1a9801f1bc2162402d408186a61a3cbca805a80d3007c2c7805280af01bc5b080d3004b007c0168057057202049f696ef00de01a4012868914562a8c5bc8b1d068203cc09b95770171) (ReplayFast.packedGroup 6 0x9c0fc8389019102ae0018525016a095464080f517364d34073813b189203ac0834081857602c40ea80b10d1217342e787170102000c292864b0e0e02ac1bb80cb0bd203a406b8049010f00543d2808681d310b40af40d780065dcc14c84f31231032e0de8d0918460d4410181fb041624bc08f847b03b60a62055c0b10d120204383864b0e2e1494bca80ab0346198447880152d6e18e2055c0b106e2020434480030b2617a4065831d0156072400a82ea819702c404086890bd25e542e685cf0e0e06f4292864d0cd2117a064c39d0c710206058871d25f25f6c1d393430a4a192c0ea80c90156114c1b88689051a0364065839d15320af41c28080819718e40cc8c368193075428840b18192078c343864b01620c9c0e285cf0e2e0acc0aa40c988aa02c6bca801c8153166464f82328127049c250407b83360a8406d829480d758240cd40698f5e017e7b6802180be06ec010951f1ecd017e0108f672f2a00e47bb831300423d9c03d8f7500be1b5c7b9813d03c20c9c55e405f80423d9c1d3805f00423d9c026806905da1e9c06b40699e523be40108f6700f63dd41e182071ed5017e0dd8f7700423d9c02f80691ed6048c25b8f6e80d33be40108f6700f63dd44ad803880bf00841d38f66804300847ba805f024a0bb47948f6d1eee0f94a1184cb097e271420680c903750086010805f9ee613147bb402181260f940348f6d1eee12fc02f80211df201ac7b5865b0151024e1f289c480d73db41f280211e523ddc25f89c500be1c540a68f6901ae167a010c3e5004101a67948f771ece00842628f731eda271425f86fd00be0bb438a90cd284500867bb837f1ecd00460148069168601cc10e8093189a314461e87af022613dc625800118aa0044629825305b25e645c880ff0c6e02c41f893ef08461ecc010806b0fc2307ca3788130f6e313a058c0690126313461e8113189608740088c5316860004129979929722e42010c7b3046600e2008cc3d00d200046288719012631340898c4b0f5e18ac2e785cd039209bc0748119016219bc33982d1053e23e40e28c01037a3424008802113d637e406540b180d2000462a8093189a044c62584f702ca2d0c039821d01621d840a381848163314404981c9084e17342e7862b0e323134407881d09aa134c9f583f1091a313c21e80f903560a7a049c7af00d230f45a180770162024c0008039046632642cc40b185ea3142053c4f90ee1024e049802909f230f2049cb43180213346288069005202c472a821d02c6062c3ab875d26761eac3a687e5106e00ec5c880a705da024c0ae84fd1e6a0acc61e806918a61d2c00082d904a619140868423084a2c3c30d80e305e1024e0498c5082b7549c00e40a79caa31441bb809389fa017a027c093178e2eec0278181014e2ac410c800117921c244828b10814f2f14bec8bbc809f024c053804f1775029e5df8181177628d40498bc700022f2438480a70fca20dca708b81030201d4a5c83f109f2108a053c001101a20645e28bbd0e3250c49ee8bc30f422ac4246815b0aa62f0204cc7510ec2181c0f994ac81272f140c08bbb000612045de8bbf0c5617cca3485b50b9a57bc07e823d086a0772043ce81048d01f682e8f1c80030004292808d052e066a01ad4231e61000604980b3010e0dd48698cd70dae3394022869d0d3e1a3c0d18249031a029c131870f06a60dc44388e6b01320a340e892c505da1ac403e853f02de07ac2f280351af22b141ed926926364f943c287810afa17543e9930f187217ec0008217124e3a92000c001253e10740db41d1929e02ae11981f70071026683682ad040a07f458b92f90b1e59741308d188127021c04980450131024e04380b306e2335c672869d17ea4ef2043c1d119ae1a7434f82090346205404680a703360ddc055804502de1ebc36b86a3031a39ac3878087042a0cf43ba80fb17de024a10ac0a70f5e0d445428171012742cc0494087833605bc1f28091074e0a54132808711290826104808d1042066a104c1d1031a08b2055c1d10dae14fc66b869f0d3a1a8c0228091041220540d1808d2a4e0ddc05397a7015508260e886d70a7e13f40e88cd7123e1ebc1048045012207dc78d42098b5e17cc1f441278c9a049a06ac0d5087507d6315866283c7193405040bd844202f20e7c003033506e600a82aa82d7193476d41558b820a6a023c0471f69049e0de842e823708fc11a40d79e821772058c33f00d102ae128820880e31afc75240178c9a16b4bb580170b5a02cc32681d1024a0c9cbef8071042a181410d81292ca61ebc14780ab05da046c0d080d719ea11c4290808d04061be4219838f01625adc65d411b80e202cc2d6864d0252594c14780d7011a049419397df0f5e0bb486186c31cc602ee0b5809a802f01c410a864d002e05d414786050c22035c30080ba802f01c410a82732f8613b433e801681af24940aa40ab842a049414984e30f5e035c05980710c0a184410d828f0c9a04a41938155122202ac09384512582046a093c21500e20a3c14981250c0a184410d84e30f5e035c059832702aa19340948911015608ec08dc60119e902ae09384eb08a208ea038c1250c9a23a4038849b09fe02ac0e880712f56152c2ed40ab8c9a02ac0cd40b18162152c1ce83e2815702cc2d680ab2fbe0c9a055c64d0b5a)))) (q (q (ReplayFast.packedGroup 6 0x2e6c9a180610f660e7401c410781ca13c49a68c9281cb04c4034814b1856324c08380e5033e06240d9878d18ed062664987dd18ed0396098810706ea2f5c07a805515c63bb43ab933b055e2e6c5ad80e526520dcc607414b8342041c1ba905d17ae06840838131029606243ab87ab06e62f5c1bc81311926303c161969d191213f41718f60820f04c407a821d19260154624870d111e1fd43e187c7027a1d6c3a78c77031607cc08380b5028e326c57141a1826201a20cdcb8516b501ee10f83cd0f861d6c44294d28007000c03d406b800601aa00fc003003d0256001809480ab000c02a419980060b320cbc0030569063600182c4830f000c136418580060ac20c0c003050905be001828682cb000c12e415f8006094a0adc0030491055600184e8829b000c1184141800608ba094c0030455049e00181288247000c10b411f800623a2082c0031d9903fe0018aca81fb000c0d040f98006061a078c003157503ae0018be681bb000c62d40d780060372069c00301a5032e0018ad48193000c52040ad80062fda051c00318cd02860018c528127000c528408580063192040c00317f501fe0018a6480a3000c630404780062f82020c00318d500fe0018bf28067000c0cd4031800608a400180a2804f000c0e54021832e1d4a00ec2f700a1006600c82570515006e3d781e900bd000e15d864b00360084013864d003a000c14a85cd0b9e156c0de87170082009c32681ad2b42412c4784003808e000c01082990b9a173c00d8717003a156c0de87e90d120104013864d01022924ad0904b11290076023800304021acc32684551e7201b433a840b0282095200dc01b004208b4343879d038a00cc023868f004e1acc00e80030402173cbef85cd037a1a1c38b803f010a0b1c68482ed0ba623e401840338b9e00cc159955927fd00ce2e685cf0f3a06f434381c50d1e08b403f8d09056600ca03fc6870e2e0104013864d0699006e0138717008219343af81a3003601fc343834c80ff006c38b875f0346009c35980410c9a024c03f801c81271c5c3af81a30082009c326845500ff1a241a6401b80361c5c3af81a30b9e1734020879d0bde4ef400980928037006c38b889d0e2e006c348867b0b9e5f7c03f408586420bcc14c407f808e0c9c82480ac8037173c38b875f00361734344868f0ab606f4b2e849a8037173c2e680210e2e55fc27d801b0cf20b440de88050b9613ec35985cd086e1bfc36840218e2e18ac2e685cf0042156c0de807f010a0284010807f0d1e1a242e6862b01920fe443440c980821a3c225951f0349028601081d5004e19342ac407f8082193401384630042075443b80808043009c02086b30b9e1734315864d014208b43ce824f037a0084231801d086a01fc0308d0906da09da010c7170b9a173c31580a10f3a06f4042802081431c5c02085cf113a084421a81c880431c5c02093bd002617342e7862b0f3a06f412786870c9a028411686b30006011c27f847106da008413b83b7086a3422010c79906420bcc82481e90041011e02080270c9a011c31585cd01fa10d40ee8fc8810b1b1c9de405b874600e2023c047010a016a018c0270c9a18ec0368f390b4217e481188330e86032425b80310375032688f8fe12a623cca042c68f0c9a0284193405b808e1a3c32680a1057601043d7800328d217cc18281e9009e008401c820f03fd011e0648041000602140078047082a004cbed85330f5e016cabf90b3093a547c106408581921ebc042800300b613ec9de89fc808f01043d78085004e3c0c06497db0a661c7402d864b2166291c02393bc81930104bed8533269a1ebc042800328d217cc064805b09f6032c50680ef14d6297c53a8a6f19a211d4082846b1f3d032e02097db0a664d34a3485f30196040c6248c41159e310c039847c81970104bed85330f5e51a42f9864d06ce032c12c8ae315ba3ef47df870b0d7e59aa065d68b027603c46448c8f0db60e4a064c28314422a745ad86e516a90216042804109e25f6c29987af269a000ca3485f30e3a009c326805b0c96291c06484630bca0f6c213810504f90326278951f269a032481b8b270715032602084f12a3e4d34a3485f303aa0e745be40858082000c209841f09e25f6c29987af0e3a009c02d84fb0b0e105c32593bd148e15fc7ce405b80821c7497c81fb2fb614cc013864d0e66154cabf978f001e00649de887880830104327864b019217342e786890ab61a3c47b833101ad0106001864f0c960324042805b03c601042e68689056e21a454683f88083016ca9d8085008210fc00182b70196016c0f1864f0c96009c32681c10ebe13849cd870727b61aa496282948197016c0f1864f0c9613440e0405baa4e1acc001864b0192021415b8b6110fa21a41a9805b09ae15aa064c003010a1ebc06588410191032e3d7815a810b1ebc065815b15f201fc04240e9827201e404b40d78ace06f42a740cb810a009c326829503ea21da064c2bb03ee0044014802106ce36ac5ae848102d1021601392ef010902c637080388157038c0864081810a009e35980b10d1e020401382b32c765e542c7402785660aec05883530102092c34980ab0006009c100825f04821c2c49f894101bd009e04080b109ce1c1c146864f0b8258ec6c492e306764ffc00d800f0a4a5f6c97c9343277a) (ReplayFast.packedGroup 6 0x13e453140038012000c02d80a3188a01bc03b81bf000231a4384890518b25e645c9802b0022007c0d78017127253f456493df0a9500ae622801f2f5a13c403784230fce1d443b08a63004b051c04040038006002453184f91889000e00480a315a60004634870900de298c10e805b00e6005c00f8c450f5e2414bcc8c59172600941a982cb12720024008801709fe000cb29402580e602643f397ad0845008e0b6817100563a2a00fcc4500ba028a004c00900b6007c081807314bd007e02d807701d1002601187af004a007c008800907ca0104019833708ce0a3437784c5068d0106008861100461c64019828f0ada07f408f818f024e0ab2011c7af00221504299811f0046126c3d7801f00120f9478d8d5d085653d2011c0110a66008c004402580b6010400f87af00fe3f047e18001004a015c2428fae80ff02cc2a2805f0b823d2a012c6bf0071007e008801f2fb22b3a00fc001007614bc00881af00121ebc52f8147003e14cc03f8c41004713f41f281b510f6047c9cd401f9e3e024417694231e6d0026011804100b61c6401280110012159c225803325d6007c23f8485022900963d78025004606d2028ca890065009601187af023e1c642b380110a66547c9cd85e480471ebc0208011004a014408180bd000200ec294852f18862b3ca188c3f0e961d1c3f984fd1d0a036c011407f800200ec2998541188611f45674051804a000401d801100b60144299854118862b3c34a84fd14be0e4c620402580b6009400440519f2a1a3c0aa8f4b00bd00960088051008211fc2428115005a50c401286952fb213f405c8393011501f630e87ee80a3016c020800100ae121400440418142014403f87af00fa021429980d700b6015403b8001008213e47dd852f0662032a028c07d010a50c406e805509fa01fc06b811300a101f602a807f0002010434a80d700b601dc38c807d00a20e4c06593dd014101f638c805500fe13e43d78001008214a406b805b00ee13f47dd803307ee154cbb683311f5a07ec06584810e66051c06e807d0c6e2a32044c09d0095016e5a1805b2fb22d2a032c0e12b25016e09c818700ca04e450f805b166a00045a78a9b153206440a382750ed21dac3ad874d1682020610e86cf014d016e01996091696016c54d8d751685016e0c3813900b601962428b4080b72d2450f8001169e1a545a082f90f5e13e41c98797168d014e4738032809f0c7c8d9801a80970c14193801a8047109c011402d8052013c0008111011a025c025805b00a600b4057819310a24d7a027c04f00a600b4246848f0aa60302027c08d012e014c016804b015e013c00b86b108ea341c2a586c080b7014c016804b015e14b4027405380a60664029802901f250c408b847f01dd014e07c80010222014c067804b015e023404b827907463ee2029c04f01f203140149431022e1874029804b015e023404b83a326c5014e07c80ef08fe00a49ef8116809f0004088404b818a5f6401440479aea089c0cf8855295e070c13f82db0df2011c37982ad00ca446c015816b0529011e07d802b0449008e01185370571006e00d8088807f263c25b86e88037020402997d9008e00fc027801b009602b4582404b80b6020401f870d009e014c0009431009628140ff8a3d0a5e4fe40c986f70d761f1c25b87d48097013c023803f00961c34056977b0f8e1d3c30381ef00b6006c0d88a94815b006c1df80010971020600d8b1480b7006c0008b20808f006c589403f830e006e00d8047007e012c027870d03d2534c0f9801b00522f2c27c8194807f0d9c014801b809e08841df80530002006c1b3871901921c3401f804b28624f745218a3d039e2814a318474807f03240278a37120a28ea00dc0530e32006c000805b28624f740f480ad0102032407886e5007d02b60278221077e0004025870d01da073c49f8617023e04142ad824b0f661aba02dc04f077e014c0cb818100ee1ebc056870d111e57ac02d8a3b2f0213c403d40ad809e00040408e8f01d5016e027807700021c3444795eb17d2016c55b404f80a602340278173015a05841b380cd2fb20afa056c35300a600040c1808d009e05cc0bf84f92d16031c10f80d30e1207a471181790d720332044c08d009d014e046808906a6014a044cb1d02ee02b40258009011203940278a3f0e1a01cc1eb84c100f503960568177009628fc1578b8911e60dcc5d54053809e014c51f4089947e09144ab804f00a705dc58e8e7500e601a2025c14d00a60234025804e80a7065c0a6817300021c6404680cd03064f740279431018e1b94029404b811212140008a3717962acc01d804b0dca2f42044c4850521012ea18978280170a3c00580b3102a002c08080b3063e0c9c09780170b5a22fcbb68719206e1cfc0fc85770f31002e00580e50166005c2d68127063e0c9c025809b2a3e00041fb80892fb2127c40880bb1dce12cc403400b81ca02cc00b9367001652e40e740e5802e02cc2df800107ee1c64092808908124f742024061830e0634242847f023900ee53a803b0336324c210803b8276068401d837117ae324c38c80f500aa041c624888f0f8e1db407284f126861ff457185a70a4e079c0f694aa8077324c38c80f500aa041c624888f0f8e1d3c10e813b0e9632043d78b5b0f7e4cec3e187ad01ca13c460781630076)) (q (ReplayFast.packedGroup 6 0x205417296e7005e10ac42e400985aa009401387af005a0abc0018327000222fc33d90370dc6005c004805700560132004c2af025e007c00488fc805b01440128327000e0bb4046811f00020b940168b2700761a6ca118058805b009c13f800100061ebc015803900be294c1b3835b074600b40498a07090a011c021835900c1014616a8025064e001c01387af011a000c000805100ae09ac01582130276096429791de80af00e4444805e80a319ec371868b064e001c38881cd00b60a54154828880831ebc7cb826722f500fe3d78ba6806f050404d40338046560a012c08d00ae061c001821f00ba1c6401b8025035e019401993d527ba061c5a888c7119600fa019c00300ca0e8400d839700ba0094000803300a22cda019c003006e061c3868057090a00cc0204067808e009a019c0330f5e015c001835d00ca0e8400d802500022ca4769952716fe166c06a819c80cb00040198b64808301d427c807a80670094bec805c804b00dc0018001030e00cc01284b9153209fc031806514a6565c0204065804a000425c8a99006609fc031803700ae000c0c383a3152e0d741c695971541009601b80570006087c000818727aa019c012889f11362a7401fc485007d009602b80010006017401b806500ce061c10f93d500660094242818d2862004c5aa40258f8e1d3c3e1875b000601aca1892eb084e11d40128b5480d71f1441b87c70e9e1f0c3ad8187004a01f45a94067830e087c9ea87c70e9e1f0c3ad8aa716b61214012406580022d940018057043e019408c818727aa1f1c3b6803300ce051c4c78d0f16be582459c40678002241a032c00300ca0e8c08c406580022d9201bc05d006e5f640b440378066015c0018001017e053c10f81b10026064401b960902410176000805700ba2de40018aa327f21f1c3b683a300ca006c73a814501062dcc03380910479019e3e187a9004635b4160831880cb2de40018aa327f21f1c3b683a311a6034410f8065165e058c03380232b063fcc5b98d0708ea263c2aa9433016e04fc07180e70f21019e5bc93f90f8e03440c386971676257c09a827101ce009c8638b6a80cb2de40018aa300ca0a7459d40658046018e16a859b04060e2202ecb61002e000402e866d01b6008c14a4061802e0a5202ec12300ae00040018187043e4f540d78b7901a2235c469803f16ad008e13f80268013008c1a2800904d1016e1508327000e073202bca2b011a061c0008a2f0e1200b400182210052015cbbd97d91406016c0098a2880b7061c0008a2f0e1200b4299943113ee289202bc003000228bc1d1816680a3011c019404d8f5e29c406f8b5700e60d9c02f40458ce21eda01fc7c70e9e1f0c3ad822109f2020413d817b02860524086810901560192018c2270a825e4c440402f80663f9c028401f8aba239a009d3f90f8e1ef43b683a30a5e1a5401f81f0801700bc00f800b2a3e53f4018801b002605bc0f24013806202cc2d78027023e5e5496b80130f960ba2018c08d0b5e00c200fc08d0b5e00bc00f8031af2a0dc408f80b3052a00cc13f8bf525ad007e000803b005e02cc00f808d02aa547ca7e83e5003605bc00183a1007200140068c971b4a05f418a85a510c64302017d51f0095007e005951f29fa007c000803b009602cc49c401f80aa0234a8f804b06a605bc001801f01e6565c5a994b9004d007ea8f800b011a012c1a9802f00aa000c3868073003e0dc41118163014a037c0fb9781028e0962017d51f011a012c001816f06a60154013802d2b2e52e4535401f9232006a005d51f0d1e012a004c2630065001e003868f00020234019811f0012152c0358017008a013c765812f1012415a004c68b011a00cc3478007002e01140eb81a7151613fc0ba8008800f1a3c02b808d006652e42b18565008a00c400f8b270cf6002c3718006801713f4018808d003e047c9c880030ac6013402b803329720b846c9802f001636aa00fc031003d002e000803b020a21e4308800b024e063409481590746385a018c563009a015c04680332972000c27e800105c2011465d8105023e4e4402d8d9300ba14cc2248031005e118a018c10500661844147800b024e00c4030815902360e8c503405d80ae023401994b909fa0004054854e80b713f402b811f2722023401994b905c215040b280ba809b011402688732a764f74b7c400782a2054c2a0853703ae09a400384410502076200fc0010076015c0468033297213c400182e100be007c02e8258803f01541d1968b003e4762022c06300ae1a3c033809100c613fc26f8a8b09ae005c02281d72a3e255c02d85c705a611cc09784631b52151a02dc1d7002e006c03780c3164a163402d814080df006c037847301fa0bba037c01708c637cc0a083550aea4762033c09100c6019c27f84d72a3e006c3478017035200a40a089571fda0d8c628406780ae018e04880632f2a54ec43694b5025a04ac67a85411aed018e34780630f5e006c092811f12ae00cc0338e39025e56d4061827f039a157414a4067808a049401d869b12ae2372031c1d70036047c347808d098e00cc09287ca80bb15040fb405b87765a7a02bc4fd29ea10ac0338063044e2ab442b4041a18e2db2015c07700f200b200fc2cf0059004613f80fe8013089414a8327009e0a9413f81d31259000e0048c450006) (q (ReplayFast.packedGroup 5 0x340038069005a0e5c1d1825900aa295c0398132800f001400683f70002002c01d8003004a2c9c07b8367206e29b40038055009e295c0228a6e800f00940018367007600147c88a0d0a5e005c003804a801b002c00180050099002e005802500060014015806906ce1ebc01c8001001a0154121867b008e010c00d8028801b000c1e0802506ce0d6c0008a5d004600cc02b8a4d14a6004c503400b804a000c002802b00d20d9c3d78199001d0016344808d001637540028011001a0054024805113c60082006c011000a02cc046800b1baa1a3c0298295026e32ac54284f2801702cc012808d02ba047c347800b00020014008800d002a0a5401e802f0046156c865803f003e00dc0a0825b006900463478331001b0014347800b001a0124b588040801b001409e80b30002009404680030d1e0a54011800d030a0042006c01d001a12fc00c40058d1e002c002402185da0082008c011004d007e00f8026803700c400d405780c6006a02ac067003501461768086809f042c00d4005800a023a023c6e3004d010e388801a80830014562403f800a58fa01ec2a5004d00be1408026805b0014873401d800a442200cc0052205005e0029104801b0014006400f800a3cc2004c00306c20092002c005016600b2002c02d0d1e002400d8005001e0c9400a801700360014192804902ad003e0058009003600941a98017000a1ebc14a8db9012a0dd40008325027a003c00c80030052057ca11801d09f21fd200cc0050f5e2fb4020803d1d49003e3d7803f22d612fc4314009804a005c00287af05da00bc0dc82950bd60024058826709460a84abb85c10bfe014c08792e3001e00641e786f30ea500be0028cf2802f0014027801701b2036c14680b5000a0d4c01782ed00020dd413c80032f2a011c02a942300765c043e3876d064a04f402883a304b2010a028c7af007248bc12c83c9038d011ebca80050f5e007434783252d621792021c0050f5e3d747cb8f5505f63e62017c017003600143068894802f005c016c005009d005e3d78295002e00b417680952846002c000803b004a00fc0388040805b005c00287af0036002c046800914b602c402996ff04ce128a00bc2950002005c0ad827f054a0a04005811f0ab6007c86540118022077c1eb8a5c803f4f7c4a740178036005c00ec02b0049005e00287af0161002600283110039001600580250012001400b80270012049447382a7009604bc04f92b8800b0024092801b003e001409b95cd052900163d7830f000a0c54431401f8f5e1c8c188806c802f1004093400980120c6c01280890d1e00260048027005a0abc1938675117e) (ReplayFast.packedGroup 1 0x2340038025000a000c00480690056000401683a10075001e0468001004a0014001800b0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34408 : (runProg 6 (evenMask 217) (s34408,get4 s34408 0) p34408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h48 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h122 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,Z6977,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4902,(R Z7660 u104 104),(R u79 Z746 79)⟩,⟨Z1809,(R Z5599 u38 38),Z1809,Z1809⟩,⟨Z2782,Z6330,Z2782,Z2782⟩⟩,⟨⟨Z165,(R Z4062 u76 76),(R Z7123 u94 94),Z165⟩,⟨(R u86 Z1052 86),(R (R Z5028 u38 38) u76 76),(R Z7780 u104 104),(R u86 Z1052 86)⟩,⟨Z2037,(R Z5767 u100 100),Z2037,Z2037⟩,⟨(R u127 Z3061 127),(R Z6574 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4432 u100 100),(R (R Z7242 u82 82) u94 94),Z349⟩,⟨Z1298,Z5191,Z1298,Z1298⟩,⟨Z2295,(R Z6003 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R Z6724 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z585,(R Z4750 u76 76),Z7371,Z585⟩,⟨Z1490,Z5420,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6147,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,(R Z6833 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7022,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4927 u76 76) u84 84) u100 100),(R Z7684 u122 122),(R u15 Z766 15)⟩,⟨(R Z1842 u52 52),(R Z5659 u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 Z2821 63),Z6455,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R Z7153 u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),(R Z5065 u84 84),(R Z7828 u104 104),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),(R Z5802 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),Z6616,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4534,(R Z7267 u82 82),(R u1 Z415 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5234 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2344,Z6032,Z2344,Z2344⟩,⟨Z3317,Z6746,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4779 u84 84),(R Z7446 u104 104),(R u79 Z648 79)⟩,⟨Z1513,(R Z5499 u48 48),Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R Z6188 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3543,(R Z6855 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7057 u94 94),(R u1 Z45 1)⟩,⟨(R Z885 u22 22),(R Z4976 u76 76),(R Z7718 u94 94),(R Z885 u22 22)⟩,⟨Z1918,(R Z5711 u100 100),Z1918,Z1918⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6512 u94 94),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4210 u84 84),(R Z7180 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R Z5118 u38 38),Z1235,Z1235⟩,⟨(R u42 Z2151 42),Z5836,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3196,(R (R Z6652 u104 104) u122 122),Z3196,Z3196⟩⟩,⟨⟨Z462,(R Z4586 u100 100),(R Z7300 u104 104),Z462⟩,⟨Z1375,(R (R Z5258 u84 84) u100 100),Z1375,Z1375⟩,⟨Z2389,Z6079,Z2389,Z2389⟩,⟨Z3376,(R Z6768 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z693,(R Z4839 u100 100),(R Z7584 u94 94),Z693⟩,⟨Z1618,Z5536,Z1618,Z1618⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6215 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3615,Z6879,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3959 u48 48),(R Z7106 u122 122),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R (R Z5003 u38 38) u76 76),(R Z7752 u104 104),(R Z967 u84 84)⟩,⟨(R Z1972 u104 104),Z5740,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2955 113),Z6546,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4322,(R Z7222 u82 82),(R u15 Z302 15)⟩,⟨Z1274,(R Z5154 u100 100),Z1274,Z1274⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R Z6687 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,Z4706,(R Z7342 u122 122),Z512⟩,⟨Z1405,(R (R (R Z5281 u38 38) u48 48) u84 84),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6112,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,Z6813,Z3439,Z3439⟩⟩,⟨⟨(R Z722 u94 94),(R Z4868 u38 38),(R Z7641 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5556 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z6256,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3652,(R Z6911 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z6988 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4909 u76 76),(R Z7668 u104 104),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R Z5611 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2793,(R Z6348 u122 122),Z2793,Z2793⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4080 u76 76),Z7128,(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1059 86),(R Z5042 u76 76),(R Z7790 u122 122),(R u86 Z1059 86)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5778 u100 100),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6583,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4466,(R (R (R Z7247 u82 82) u94 94) u122 122),(R Z376 u24 24)⟩,⟨Z1302,(R Z5214 u84 84),Z1302,Z1302⟩,⟨Z2321,Z6008,Z2321,Z2321⟩,⟨(R u63 Z3266 63),(R Z6731 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z589,Z4757,(R Z7381 u104 104),Z589⟩,⟨(R Z1494 u94 94),(R Z5427 u48 48),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z6155,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R (R Z6838 u94 94) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7037 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),(R (R Z4932 u76 76) u84 84),(R Z7691 u94 94),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R Z5669 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6467 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4148,Z7158,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R Z5093 u38 38),Z7835,(R u88 Z1162 88)⟩,⟨(R u42 Z2139 42),(R (R Z5807 u38 38) u48 48),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3164 127),(R Z6628 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,Z4542,(R (R Z7276 u82 82) u104 104),Z429⟩,⟨Z1341,(R (R Z5238 u38 38) u84 84),Z1341,Z1341⟩,⟨(R u42 Z2354 42),Z6050,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3321,(R Z6752 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),Z4799,(R Z7460 u122 122),(R u79 Z659 79)⟩,⟨(R Z1522 u22 22),(R Z5512 u38 38),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2550 49),(R Z6195 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3566,(R Z6862 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7063,(R u65 Z66 65)⟩,⟨(R Z889 u22 22),(R (R Z4981 u76 76) u100 100),(R Z7728 u94 94),(R Z889 u22 22)⟩,⟨Z1923,(R Z5716 u100 100),Z1923,Z1923⟩,⟨(R u116 Z2886 116),(R Z6526 u94 94),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4218 u38 38) u84 84),(R Z7186 u82 82),(R u86 Z283 86)⟩,⟨Z1248,(R Z5134 u48 48),Z1248,Z1248⟩,⟨(R u42 Z2155 42),(R Z5857 u48 48),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3201,Z6659,Z3201,Z3201⟩⟩,⟨⟨(R u42 Z474 42),(R Z4618 u38 38),(R Z7306 u122 122),(R u42 Z474 42)⟩,⟨Z1388,(R Z5263 u84 84),Z1388,Z1388⟩,⟨(R Z2396 u106 106),Z6087,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3393,Z6774,Z3393,Z3393⟩⟩,⟨⟨Z697,(R Z4850 u38 38),(R Z7604 u122 122),Z697⟩,⟨Z1629,Z5541,Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z6220 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z6885,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u84 84),Z7110,(R u65 Z130 65)⟩,⟨Z978,(R (R (R Z5012 u38 38) u76 76) u100 100),Z7757,Z978⟩,⟨Z1977,(R Z5749 u48 48),Z1977,Z1977⟩,⟨(R u42 Z2982 42),Z6552,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4334 u38 38),(R Z7228 u82 82),(R u15 Z314 15)⟩,⟨Z1286,(R Z5160 u38 38),Z1286,Z1286⟩,⟨Z2237,(R Z5963 u82 82),Z2237,Z2237⟩,⟨(R u63 Z3244 63),(R Z6698 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4726,(R (R Z7346 u94 94) u104 104),(R u15 Z525 15)⟩,⟨(R Z1416 u60 60),(R Z5287 u84 84),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R Z2502 u104 104),(R Z6126 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3454,Z6820,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z728 15),(R Z4873 u38 38),(R Z7645 u104 104),(R u15 Z728 15)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5565,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),Z6270,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z6920,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7000 u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R Z4917 u48 48) u76 76),Z7673,(R u79 Z755 79)⟩,⟨Z1822,(R Z5617 u38 38),Z1822,Z1822⟩,⟨(R u86 Z2798 86),Z6412,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4098 u76 76),Z7133,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1112 86),(R (R Z5051 u48 48) u76 76),(R (R Z7802 u104 104) u122 122),(R u86 Z1112 86)⟩,⟨Z2096,(R (R Z5783 u48 48) u100 100),Z2096,Z2096⟩,⟨(R u124 (R Z3120 u122 122) 124),Z6595,(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4498 u48 48),(R Z7252 u82 82),(R u88 Z382 88)⟩,⟨Z1306,(R Z5224 u84 84),Z1306,Z1306⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨(R u127 Z3292 127),(R Z6737 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4765,Z7393,(R u15 Z621 15)⟩,⟨Z1499,(R Z5455 u38 38),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6166 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3521,Z6842,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R Z7043 u82 82),(R u1 Z37 1)⟩,⟨Z811,(R (R Z4957 u38 38) u76 76),(R (R Z7696 u94 94) u122 122),Z811⟩,⟨Z1897,(R (R Z5676 u38 38) u48 48),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z6491 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,(R Z7166 u122 122),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5104,(R Z7845 u122 122),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2143 42),(R Z5815 u38 38),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3177,(R Z6636 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4553 u38 38) u100 100),(R Z7283 u82 82),(R u65 Z441 65)⟩,⟨Z1350,(R Z5244 u84 84),Z1350,Z1350⟩,⟨(R (R Z2372 u38 38) u48 48),Z6063,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3351,(R (R Z6757 u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z676,Z4818,Z7479,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5521,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6202 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3585,(R Z6867 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7071 u94 94),Z88⟩,⟨Z935,(R Z4988 u76 76),Z7735,Z935⟩,⟨Z1958,(R (R Z5721 u38 38) u48 48),Z1958,Z1958⟩,⟨Z2912,Z6536,Z2912,Z2912⟩⟩,⟨⟨Z288,(R Z4234 u84 84),(R (R Z7195 u82 82) u104 104),Z288⟩,⟨Z1259,(R Z5139 u38 38),Z1259,Z1259⟩,⟨Z2209,(R Z5870 u48 48),Z2209,Z2209⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6671 u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z491,Z4640,Z7330,Z491⟩,⟨Z1393,(R (R (R Z5268 u38 38) u84 84) u100 100),Z1393,Z1393⟩,⟨(R Z2400 u106 106),(R Z6098 u122 122),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3399,Z6781,Z3399,Z3399⟩⟩,⟨⟨Z708,(R Z4855 u48 48),(R Z7626 u122 122),Z708⟩,⟨(R u88 Z1650 88),(R Z5546 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R (R Z6231 u82 82) u122 122),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,⟨Z3635,(R Z6894 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z147,Z4006,Z7114,Z147⟩,⟨Z1023,(R (R (R Z5017 u48 48) u76 76) u100 100),(R Z7762 u122 122),Z1023⟩,⟨Z2015,(R (R Z5756 u38 38) u100 100),Z2015,Z2015⟩,⟨(R u63 Z3036 63),Z6562,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4358,(R Z7232 u82 82),(R u79 Z331 79)⟩,⟨Z1290,Z5166,Z1290,Z1290⟩,⟨Z2242,(R Z5986 u94 94),Z2242,Z2242⟩,⟨(R u127 Z3250 127),(R Z6711 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4740 u76 76),(R (R Z7352 u94 94) u122 122),(R u79 Z555 79)⟩,⟨(R u124 Z1424 124),(R (R Z5299 u48 48) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2509 49),Z6132,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z6824,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z734 15),Z4882,Z7650,(R u15 Z734 15)⟩,⟨Z1765,(R Z5577 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6290 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,(R Z6925 u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7017 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z4923 u76 76) u84 84),Z7678,(R u15 Z760 15)⟩,⟨Z1829,(R Z5643 u48 48),Z1829,Z1829⟩,⟨(R u63 Z2808 63),(R Z6446 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4118 u76 76),Z7140,(R u1 Z201 1)⟩,⟨Z1141,(R Z5061 u84 84),(R (R Z7822 u104 104) u122 122),Z1141⟩,⟨Z2125,(R Z5791 u38 38),Z2125,Z2125⟩,⟨(R u63 Z3137 63),(R Z6603 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4520 u38 38),(R Z7260 u82 82),(R u88 Z396 88)⟩,⟨Z1311,(R Z5229 u84 84),Z1311,Z1311⟩,⟨Z2340,(R Z6027 u122 122),Z2340,Z2340⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6741 u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z643,(R Z4773 u84 84),Z7424,Z643⟩,⟨Z1506,(R Z5470 u100 100),Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R Z6174 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,(R Z6847 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7048 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4970 u38 38) u76 76),(R (R Z7713 u94 94) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,(R Z5704 u48 48),Z1905,Z1905⟩,⟨Z2855,(R Z6496 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z268 u22 22),(R Z4194 u84 84),(R Z7175 u82 82),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5111 u48 48),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2147 42),Z5827,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3190,(R Z6646 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4574 u48 48) u100 100),Z7295,(R u65 Z450 65)⟩,⟨Z1366,(R (R Z5249 u38 38) u84 84),Z1366,Z1366⟩,⟨Z2382,Z6070,Z2382,Z2382⟩,⟨Z3359,(R Z6762 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z689,Z4823,(R Z7577 u122 122),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5531,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2619 u52 52),(R Z6210 u82 82),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3601,(R Z6873 u122 122),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R Z7096 u94 94),(R u65 Z115 65)⟩,⟨Z961,(R (R Z4993 u38 38) u76 76),Z7743,Z961⟩,⟨Z1968,(R Z5728 u48 48),Z1968,Z1968⟩,⟨(R u49 Z2930 49),(R Z6541 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4244 u84 84),(R (R Z7216 u82 82) u94 94),(R u86 Z292 86)⟩,⟨Z1265,(R (R Z5148 u38 38) u100 100),Z1265,Z1265⟩,⟨Z2218,Z5935,Z2218,Z2218⟩,⟨(R (R Z3229 u94 94) u122 122),Z6682,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4684,(R Z7336 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1397,(R (R Z5274 u84 84) u100 100),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3433,Z6806,Z3433,Z3433⟩⟩,⟨⟨(R Z718 u94 94),(R Z4863 u100 100),(R (R Z7636 u94 94) u104 104),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5551 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6246,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z6905 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z161,Z4040,(R Z7119 u94 94),Z161⟩,⟨(R Z1045 u22 22),(R (R Z5023 u38 38) u76 76),Z7770,(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5762 u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6567 u122 122),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4418,(R (R Z7238 u82 82) u94 94),(R u79 Z341 79)⟩,⟨Z1294,(R Z5179 u48 48),Z1294,Z1294⟩,⟨(R u42 Z2257 42),Z5995,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3254 127),Z6719,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,(R Z4745 u76 76),Z7358,Z567⟩,⟨Z1447,(R (R Z5309 u48 48) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,(R Z6829 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),Z4895,Z7655,(R u79 Z742 79)⟩,⟨Z1788,(R Z5583 u48 48),Z1788,Z1788⟩,⟨(R (R Z2776 u22 22) u38 38),Z6311,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3686,(R Z6970 u122 122),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z6978,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R Z4904 u76 76) u84 84),Z7662,(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R Z5604 u48 48),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2788 86),Z6336,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z166,(R Z4070 u76 76),(R Z7124 u94 94),Z166⟩,⟨(R u86 Z1053 86),(R Z5030 u76 76),(R (R Z7781 u104 104) u122 122),(R u86 Z1053 86)⟩,⟨Z2040,(R Z5774 u100 100),Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R Z6575 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4450,(R (R Z7243 u82 82) u94 94),Z353⟩,⟨Z1299,(R Z5208 u84 84),Z1299,Z1299⟩,⟨Z2300,(R Z6004 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z6726,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,(R Z4751 u84 84),Z7375,Z586⟩,⟨Z1491,(R Z5421 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6148,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,(R Z6834 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7026 u122 122),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z7687 u122 122),(R u79 Z786 79)⟩,⟨(R Z1843 u52 52),Z5660,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u63 Z2824 63),Z6456,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4138,(R Z7154 u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),(R (R Z5069 u48 48) u84 84),(R (R Z7829 u104 104) u122 122),(R u88 Z1158 88)⟩,⟨Z2135,(R (R Z5803 u38 38) u48 48),Z2135,Z2135⟩,⟨(R u127 Z3154 127),Z6622,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4536,(R (R Z7272 u82 82) u104 104),(R u1 Z423 1)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5235 u84 84),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2345,(R Z6034 u82 82),Z2345,Z2345⟩,⟨Z3318,(R Z6747 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4780 u48 48) u84 84),Z7448,(R u79 Z656 79)⟩,⟨Z1516,Z5509,Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R Z6856 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,Z7058,(R u65 Z62 65)⟩,⟨(R Z886 u22 22),(R Z4978 u76 76),(R (R Z7722 u94 94) u122 122),(R Z886 u22 22)⟩,⟨Z1919,(R Z5712 u100 100),Z1919,Z1919⟩,⟨(R Z2883 u24 24),(R Z6514 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4212 u84 84),(R (R Z7181 u82 82) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1236,Z5127,Z1236,Z1236⟩,⟨(R u42 Z2152 42),(R Z5853 u48 48),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3197,Z6654,Z3197,Z3197⟩⟩,⟨⟨(R u42 Z463 42),(R Z4598 u38 38),Z7301,(R u42 Z463 42)⟩,⟨Z1376,(R (R Z5259 u38 38) u84 84),Z1376,Z1376⟩,⟨Z2390,Z6080,Z2390,Z2390⟩,⟨Z3378,Z6769,Z3378,Z3378⟩⟩,⟨⟨Z694,(R Z4845 u48 48),(R (R Z7587 u94 94) u122 122),Z694⟩,⟨Z1619,Z5537,Z1619,Z1619⟩,⟨(R u113 Z2632 113),(R Z6216 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,(R Z6880 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u76 76),(R Z7107 u94 94),(R u65 Z127 65)⟩,⟨Z969,(R (R Z5008 u48 48) u76 76),(R (R Z7753 u104 104) u122 122),Z969⟩,⟨(R Z1973 u104 104),(R Z5743 u48 48),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2956 113),Z6547,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4326,(R Z7223 u82 82),(R u15 Z305 15)⟩,⟨Z1282,(R Z5156 u100 100),Z1282,Z1282⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨(R u63 Z3237 63),(R Z6688 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4710 u48 48),(R Z7343 u94 94),(R u15 Z518 15)⟩,⟨Z1406,(R (R Z5282 u38 38) u84 84),Z1406,Z1406⟩,⟨Z2492,Z6118,Z2492,Z2492⟩,⟨Z3446,(R Z6817 u122 122),Z3446,Z3446⟩⟩,⟨⟨(R Z723 u94 94),(R Z4870 u38 38),(R (R Z7642 u94 94) u122 122),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5558 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),Z6258,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3654,(R (R Z6916 u82 82) u122 122),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z6994 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4910 u76 76),(R Z7669 u104 104),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5613 u48 48) u100 100),Z1817,Z1817⟩,⟨(R u86 Z2794 86),(R Z6408 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4084 u76 76) u100 100),(R Z7130 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,(R (R Z5043 u48 48) u76 76),(R Z7798 u104 104),Z1075⟩,⟨(R Z2053 u38 38),(R (R Z5779 u48 48) u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6584,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4470,(R Z7248 u82 82),(R Z377 u24 24)⟩,⟨Z1303,(R (R Z5218 u48 48) u84 84),Z1303,Z1303⟩,⟨Z2326,Z6011,Z2326,Z2326⟩,⟨(R u63 Z3268 63),Z6732,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z590,(R Z4758 u100 100),(R (R Z7382 u104 104) u122 122),Z590⟩,⟨(R Z1495 u94 94),Z5430,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),Z6156,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3508,Z6839,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R Z7040 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4933 u48 48) u76 76) u84 84),(R Z7692 u94 94),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R Z5671 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),Z6471,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4153 u38 38),Z7159,(R u65 Z233 65)⟩,⟨Z1167,Z5094,(R Z7836 u122 122),Z1167⟩,⟨(R u42 Z2140 42),(R Z5808 u38 38),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3165 127),(R Z6630 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4544,(R (R (R Z7277 u82 82) u104 104) u122 122),(R u65 Z434 65)⟩,⟨Z1343,(R Z5239 u84 84),Z1343,Z1343⟩,⟨(R u42 Z2355 42),Z6054,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3322,(R (R Z6753 u82 82) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z660 79),Z4815,(R Z7469 u104 104),(R u79 Z660 79)⟩,⟨(R Z1525 u22 22),(R Z5517 u48 48),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2551 49),(R Z6196 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R Z6863 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7066,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4982 u38 38) u76 76),(R (R Z7729 u94 94) u122 122),Z917⟩,⟨Z1955,(R Z5717 u38 38),Z1955,Z1955⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z6530 u94 94) u122 122),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z284,(R (R Z4219 u38 38) u84 84),(R (R Z7187 u82 82) u122 122),Z284⟩,⟨Z1254,Z5135,Z1254,Z1254⟩,⟨(R u42 Z2156 42),(R Z5859 u48 48),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3211,Z6660,Z3211,Z3211⟩⟩,⟨⟨(R u42 Z475 42),Z4626,(R Z7321 u94 94),(R u42 Z475 42)⟩,⟨Z1389,(R (R Z5264 u48 48) u84 84),Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6088,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3394,Z6775,Z3394,Z3394⟩⟩,⟨⟨Z702,Z4851,(R Z7611 u122 122),Z702⟩,⟨(R Z1630 u24 24),(R (R Z5542 u38 38) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6226 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,Z6889,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3990,(R Z7111 u104 104),Z139⟩,⟨Z984,(R (R Z5013 u76 76) u100 100),(R Z7758 u122 122),Z984⟩,⟨Z1978,Z5751,Z1978,Z1978⟩,⟨(R u42 Z2984 42),Z6554,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z317 15),Z4338,(R Z7229 u82 82),(R u15 Z317 15)⟩,⟨Z1287,(R (R Z5161 u38 38) u48 48),Z1287,Z1287⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨(R u63 Z3247 63),(R Z6699 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R Z7348 u94 94),(R u15 Z531 15)⟩,⟨(R Z1418 u60 60),(R (R Z5288 u48 48) u84 84),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2503,(R Z6127 u94 94),Z2503,Z2503⟩,⟨Z3455,Z6821,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),Z4877,Z7646,(R u15 Z730 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5572,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2739 113),Z6278,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,(R Z6921 u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7002 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4918 u76 76),Z7674,(R u79 Z757 79)⟩,⟨Z1823,(R (R Z5621 u38 38) u48 48),Z1823,Z1823⟩,⟨(R u86 Z2799 86),(R Z6423 u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z194,(R Z4100 u76 76),(R Z7136 u122 122),Z194⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5053 u48 48) u76 76),(R Z7818 u104 104),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2109,(R (R Z5785 u48 48) u100 100),Z2109,Z2109⟩,⟨Z3124,(R Z6599 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z385 88),Z4510,(R Z7255 u82 82),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5225 u84 84) u100 100),Z1307,Z1307⟩,⟨Z2330,Z6022,Z2330,Z2330⟩,⟨(R u127 Z3293 127),Z6738,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4767,(R Z7394 u122 122),(R u15 Z622 15)⟩,⟨Z1501,(R Z5460 u48 48),Z1501,Z1501⟩,⟨(R u113 Z2534 113),(R Z6167 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3522,Z6843,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R Z7044 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4966 u76 76),(R (R Z7698 u94 94) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,(R Z5677 u38 38),Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R Z6492 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z4170,(R Z7169 u122 122),Z244⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5105 u100 100),(R Z7848 u122 122),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2144 42),Z5823,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3182,(R Z6638 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4560 u100 100),(R (R Z7286 u82 82) u122 122),(R u65 Z446 65)⟩,⟨Z1355,(R Z5246 u84 84),Z1355,Z1355⟩,⟨Z2376,Z6064,Z2376,Z2376⟩,⟨Z3352,(R Z6758 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z683,Z4820,(R Z7567 u94 94),Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5522 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6203 u82 82),Z2594,Z2594⟩,⟨Z3589,(R (R Z6868 u104 104) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,Z7073,(R u1 Z91 1)⟩,⟨Z940,(R Z4990 u76 76),Z7736,Z940⟩,⟨Z1959,(R Z5722 u38 38),Z1959,Z1959⟩,⟨(R u49 Z2920 49),Z6538,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4237 u48 48) u84 84),(R Z7197 u82 82),(R u86 Z289 86)⟩,⟨Z1260,(R Z5144 u48 48),Z1260,Z1260⟩,⟨Z2212,Z5883,Z2212,Z2212⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6672 u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z502,Z4646,(R Z7331 u122 122),Z502⟩,⟨Z1394,(R (R Z5269 u84 84) u100 100),Z1394,Z1394⟩,⟨Z2401,(R Z6099 u122 122),Z2401,Z2401⟩,⟨Z3405,(R Z6782 u94 94),Z3405,Z3405⟩⟩,⟨⟨Z710,Z4856,(R Z7629 u122 122),Z710⟩,⟨(R Z1655 u94 94),(R (R Z5547 u48 48) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R (R Z6232 u82 82) u122 122),Z2700,Z2700⟩,⟨Z3639,Z6895,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z4008,Z7116,Z158⟩,⟨Z1037,(R (R Z5018 u76 76) u100 100),(R Z7765 u122 122),Z1037⟩,⟨Z2016,(R (R (R Z5757 u38 38) u48 48) u100 100),Z2016,Z2016⟩,⟨(R u63 Z3037 63),Z6563,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4366,(R Z7233 u82 82),(R u79 Z334 79)⟩,⟨Z1291,Z5167,Z1291,Z1291⟩,⟨(R u42 Z2244 42),Z5990,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3251 127),(R Z6712 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4741 u76 76) u100 100),(R Z7355 u104 104),(R u79 Z556 79)⟩,⟨(R u124 Z1427 124),(R (R Z5303 u48 48) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2510 49),Z6135,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z6825,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),Z4889,(R Z7651 u122 122),(R u15 Z735 15)⟩,⟨Z1770,Z5578,Z1770,Z1770⟩,⟨Z2750,(R Z6291 u122 122),Z2750,Z2750⟩,⟨Z3680,Z6928,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7018 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R (R Z4924 u76 76) u84 84),Z7680,(R u15 Z761 15)⟩,⟨Z1831,(R Z5647 u48 48),Z1831,Z1831⟩,⟨(R u63 Z2811 63),(R Z6448 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4121 u84 84),(R Z7144 u122 122),(R u1 Z206 1)⟩,⟨Z1142,(R Z5062 u84 84),(R Z7823 u104 104),Z1142⟩,⟨(R Z2130 u106 106),(R (R Z5792 u38 38) u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),Z6610,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4522,(R (R Z7264 u82 82) u122 122),(R Z401 u104 104)⟩,⟨Z1317,(R Z5230 u84 84),Z1317,Z1317⟩,⟨Z2341,(R Z6028 u122 122),Z2341,Z2341⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6742,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4774 u84 84) u100 100),(R Z7427 u104 104),(R u79 Z645 79)⟩,⟨Z1507,(R Z5472 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2538 113),(R Z6182 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,(R Z6849 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R Z7049 u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4971 u76 76),(R (R Z7714 u94 94) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,Z5706,Z1906,Z1906⟩,⟨Z2859,(R (R Z6506 u94 94) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),(R Z4196 u84 84),(R Z7176 u82 82),(R Z269 u38 38)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5112,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2148 42),(R Z5828 u48 48),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3192,(R Z6647 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4576 u48 48) u100 100),(R Z7296 u94 94),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5254 u48 48) u84 84),Z1369,Z1369⟩,⟨Z2383,(R Z6074 u104 104),Z2383,Z2383⟩,⟨Z3372,(R (R Z6763 u82 82) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z690,Z4825,(R Z7578 u94 94),Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5532 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6211 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3602,Z6874,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,Z7097,(R u65 Z116 65)⟩,⟨(R Z964 u84 84),(R (R Z4998 u48 48) u76 76),(R Z7748 u104 104),(R Z964 u84 84)⟩,⟨Z1969,Z5729,Z1969,Z1969⟩,⟨(R u49 Z2932 49),(R Z6542 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4250 u84 84),(R Z7217 u82 82),(R u86 Z293 86)⟩,⟨Z1267,(R Z5149 u100 100),Z1267,Z1267⟩,⟨Z2219,Z5938,Z2219,Z2219⟩,⟨(R u63 Z3232 63),Z6683,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4690,Z7337,(R (R Z509 u76 76) u106 106)⟩,⟨Z1399,(R (R Z5276 u84 84) u100 100),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,(R Z6807 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z719,(R (R Z4864 u48 48) u100 100),(R Z7637 u94 94),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5553 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),(R Z6250 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3647,(R (R Z6906 u82 82) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,Z4046,(R Z7120 u94 94),Z162⟩,⟨(R Z1046 u22 22),(R (R Z5024 u38 38) u76 76),(R Z7776 u104 104),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5763 u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6568 u122 122),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4419,(R (R Z7239 u82 82) u94 94),(R u79 Z343 79)⟩,⟨Z1295,(R Z5183 u48 48),Z1295,Z1295⟩,⟨(R (R Z2267 u48 48) u60 60),Z5998,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u127 Z3255 127),(R Z6720 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z579,(R Z4746 u76 76),Z7360,Z579⟩,⟨Z1452,(R Z5311 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2517 49),(R Z6142 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3467,(R Z6830 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),Z4897,Z7656,(R u79 Z743 79)⟩,⟨Z1789,Z5585,Z1789,Z1789⟩,⟨(R (R Z2777 u22 22) u38 38),Z6312,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3689,(R Z6971 u94 94),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,Z6980,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4907 u76 76),Z7665,(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5607,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2789 86),Z6343,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z167,(R Z4072 u76 76),(R Z7126 u94 94),Z167⟩,⟨(R u86 Z1057 86),(R Z5031 u76 76),Z7782,(R u86 Z1057 86)⟩,⟨Z2049,(R (R Z5775 u48 48) u100 100),Z2049,Z2049⟩,⟨(R u127 Z3063 127),(R Z6576 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,(R Z4454 u48 48),(R (R Z7244 u82 82) u94 94),Z366⟩,⟨Z1300,(R Z5211 u84 84),Z1300,Z1300⟩,⟨Z2318,Z6006,Z2318,Z2318⟩,⟨(R u127 Z3261 127),Z6727,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z587,Z4754,(R Z7378 u104 104),Z587⟩,⟨Z1492,(R Z5422 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6150,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R Z6835 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,Z7027,(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R (R Z4929 u76 76) u84 84),(R Z7688 u94 94),(R u79 Z787 79)⟩,⟨(R Z1844 u52 52),Z5662,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 Z2826 63),Z6458,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R Z7156 u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),(R Z5070 u84 84),(R (R Z7832 u104 104) u122 122),(R u88 Z1159 88)⟩,⟨(R u42 Z2137 42),(R Z5804 u38 38),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4538 u48 48),(R (R Z7273 u82 82) u104 104),(R u1 Z424 1)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5236 u84 84),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2347,(R Z6035 u82 82),Z2347,Z2347⟩,⟨Z3319,(R Z6748 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R Z4781 u84 84),(R Z7452 u122 122),(R u79 Z657 79)⟩,⟨Z1519,Z5510,Z1519,Z1519⟩,⟨(R u49 Z2548 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,Z6858,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R Z7061 u104 104),(R u65 Z63 65)⟩,⟨(R Z887 u22 22),(R Z4979 u76 76),(R Z7723 u94 94),(R Z887 u22 22)⟩,⟨Z1920,(R (R Z5713 u48 48) u100 100),Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6516 u94 94),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4216 u84 84) u100 100),(R Z7183 u82 82),(R u86 Z276 86)⟩,⟨Z1241,(R Z5128 u100 100),Z1241,Z1241⟩,⟨(R u42 Z2153 42),Z5854,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3198,Z6655,Z3198,Z3198⟩⟩,⟨⟨Z471,(R Z4602 u38 38),Z7303,Z471⟩,⟨Z1381,(R Z5260 u84 84),Z1381,Z1381⟩,⟨Z2394,Z6082,Z2394,Z2394⟩,⟨Z3380,Z6770,Z3380,Z3380⟩⟩,⟨⟨Z695,Z4848,(R Z7590 u104 104),Z695⟩,⟨(R Z1627 u24 24),(R Z5538 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6218 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z6883 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,Z7108,(R u65 Z128 65)⟩,⟨Z972,(R Z5009 u76 76),Z7754,Z972⟩,⟨(R Z1974 u104 104),Z5744,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2958 113),Z6548,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4328,(R (R Z7226 u82 82) u122 122),(R u15 Z308 15)⟩,⟨Z1283,(R Z5157 u38 38),Z1283,Z1283⟩,⟨Z2235,Z5960,Z2235,Z2235⟩,⟨(R u63 Z3238 63),Z6695,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4712 u48 48),(R Z7344 u94 94),(R u15 Z519 15)⟩,⟨Z1408,(R (R Z5284 u38 38) u84 84),Z1408,Z1408⟩,⟨Z2493,Z6120,Z2493,Z2493⟩,⟨Z3451,(R Z6818 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z726 15),(R Z4871 u38 38),Z7643,(R u15 Z726 15)⟩,⟨Z1712,(R Z5562 u48 48),Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6262,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3656,Z6917,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z6995,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R (R Z4911 u76 76) u100 100),(R Z7671 u104 104),(R u79 Z752 79)⟩,⟨Z1819,(R Z5614 u100 100),Z1819,Z1819⟩,⟨(R u86 Z2795 86),Z6410,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4086 u38 38) u76 76),Z7131,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5047 u48 48) u76 76),(R Z7799 u104 104),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,(R Z5780 u100 100),Z2083,Z2083⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6587,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4478 u38 38),(R (R Z7250 u82 82) u104 104),(R Z378 u24 24)⟩,⟨Z1304,(R Z5222 u84 84),Z1304,Z1304⟩,⟨Z2327,Z6012,Z2327,Z2327⟩,⟨(R u63 Z3273 63),Z6735,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z591,(R Z4759 u38 38),(R Z7387 u122 122),Z591⟩,⟨(R Z1496 u94 94),(R Z5445 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z6162,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,Z6840,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R Z7041 u82 82),Z35⟩,⟨(R u79 Z794 79),(R (R Z4934 u76 76) u84 84),(R Z7693 u94 94),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R Z5674 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),Z6479,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4154 u38 38),(R Z7162 u122 122),(R u65 Z237 65)⟩,⟨Z1181,Z5102,(R Z7839 u122 122),Z1181⟩,⟨(R u42 Z2141 42),(R (R Z5811 u38 38) u48 48),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3166 127),(R Z6631 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4550,(R Z7278 u82 82),(R u65 Z437 65)⟩,⟨Z1345,(R Z5241 u84 84),Z1345,Z1345⟩,⟨Z2358,(R Z6058 u94 94),Z2358,Z2358⟩,⟨Z3324,(R Z6754 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4816 u100 100),(R Z7470 u104 104),Z669⟩,⟨Z1553,Z5518,Z1553,Z1553⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6198 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3575,(R Z6864 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7067 u122 122),(R u65 Z70 65)⟩,⟨Z922,(R Z4986 u76 76),(R (R Z7732 u94 94) u122 122),Z922⟩,⟨Z1956,(R Z5719 u38 38),Z1956,Z1956⟩,⟨(R u116 (R u88 Z2898 88) 116),(R (R Z6532 u94 94) u122 122),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4224 u84 84),(R Z7190 u82 82),(R u86 Z285 86)⟩,⟨Z1256,Z5137,Z1256,Z1256⟩,⟨Z2189,(R Z5863 u48 48),Z2189,Z2189⟩,⟨Z3217,Z6667,Z3217,Z3217⟩⟩,⟨⟨(R u42 Z478 42),(R Z4634 u48 48),Z7322,(R u42 Z478 42)⟩,⟨Z1390,(R Z5265 u84 84),Z1390,Z1390⟩,⟨Z2398,Z6094,Z2398,Z2398⟩,⟨Z3395,Z6777,Z3395,Z3395⟩⟩,⟨⟨Z704,Z4853,(R (R Z7617 u104 104) u122 122),Z704⟩,⟨(R Z1631 u24 24),(R Z5543 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6227 u82 82),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3632,(R Z6890 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3994,Z7112,Z141⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5015 u76 76) u100 100),Z7759,(R (R Z995 u24 24) u52 52)⟩,⟨Z2001,(R (R Z5753 u38 38) u100 100),Z2001,Z2001⟩,⟨(R Z2987 u60 60),Z6555,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z320 15),Z4350,(R Z7230 u82 82),(R u15 Z320 15)⟩,⟨Z1288,(R Z5162 u38 38),Z1288,Z1288⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u127 Z3248 127),(R Z6700 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4736 u76 76),(R Z7349 u94 94),(R u79 Z550 79)⟩,⟨(R Z1420 u60 60),(R Z5291 u84 84),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2504 u104 104),Z6130,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3456,(R Z6822 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),Z4878,Z7647,(R u15 Z731 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5573 u48 48),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2743 113),Z6280,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z6922,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7009 u104 104),(R u65 Z22 65)⟩,⟨Z758,(R Z4920 u76 76),Z7676,Z758⟩,⟨Z1825,Z5626,Z1825,Z1825⟩,⟨Z2800,Z6430,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4106 u48 48) u76 76),(R Z7138 u104 104),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5059 u84 84),(R Z7819 u104 104),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2121,(R Z5787 u100 100),Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6600 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4516 u100 100),(R (R Z7256 u82 82) u122 122),(R u88 Z391 88)⟩,⟨Z1308,(R (R Z5226 u38 38) u84 84),Z1308,Z1308⟩,⟨Z2338,Z6023,Z2338,Z2338⟩,⟨(R u127 Z3294 127),Z6739,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4770 u84 84),(R Z7412 u94 94),(R u15 Z630 15)⟩,⟨Z1503,(R (R Z5464 u38 38) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6168 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,Z6844,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R (R Z7046 u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4968 u76 76),(R Z7700 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1900,(R Z5679 u38 38),Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R Z6494 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,(R Z4174 u48 48),(R Z7172 u122 122),Z247⟩,⟨(R u88 Z1217 88),(R Z5106 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2145 42),(R Z5824 u48 48),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3186,(R Z6639 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z447 65),(R Z4568 u100 100),(R (R Z7289 u82 82) u122 122),(R u65 Z447 65)⟩,⟨Z1356,(R Z5247 u84 84),Z1356,Z1356⟩,⟨Z2377,Z6066,Z2377,Z2377⟩,⟨Z3353,(R Z6759 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z685,Z4821,Z7569,Z685⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5523 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3591,Z6869,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7081 u122 122),(R u1 Z92 1)⟩,⟨Z941,(R Z4991 u76 76),(R Z7740 u122 122),Z941⟩,⟨Z1960,(R Z5724 u38 38),Z1960,Z1960⟩,⟨(R u49 Z2921 49),Z6539,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4238 u48 48) u84 84),(R (R Z7201 u82 82) u122 122),(R u86 Z290 86)⟩,⟨Z1262,Z5145,Z1262,Z1262⟩,⟨Z2214,Z5915,Z2214,Z2214⟩,⟨(R Z3227 u94 94),Z6674,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4678 u48 48),(R Z7332 u94 94),(R Z506 u76 76)⟩,⟨Z1395,(R (R Z5272 u84 84) u100 100),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6100 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,Z6783,Z3418,Z3418⟩⟩,⟨⟨Z712,Z4858,(R Z7632 u122 122),Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5548 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),Z6234,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R Z6900 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(R Z4012 u100 100),(R Z7117 u122 122),Z159⟩,⟨Z1038,(R (R Z5020 u76 76) u100 100),(R Z7768 u122 122),Z1038⟩,⟨(R Z2024 u104 104),(R (R Z5758 u38 38) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6564,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4384 u100 100),(R Z7236 u82 82),(R u79 Z335 79)⟩,⟨Z1292,(R Z5168 u48 48),Z1292,Z1292⟩,⟨(R u42 Z2246 42),Z5991,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3252 127),Z6713,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4742 u38 38) u76 76),Z7356,(R u79 Z557 79)⟩,⟨(R u124 Z1433 124),(R Z5304 u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2511 49),Z6136,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,Z6827,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z737 15),(R Z4890 u48 48),(R Z7653 u104 104),(R u15 Z737 15)⟩,⟨Z1786,Z5580,Z1786,Z1786⟩,⟨Z2753,(R Z6292 u122 122),Z2753,Z2753⟩,⟨Z3683,(R Z6931 u122 122),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7020 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R (R Z4925 u76 76) u84 84),(R Z7681 u122 122),(R u15 Z763 15)⟩,⟨Z1833,(R Z5653 u100 100),Z1833,Z1833⟩,⟨(R u63 Z2814 63),(R Z6452 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4122 u84 84),(R Z7151 u122 122),(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R (R Z5063 u84 84) u100 100),(R Z7825 u104 104),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5793 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),Z6611,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4524,(R (R Z7265 u82 82) u104 104),Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5231 u48 48) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨(R u127 Z3298 127),Z6743,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4775 u38 38) u84 84),Z7429,(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5477 u38 38) u48 48),Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z6184 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,Z6850,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R (R Z7052 u82 82) u122 122),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4974 u76 76),(R (R Z7716 u94 94) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R (R Z5708 u38 38) u100 100),Z1911,Z1911⟩,⟨Z2873,(R (R Z6507 u94 94) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4204 u84 84),(R (R Z7177 u82 82) u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5114,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2149 42),(R Z5832 u48 48),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3194,(R (R Z6650 u104 104) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z459,(R Z4577 u100 100),Z7297,Z459⟩,⟨Z1370,(R Z5255 u84 84),Z1370,Z1370⟩,⟨Z2384,(R Z6075 u104 104),Z2384,Z2384⟩,⟨Z3373,Z6766,Z3373,Z3373⟩⟩,⟨⟨Z691,(R Z4828 u100 100),(R (R Z7581 u94 94) u104 104),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5533 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6212 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3613,Z6876,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7098,(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R Z5001 u76 76),(R Z7749 u104 104),(R Z965 u84 84)⟩,⟨Z1970,Z5738,Z1970,Z1970⟩,⟨(R u113 Z2952 113),(R Z6543 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z295,Z4314,(R Z7218 u82 82),Z295⟩,⟨Z1268,(R Z5151 u100 100),Z1268,Z1268⟩,⟨Z2223,Z5939,Z2223,Z2223⟩,⟨(R u63 Z3233 63),Z6684,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4694 u48 48),Z7338,(R Z510 u106 106)⟩,⟨Z1400,(R (R Z5277 u38 38) u84 84),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6106,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3436,Z6808,Z3436,Z3436⟩⟩,⟨⟨(R Z720 u94 94),(R Z4865 u100 100),(R Z7638 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5554 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2718 49),Z6254,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3649,(R Z6907 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,(R Z4050 u76 76),(R (R Z7121 u94 94) u104 104),Z163⟩,⟨(R Z1048 u22 22),(R (R (R Z5025 u38 38) u48 48) u76 76),(R Z7777 u104 104),(R Z1048 u22 22)⟩,⟨Z2029,(R (R Z5764 u48 48) u100 100),Z2029,Z2029⟩,⟨(R u127 Z3056 127),Z6570,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4426,(R (R Z7240 u82 82) u94 94),(R u79 Z344 79)⟩,⟨Z1296,(R Z5187 u48 48),Z1296,Z1296⟩,⟨(R u124 Z2274 124),Z5999,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3256 127),Z6721,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z580,(R (R Z4747 u48 48) u76 76),(R Z7361 u122 122),Z580⟩,⟨Z1470,Z5418,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6143 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z6831 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z744 79),(R Z4898 u48 48),Z7658,(R u79 Z744 79)⟩,⟨Z1791,Z5587,Z1791,Z1791⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6322 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,Z6972,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R (R Z6985 u94 94) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R Z4908 u76 76),(R Z7667 u104 104),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R (R Z5608 u38 38) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2792 86),(R Z6346 u122 122),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4078 u76 76),(R (R Z7127 u94 94) u122 122),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1058 86),(R (R Z5032 u48 48) u76 76),(R Z7786 u122 122),(R u86 Z1058 86)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z5776 u100 100),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6579,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R Z374 u24 24),Z4460,(R (R Z7246 u82 82) u94 94),(R Z374 u24 24)⟩,⟨Z1301,(R (R Z5213 u38 38) u84 84),Z1301,Z1301⟩,⟨Z2319,Z6007,Z2319,Z2319⟩,⟨(R u127 Z3263 127),(R Z6730 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z588,Z4756,(R Z7379 u104 104),Z588⟩,⟨Z1493,Z5423,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6151,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z6837 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R Z7030 u122 122),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R (R Z4931 u76 76) u84 84),(R (R Z7690 u94 94) u104 104),(R u79 Z788 79)⟩,⟨Z1871,(R (R Z5663 u38 38) u100 100),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6466 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R (R Z7157 u104 104) u122 122),(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),(R Z5072 u84 84),Z7833,(R u88 Z1161 88)⟩,⟨(R u42 Z2138 42),(R Z5806 u38 38),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3163 127),(R Z6627 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4540 u48 48),(R (R Z7274 u82 82) u104 104),(R u1 Z426 1)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z5237 u84 84) u100 100),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2348,Z6038,Z2348,Z2348⟩,⟨Z3320,(R Z6751 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),(R Z4783 u84 84),(R Z7454 u104 104),(R u79 Z658 79)⟩,⟨(R Z1521 u22 22),(R Z5511 u100 100),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2549 49),(R Z6194 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,Z6859,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7062,(R u65 Z65 65)⟩,⟨Z888,(R Z4980 u76 76),(R (R Z7726 u94 94) u122 122),Z888⟩,⟨Z1922,(R Z5714 u100 100),Z1922,Z1922⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6520 u94 94),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4217 u38 38) u84 84),(R Z7184 u82 82),(R u86 Z281 86)⟩,⟨Z1247,(R Z5129 u38 38),Z1247,Z1247⟩,⟨(R u42 Z2154 42),Z5856,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3200,Z6658,Z3200,Z3200⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4606 u38 38) u48 48),Z7305,(R u42 Z472 42)⟩,⟨Z1382,(R Z5262 u84 84),Z1382,Z1382⟩,⟨(R Z2395 u106 106),Z6084,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3392,(R Z6772 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z696,(R Z4849 u100 100),(R Z7596 u122 122),Z696⟩,⟨(R Z1628 u24 24),Z5539,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6219 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R Z6884 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,Z7109,(R u65 Z129 65)⟩,⟨Z973,(R Z5011 u76 76),Z7755,Z973⟩,⟨(R Z1976 u104 104),(R Z5747 u48 48),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2961 u122 122),Z6551,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4332 u100 100),(R (R Z7227 u82 82) u94 94),(R u15 Z309 15)⟩,⟨Z1285,(R Z5159 u38 38),Z1285,Z1285⟩,⟨Z2236,(R Z5962 u82 82),Z2236,Z2236⟩,⟨(R u63 Z3241 63),Z6696,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4718 u48 48),(R Z7345 u94 94),(R u15 Z524 15)⟩,⟨Z1411,(R Z5286 u84 84),Z1411,Z1411⟩,⟨(R Z2501 u104 104),Z6122,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3452,Z6819,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4872 u38 38) u48 48),Z7644,(R u15 Z727 15)⟩,⟨(R Z1735 u38 38),Z5563,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6266 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3660,Z6919,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,Z6996,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R (R Z4912 u38 38) u76 76),(R (R Z7672 u104 104) u122 122),(R u79 Z754 79)⟩,⟨Z1820,(R Z5616 u100 100),Z1820,Z1820⟩,⟨(R u86 Z2797 86),Z6411,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4092 u76 76),Z7132,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5048 u76 76),(R Z7801 u104 104),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2084 42),(R Z5782 u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6588,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R Z379 u24 24),Z4494,(R Z7251 u82 82),(R Z379 u24 24)⟩,⟨Z1305,(R Z5223 u84 84),Z1305,Z1305⟩,⟨Z2328,Z6015,Z2328,Z2328⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6736,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z618,Z4763,(R Z7391 u122 122),Z618⟩,⟨(R Z1497 u94 94),Z5453,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),Z6163,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,(R Z6841 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R (R Z7042 u82 82) u94 94),(R u1 Z36 1)⟩,⟨(R Z810 u76 76),(R (R Z4936 u76 76) u84 84),(R Z7695 u94 94),(R Z810 u76 76)⟩,⟨(R Z1896 u38 38),(R Z5675 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6490 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4155 u38 38),Z7163,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5103,(R Z7842 u122 122),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2142 42),(R (R Z5813 u38 38) u48 48),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3175,(R Z6635 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4552,(R (R Z7282 u82 82) u122 122),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5243 u48 48) u84 84),Z1349,Z1349⟩,⟨(R u42 Z2367 42),Z6062,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3326,(R Z6755 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z671,(R Z4817 u38 38),(R (R Z7473 u104 104) u122 122),Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5520,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6199 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3582,(R Z6865 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,Z7070,(R Z87 u82 82)⟩,⟨Z934,(R (R Z4987 u48 48) u76 76),(R Z7734 u104 104),Z934⟩,⟨Z1957,(R Z5720 u38 38),Z1957,Z1957⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6535,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4232 u84 84),(R (R Z7191 u82 82) u94 94),(R u86 Z287 86)⟩,⟨Z1257,(R Z5138 u100 100),Z1257,Z1257⟩,⟨Z2191,(R Z5865 u48 48),Z2191,Z2191⟩,⟨(R Z3224 u122 122),(R Z6670 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z480,(R Z4636 u48 48),Z7324,Z480⟩,⟨Z1392,(R Z5267 u84 84),Z1392,Z1392⟩,⟨(R Z2399 u106 106),Z6095,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3397,(R Z6778 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z706,Z4854,Z7623,Z706⟩,⟨(R u88 Z1649 88),(R Z5545 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R (R Z6230 u82 82) u122 122),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3633,Z6891,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z4002,Z7113,Z146⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5016 u76 76) u100 100),Z7761,(R (R Z996 u24 24) u52 52)⟩,⟨Z2002,(R (R Z5755 u38 38) u100 100),Z2002,Z2002⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R Z4354 u48 48),(R (R Z7231 u82 82) u104 104),(R u79 Z328 79)⟩,⟨Z1289,(R Z5164 u38 38),Z1289,Z1289⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u127 Z3249 127),(R Z6710 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4737 u76 76),(R Z7351 u94 94),(R u79 Z551 79)⟩,⟨Z1421,(R Z5298 u84 84),Z1421,Z1421⟩,⟨(R Z2505 u104 104),Z6131,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3458,Z6823,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R Z4879 u48 48),Z7648,(R u15 Z732 15)⟩,⟨(R Z1763 u106 106),Z5576,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2744 113),Z6286,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,Z6924,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7016 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R (R Z4922 u76 76) u84 84),(R Z7677 u122 122),(R u15 Z759 15)⟩,⟨Z1827,(R Z5628 u48 48),Z1827,Z1827⟩,⟨Z2806,Z6436,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),(R Z4112 u76 76),Z7139,(R u1 Z200 1)⟩,⟨Z1129,(R Z5060 u84 84),(R Z7821 u104 104),Z1129⟩,⟨Z2122,(R Z5790 u38 38),Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z6602 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4518 u38 38),(R (R Z7258 u82 82) u104 104),(R u88 Z393 88)⟩,⟨Z1309,(R Z5227 u84 84),Z1309,Z1309⟩,⟨Z2339,(R Z6026 u122 122),Z2339,Z2339⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6740,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4772 u84 84),(R Z7422 u122 122),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5469 u48 48) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6170 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,Z6846,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7047 u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4969 u76 76) u100 100),(R (R Z7705 u94 94) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,(R Z5683 u48 48),Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6495 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z4186,(R Z7173 u82 82),Z258⟩,⟨(R u88 Z1218 88),Z5107,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2146 42),Z5825,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3188,(R Z6640 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z449 65),(R Z4572 u100 100),(R (R Z7292 u82 82) u122 122),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5248 u84 84) u100 100),Z1364,Z1364⟩,⟨Z2378,Z6067,Z2378,Z2378⟩,⟨Z3357,(R Z6760 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z688,(R Z4822 u48 48),(R Z7571 u104 104),Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5528 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z6870,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7095,(R u1 Z104 1)⟩,⟨Z960,(R (R Z4992 u76 76) u100 100),(R Z7741 u104 104),Z960⟩,⟨Z1967,Z5726,Z1967,Z1967⟩,⟨(R u49 Z2927 49),Z6540,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z291,(R (R Z4239 u48 48) u84 84),(R Z7215 u82 82),Z291⟩,⟨Z1264,Z5147,Z1264,Z1264⟩,⟨Z2217,Z5931,Z2217,Z2217⟩,⟨(R (R Z3228 u94 94) u122 122),Z6675,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4680 u48 48),Z7333,(R (R Z507 u76 76) u106 106)⟩,⟨Z1396,(R (R (R Z5273 u48 48) u84 84) u100 100),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,(R Z6786 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z715,(R (R Z4859 u38 38) u100 100),(R Z7633 u94 94),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5550 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6242,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R Z6901 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z160,(R Z4034 u48 48),(R Z7118 u94 94),Z160⟩,⟨(R Z1044 u22 22),(R (R Z5021 u38 38) u76 76),(R Z7769 u104 104),(R Z1044 u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z5760 u38 38) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6566 u122 122),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4406 u48 48),(R (R Z7237 u82 82) u122 122),(R u79 Z340 79)⟩,⟨Z1293,Z5178,Z1293,Z1293⟩,⟨Z2251,Z5994,Z2251,Z2251⟩,⟨(R u127 Z3253 127),(R Z6714 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4743 u76 76),Z7357,(R Z562 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5307 u48 48) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),Z6139,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3464,(R Z6828 u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z4894 u48 48),Z7654,(R u15 Z741 15)⟩,⟨Z1787,(R Z5581 u48 48),Z1787,Z1787⟩,⟨(R Z2775 u22 22),Z6310,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,(R Z6964 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3747,(R (R Z7021 u104 104) u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R (R Z4926 u76 76) u84 84),Z7683,(R u15 Z764 15)⟩,⟨Z1836,(R Z5654 u38 38),Z1836,Z1836⟩,⟨(R u63 Z2815 63),Z6454,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4123 u84 84),(R Z7152 u104 104),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R (R Z5064 u38 38) u84 84),(R (R Z7826 u104 104) u122 122),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5795 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),Z6612,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4532,(R Z7266 u82 82),(R u1 Z414 1)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5232 u84 84),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2343,Z6031,Z2343,Z2343⟩,⟨(R u127 Z3300 127),Z6744,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4776 u84 84),(R Z7442 u94 94),(R u79 Z647 79)⟩,⟨Z1512,(R Z5484 u48 48),Z1512,Z1512⟩,⟨Z2541,(R Z6186 u82 82),Z2541,Z2541⟩,⟨Z3542,Z6851,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7056,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4975 u48 48) u76 76),(R (R (R Z7717 u94 94) u104 104) u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z5709 u100 100),Z1912,Z1912⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6511 u94 94),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4206 u84 84),(R Z7178 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5116,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2150 42),(R Z5834 u48 48),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3195,(R (R Z6651 u104 104) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z460,(R Z4580 u100 100),Z7299,Z460⟩,⟨Z1371,(R Z5257 u84 84),Z1371,Z1371⟩,⟨Z2388,Z6078,Z2388,Z2388⟩,⟨Z3375,Z6767,Z3375,Z3375⟩⟩,⟨⟨Z692,Z4838,(R Z7583 u94 94),Z692⟩,⟨Z1606,Z5534,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6214 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3614,(R Z6877 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7102,(R u65 Z118 65)⟩,⟨(R Z966 u84 84),(R (R Z5002 u76 76) u100 100),(R Z7750 u104 104),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),(R Z5739 u48 48),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6544 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z4318,(R (R Z7220 u82 82) u104 104),Z300⟩,⟨Z1273,(R (R Z5153 u48 48) u100 100),Z1273,Z1273⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R u63 Z3234 63),(R Z6686 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4696 u48 48),Z7341,(R (R Z511 u76 76) u106 106)⟩,⟨Z1402,(R (R Z5280 u38 38) u84 84),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6110,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R Z6811 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z721 u94 94),(R Z4867 u100 100),(R Z7639 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5555 u38 38) u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6255,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R (R Z6910 u82 82) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4056 u76 76) u84 84),(R Z7122 u94 94),Z164⟩,⟨(R u86 Z1051 86),(R (R Z5026 u38 38) u76 76),(R Z7778 u104 104),(R u86 Z1051 86)⟩,⟨Z2036,(R Z5765 u100 100),Z2036,Z2036⟩,⟨(R u127 Z3057 127),Z6571,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4428,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u79 Z346 79)⟩,⟨Z1297,(R Z5189 u48 48),Z1297,Z1297⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6002 u104 104),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3257 127),Z6722,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z581,(R Z4748 u76 76),(R Z7363 u104 104),Z581⟩,⟨Z1471,Z5419,Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R (R Z6832 u94 94) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z745 79),(R Z4900 u48 48),(R Z7659 u122 122),(R u79 Z745 79)⟩,⟨Z1808,(R Z5598 u100 100),Z1808,Z1808⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6323 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,(R Z6975 u104 104),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34408 ok34408)
