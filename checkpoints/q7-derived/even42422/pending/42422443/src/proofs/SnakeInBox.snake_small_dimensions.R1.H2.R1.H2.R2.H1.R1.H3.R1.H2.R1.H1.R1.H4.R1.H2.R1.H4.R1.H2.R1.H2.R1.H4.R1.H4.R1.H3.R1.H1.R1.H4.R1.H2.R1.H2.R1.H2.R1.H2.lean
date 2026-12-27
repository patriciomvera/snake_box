import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s20194 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1080971125838446656) (lf 548871) (lf 548871)) (node (lf 4362543157) (lf 1112511167710609488) (lf 4362543157) (lf 4362543157)) (node (lf 1843409) (lf 130849266434090) (lf 1843409) (lf 1843409)) (lf 3449251)) (node (node (lf 5436219407) (lf 1135043458626453624) (lf 5436219407) (lf 5436219407)) (node (lf 12953526449) (lf 344076) (lf 12953526449) (lf 12953526449)) (node (lf 139104127393965) (lf 140751448047696) (lf 139104127393965) (lf 139104127393965)) (lf 3162439)) (node (node (lf 6912598055) (lf 9150593962542034059310) (lf 6912598055) (lf 6912598055)) (node (lf 7315497029) (lf 8707655914397899292686) (lf 7315497029) (lf 7315497029)) (lf 2023651) (lf 3416479)) (node (node (lf 1450033) (lf 16577052686) (lf 1450033) (lf 1450033)) (node (lf 14967038151) (lf 936845484885409818) (lf 14967038151) (lf 14967038151)) (lf 16980549869) (lf 1008900883859898412))) (node (node (node (lf 1597587) (lf 963886881576763476) (lf 1597587) (lf 1597587)) (node (lf 11585104751532957909034) (lf 15839158380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 130307497681061) (lf 8191291214212866113584) (lf 130307497681061) (lf 130307497681061)) (lf 3424537)) (node (node (lf 14429708439) (lf 9150359766565317345310) (lf 14429708439) (lf 14429708439)) (node (lf 8412634141899923931268) (lf 1153029265336860684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203907735783) (lf 3359063)) (node (node (lf 97318121824421) (lf 9372062987713613070400) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 9530212366) (lf 7449862223) (lf 7449862223)) (lf 8389566517) (lf 107214866432024)) (node (node (lf 132503030849705) (lf 417818) (lf 132503030849705) (lf 132503030849705)) (node (lf 136353804878024) (lf 999889283538305060) (lf 136353804878024) (lf 136353804878024)) (lf 9445881521099733975230) (lf 1008913530592428078))) (node (node (node (lf 1171591) (lf 1135024766928781398) (lf 1171591) (lf 1171591)) (node (lf 4362592315) (lf 1071934784021839884) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 936856480807256132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457321)) (node (node (lf 14966579351) (lf 9297969755648862617644) (lf 14966579351) (lf 14966579351)) (node (lf 1646791) (lf 14898937868) (lf 1646791) (lf 1646791)) (lf 62129856716849) (lf 3391845)) (node (node (lf 59926672416811) (lf 9372081032898448162936) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965257) (lf 891809487940616212) (lf 7583965257) (lf 7583965257)) (lf 974935) (lf 878297595452440606)) (node (node (lf 1482931) (lf 417834) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 936838888621211684) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849) (lf 1035935128759353396))) (node (node (node (lf 122891) (lf 1117018065000661092) (lf 122891) (lf 122891)) (node (lf 17114325179) (lf 130849265893388) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930661) (lf 8781587036667273412678) (lf 68727060930661) (lf 68727060930661)) (lf 3506487)) (node (node (lf 55528357437477) (lf 9371954890327439704108) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695939) (lf 738668407033200654) (lf 1695939) (lf 1695939)) (lf 1153054011731837136) (lf 3441009)) (node (node (lf 61026184060943) (lf 1466380) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 14898937876) (lf 1744981) (lf 1744981)) (lf 17114833147) (lf 900827139132686376)) (node (node (lf 516119) (lf 1071955129416925232) (lf 516119) (lf 516119)) (node (lf 9371954918371161194654) (lf 999895880608120874) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956250849) (lf 1116999922454822970)))) (node (node (node (node (lf 1106053) (lf 1135014321366990912) (lf 1106053) (lf 1106053)) (node (lf 4362543129) (lf 16577593424) (lf 4362543129) (lf 4362543129)) (node (lf 15369789603) (lf 7305793455477668479024) (lf 15369789603) (lf 15369789603)) (lf 3178765)) (node (node (lf 1812127763) (lf 783720896249823256) (lf 1812127763) (lf 1812127763)) (node (lf 565315) (lf 891809487940616204) (lf 565315) (lf 565315)) (node (lf 9298240007368015970476) (lf 15972810844) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244363)) (node (node (lf 15503532199) (lf 9372026949020989390894) (lf 15503532199) (lf 15503532199)) (node (lf 7315496973) (lf 107761669537806) (lf 7315496973) (lf 7315496973)) (lf 2056403) (lf 3408255)) (node (node (lf 4362477615) (lf 98418102239252) (lf 4362477615) (lf 4362477615)) (node (lf 15101255893) (lf 13153894426) (lf 15101255893) (lf 15101255893)) (lf 70927023726687) (lf 1080971124496269356))) (node (node (node (lf 1409392645) (lf 1080980468130512980) (lf 1409392645) (lf 1409392645)) (node (lf 1581243) (lf 17180917811) (lf 1581243) (lf 1581243)) (node (lf 130307497435301) (lf 999895880608481328) (lf 130307497435301) (lf 130307497435301)) (lf 3244315)) (node (node (lf 1261038683667218452) (lf 9298239969427482083368) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 56630687899719) (lf 13288128524) (lf 56630687899719) (lf 56630687899719)) (lf 9372026984762366017742) (lf 3539287)) (node (node (lf 11879653541) (lf 9372026969911710318676) (lf 11879653541) (lf 11879653541)) (node (lf 14966989007) (lf 140747018862606) (lf 14966989007) (lf 14966989007)) (lf 16980582645) (lf 117660831105048)) (node (node (lf 132504104607917) (lf 98417296883748) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869851) (lf 1153011673150603300) (lf 6241869851) (lf 6241869851)) (lf 70927023841401) (lf 1116988374428614702))) (node (node (node (lf 10134610055) (lf 1035951072684589152) (lf 10134610055) (lf 10134610055)) (node (lf 4228341807) (lf 107756703088652) (lf 4228341807) (lf 4228341807)) (node (lf 7315742763) (lf 8781587035567761784900) (lf 7315742763) (lf 7315742763)) (lf 3260715)) (node (node (lf 999903581552427150) (lf 8855301941074556616748) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1712329) (lf 15972810764) (lf 1712329) (lf 1712329)) (lf 70926083956785) (lf 3408231)) (node (node (lf 26941055082509) (lf 16576053260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322191048) (lf 107758314094612) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023639) (lf 1008913529518686238)) (node (node (lf 1482805) (lf 882803945067020336) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664186958) (lf 9445669804630327558180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926621089889) (lf 1116999922052169780))) (node (node (node (lf 9887797121270128132100) (lf 1117019164512288870) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9371810785588751483038) (lf 891802890870751244) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 110016824881924623630630956) (lf 8781650087062056714310) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3350935)) (node (node (lf 125905424130211) (lf 9371972904725949218860) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794243) (lf 8191093037137563779086) (lf 1794243) (lf 1794243)) (lf 1153054011597390000) (lf 3252619)) (node (node (lf 131403519221927) (lf 135799215652878) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308434414017740820) (lf 90162772344858) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114816747) (lf 1035935127954047016)) (node (node (lf 1515687) (lf 16577495108) (lf 1515687) (lf 1515687)) (node (lf 53332690051153) (lf 107758314094634) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506747171700960) (lf 900827140743299136)))) (node (node (node (node (lf 1597573) (lf 963880284506996808) (lf 1597573) (lf 1597573)) (node (lf 8120639513) (lf 1112519963803762768) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 107763951239216) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 1080958476085461016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1728707) (lf 1062946276330831884) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 140753327095916) (lf 69826572574823) (lf 69826572574823)) (lf 3178833)) (node (node (lf 15503581351) (lf 8855446067257749012544) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 108861181181966) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450) (lf 107212987154456)) (node (node (lf 7583703085) (lf 135803645329428) (lf 7583703085) (lf 7583703085)) (node (lf 16711950551) (lf 1062963868517138458) (lf 16711950551) (lf 16711950551)) (lf 115457138711704186634616894) (lf 1144008872681259052))) (node (node (node (lf 4630683653) (lf 1135023667417153620) (lf 4630683653) (lf 4630683653)) (node (lf 1581229) (lf 78068144259084) (lf 1581229) (lf 1581229)) (node (lf 1062975421309026468) (lf 129754184122416) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359007)) (node (node (lf 10404368998033136959498) (lf 7822203208151649861676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7896134315035445444742) (lf 999913472794427404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372026984762097385646) (lf 3162463)) (node (node (lf 32438747504683) (lf 9298240000213807661152) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 936838887815544852) (lf 16040714439) (lf 16040714439)) (lf 16980549861) (lf 131950724382744)) (node (node (lf 1080969475564880044) (lf 12013830180) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846151899) (lf 8191147092427720228900) (lf 16846151899) (lf 16846151899)) (lf 70927023808625) (lf 1144021519413788718))) (node (node (node (lf 13490266245) (lf 1117015862219309152) (lf 13490266245) (lf 13490266245)) (node (lf 8523341871) (lf 129749619998732) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 1062957271447470148) (lf 16040960235) (lf 16040960235)) (lf 3375413)) (node (node (lf 1843393) (lf 8486403088396713525292) (lf 1843393) (lf 1843393)) (node (lf 745551) (lf 882783596853755918) (lf 745551) (lf 745551)) (lf 132507192107185) (lf 3260781)) (node (node (lf 11879686309) (lf 135801497583628) (lf 11879686309) (lf 11879686309)) (node (lf 1080987069898653896) (lf 108857825738772) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1693419988264583224) (lf 1116979578335592478)) (node (node (lf 12416622757) (lf 1112503468981616688) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862875) (lf 1071946878650384420) (lf 140202833862875) (lf 140202833862875)) (lf 141304359002353) (lf 878307492936286266))) (node (node (node (lf 113811198828687) (lf 1117024662070427760) (lf 113811198828687) (lf 113811198828687)) (node (lf 11806492703664705568816) (lf 1062939679260966924) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 110016824881924623227781164) (lf 13959397456) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3522881)) (node (node (lf 125905424130181) (lf 9372026947921477763116) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925259) (lf 936826793187688462) (lf 1925259) (lf 1925259)) (lf 679987) (lf 3449251)) (node (node (lf 131403384938639) (lf 1112485874513608718) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 11006148634) (lf 1761367) (lf 1761367)) (lf 2072701) (lf 1144021519011135528)) (node (node (lf 1466535) (lf 1112503470458011718) (lf 1466535) (lf 1466535)) (node (lf 1585337444088922204) (lf 13288128554) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 9482770504547611443392) (lf 963877535526600768)))) (node (node (node (node (lf 1597575) (lf 1117002668079775816) (lf 1597575) (lf 1597575)) (node (lf 16711688377) (lf 1466460) (lf 16711688377) (lf 16711688377)) (node (lf 13134604257418382426180) (lf 891809489417191472) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227925)) (node (node (lf 5838675991) (lf 7822194193255813709854) (lf 5838675991) (lf 5838675991)) (node (lf 97926090784102505085681668) (lf 999906875724562444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 110621361578709332567834702) (lf 3342673)) (node (node (lf 10920724719606218145828) (lf 9150666030031676768320) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436465167) (lf 8707800029585975410702) (lf 5436465167) (lf 5436465167)) (lf 8121131093) (lf 95666840125464)) (node (node (lf 7583834161) (lf 114354578415642) (lf 7583834161) (lf 7583834161)) (node (lf 16711852233) (lf 15972810778) (lf 16711852233) (lf 16711852233)) (lf 141304358756543) (lf 864786795295408174))) (node (node (node (lf 13221798021) (lf 1035945575126450262) (lf 13221798021) (lf 13221798021)) (node (lf 2072757) (lf 78071499702284) (lf 2072757) (lf 2072757)) (node (lf 1892455) (lf 7674737355146901635140) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 52228882915351) (lf 9371729710346070769708) (lf 52228882915351) (lf 52228882915351)) (node (lf 44535120453701) (lf 1153035862406725644) (lf 44535120453701) (lf 44535120453701)) (lf 62129856946257) (lf 3375457)) (node (node (lf 90068884532267569981440010) (lf 9372026978707803340900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714383) (lf 114354578341908) (lf 16040714383) (lf 16040714383)) (lf 16443547829) (lf 138551552344088)) (node (node (lf 434227) (lf 114354578415658) (lf 434227) (lf 434227)) (node (lf 12839366271999406669900) (lf 882795693092667428) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 70927023743041) (lf 963877534721294388))) (node (node (node (lf 109962438164612) (lf 1144037463741677664) (lf 109962438164612) (lf 109962438164612)) (node (lf 12953575583) (lf 107756703137804) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 140750642741316) (lf 1941613) (lf 1941613)) (lf 3506485)) (node (node (lf 15235063971) (lf 9298113870836938735660) (lf 15235063971) (lf 15235063971)) (node (lf 1679555) (lf 792711602964217870) (lf 1679555) (lf 1679555)) (lf 141303419347153) (lf 3260783)) (node (node (lf 129754184655012) (lf 135802974158860) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698586323) (lf 13959299092) (lf 14698586323) (lf 14698586323)) (lf 2056315) (lf 878296496611885096)) (node (node (lf 466983) (lf 1112511165563125808) (lf 466983) (lf 466983)) (node (lf 140202699579599) (lf 140748495257636) (lf 140202699579599) (lf 140202699579599)) (lf 141304358969537) (lf 1008913531397734458))) (node (node (node (lf 927837191354310794) (lf 1144046256076603504) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12953526449) (lf 108856349114380) (lf 12953526449) (lf 12953526449)) (node (lf 139104396091597) (lf 8707863116264642429008) (lf 139104396091597) (lf 139104396091597)) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 8855301942174068244526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6241787981) (lf 7674638246268285353998) (lf 6241787981) (lf 6241787981)) (lf 2007267) (lf 3187075)) (node (node (lf 1071953480082833550) (lf 135799216242702) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104422856248573974) (lf 129749620178970) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249050875) (lf 864785695783780396)) (node (node (lf 1368215) (lf 114355383959603) (lf 1368215) (lf 1368215)) (node (lf 1843423) (lf 1062963868517138474) (lf 1843423) (lf 1843423)) (lf 3260675) (lf 1026927930309902400))))) (node (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 3825639449) (lf 13959299123) (lf 3825639449) (lf 3825639449)) (node (lf 2105569) (lf 15838576682) (lf 2105569) (lf 2105569)) (lf 3514795)) (node (node (lf 5436219405) (lf 1144050654123114616) (lf 5436219405) (lf 5436219405)) (node (lf 17248559289) (lf 129749620178956) (lf 17248559289) (lf 17248559289)) (node (lf 9298240007368016167116) (lf 8781713142954398154832) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539273)) (node (node (lf 11342766243) (lf 9150611976940543574062) (lf 11342766243) (lf 11342766243)) (node (lf 5167947789) (lf 8781442890692871716878) (lf 5167947789) (lf 5167947789)) (lf 2023635) (lf 3539325)) (node (node (lf 35737416622125) (lf 1112519959374577678) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038103) (lf 999895880608120858) (lf 14967038103) (lf 14967038103)) (lf 1153060609606975724) (lf 1008913530458210348))) (node (node (node (lf 1597603) (lf 1008922877850550356) (lf 1597603) (lf 1597603)) (node (lf 11585104751532957909018) (lf 15972810803) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 125909316706469) (lf 114361021104176) (lf 125909316706469) (lf 125909316706469)) (lf 3490073)) (node (node (lf 963857191810515078) (lf 9297933719155262193694) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412670170696942895236) (lf 936857579513495564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507192058031) (lf 3408215)) (node (node (lf 11342766245) (lf 9372081002112122585152) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 122055320911886) (lf 6375989263) (lf 6375989263)) (lf 7852564565) (lf 105562444922904)) (node (node (lf 132504104607919) (lf 1466394) (lf 132504104607919) (lf 132504104607919)) (node (lf 136354475983048) (lf 11006197796) (lf 136354475983048) (lf 136354475983048)) (lf 9445881518900173848766) (lf 1026927929101942830))) (node (node (node (lf 1237127) (lf 1144031966183538774) (lf 1237127) (lf 1237127)) (node (lf 4362592303) (lf 1152999578522468364) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720617126) (lf 8191291225207982391364) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162411)) (node (node (lf 12819095695) (lf 7379562415175108132908) (lf 12819095695) (lf 12819095695)) (node (lf 14027399365) (lf 1062971565098647564) (lf 14027399365) (lf 14027399365)) (lf 70926084186193) (lf 3457381)) (node (node (lf 24741897609229) (lf 2023475) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096337) (lf 936845484885409812) (lf 7584096337) (lf 7584096337)) (lf 2040055) (lf 864777999202385950)) (node (node (lf 1532083) (lf 1466410) (lf 1532083) (lf 1532083)) (node (lf 53332690001951) (lf 8191291207615796346916) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525345) (lf 1080962875944468532))) (node (node (node (lf 221195) (lf 1135032463510175844) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 90162772344844) (lf 12819226783) (lf 12819226783)) (node (lf 62129722662957) (lf 999907975236386886) (lf 62129722662957) (lf 62129722662957)) (lf 3522871)) (node (node (lf 55528894308389) (lf 8486529189186280128556) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794255) (lf 6493992582353198022670) (lf 1794255) (lf 1794255)) (lf 1153054011731837104) (lf 3482023)) (node (node (lf 61026049810447) (lf 974860) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995624981) (lf 15838576660) (lf 51132995624981) (lf 51132995624981)) (lf 16980599019) (lf 954870334661230632)) (node (node (lf 93696104730989123072213014) (lf 936856486645727300) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161129118) (lf 11811553322) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303956250817) (lf 1135014320964337722)))) (node (node (node (node (lf 1138821) (lf 1144019867797536832) (lf 1138821) (lf 1138821)) (node (lf 8120705081) (lf 1062963873282097232) (lf 8120705081) (lf 8120705081)) (node (lf 15504007331) (lf 7674728336952530599984) (lf 15504007331) (lf 15504007331)) (lf 3195149)) (node (node (lf 14161207443) (lf 864785690750451736) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 936845484885409804) (lf 581699) (lf 581699)) (node (lf 9298226494919463764140) (lf 1071986461069115484) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260747)) (node (node (lf 11745419427) (lf 8855274923874838855732) (lf 11745419427) (lf 11745419427)) (node (lf 14027432133) (lf 8781532962685419290638) (lf 14027432133) (lf 14027432133)) (lf 2056371) (lf 3441023)) (node (node (lf 62126769446959) (lf 135801497583636) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150857) (lf 114355383959578) (lf 14430150857) (lf 14430150857)) (lf 70927023726655) (lf 1116987274916986924))) (node (node (node (lf 2483134469) (lf 1080980471888609364) (lf 2483134469) (lf 2483134469)) (node (lf 1532077) (lf 17181335680) (lf 1532077) (lf 1532077)) (node (lf 134705543946405) (lf 11811913776) (lf 134705543946405) (lf 134705543946405)) (lf 3277083)) (node (node (lf 153935386189846) (lf 6641611587432091074604) (lf 153935386189846) (lf 153935386189846)) (node (lf 98530627489893313900199942) (lf 1062958370958917644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372026984762366017710) (lf 3178845)) (node (node (lf 12416524453) (lf 9372026971011221946454) (lf 12416524453) (lf 12416524453)) (node (lf 16040730831) (lf 8781713106670514438158) (lf 16040730831) (lf 16040730831)) (lf 16712114405) (lf 123158389325848)) (node (node (lf 132504104607913) (lf 806241101328810020) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255168603) (lf 7231916400593078714404) (lf 8255168603) (lf 8255168603)) (lf 70927023841393) (lf 1116999921649516590))) (node (node (node (lf 11208351879) (lf 1080987063388209163) (lf 11208351879) (lf 11208351879)) (node (lf 4228341791) (lf 114354578161676) (lf 4228341791) (lf 4228341791)) (node (lf 7449960547) (lf 9445669822222513602628) (lf 7449960547) (lf 7449960547)) (lf 3309867)) (node (node (lf 1581215) (lf 9371810775139363586092) (lf 1581215) (lf 1581215)) (node (lf 647245) (lf 17180917772) (lf 647245) (lf 647245)) (lf 13577380161132323012656) (lf 3424615)) (node (node (lf 59926672416805) (lf 98417296834572) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080978823360118984) (lf 999906875724562452) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2039929) (lf 1035935127282958366)) (node (node (lf 11363716797751741530148) (lf 1112496871911751728) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105784551419033653416149022) (lf 999889283538714660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926621089857) (lf 1135014320561684532))) (node (node (node (lf 1171471) (lf 1135033563021803622) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 936838887815544844) (lf 1581121) (lf 1581121)) (node (lf 110016382146554406048989228) (lf 129755660517446) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375425)) (node (node (lf 99517413531813) (lf 9150620983040286703660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 90169483231246) (lf 1925315) (lf 1925315)) (lf 1007733) (lf 3375481)) (node (node (lf 105015240155279) (lf 1112479277443743758) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 792723697592205338) (lf 14295916741) (lf 14295916741)) (lf 17114816731) (lf 1080971124227833896)) (node (node (lf 1515671) (lf 1112518863486812228) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 13153894442) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171700928) (lf 954868683447631936)))) (node (node (node (node (lf 1138823) (lf 1026930679290298440) (lf 1138823) (lf 1138823)) (node (lf 12416622761) (lf 1153057308252569680) (lf 12416622761) (lf 12416622761)) (node (lf 55531981545509) (lf 8707746005082144538672) (lf 55531981545509) (lf 55531981545509)) (lf 3326221)) (node (node (lf 10182981059645083369476) (lf 1116991671687872536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1859779) (lf 891820483057057804) (lf 1859779) (lf 1859779)) (node (lf 62129856897071) (lf 140753461313646) (lf 62129856897071) (lf 62129856897071)) (lf 3211601)) (node (node (lf 8486285992611741450374) (lf 9150593972437638709312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 936826793993306126) (lf 5436465223) (lf 5436465223)) (lf 2007157) (lf 107213658325016)) (node (node (lf 4362477609) (lf 129749620252692) (lf 4362477609) (lf 4362477609)) (node (lf 16711868617) (lf 753690) (lf 16711868617) (lf 16711868617)) (lf 141304358985967) (lf 1144021519279570988))) (node (node (node (lf 4630814725) (lf 1144030866671910996) (lf 4630814725) (lf 4630814725)) (node (lf 16980123821) (lf 882783596853706764) (lf 16980123821) (lf 16980123821)) (node (lf 1099004218327990436) (lf 130853695766576) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440927)) (node (node (lf 10404369013426299748362) (lf 8412499018511429255212) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8486430125394151096454) (lf 13959299084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372022478413690945710) (lf 3277151)) (node (node (lf 90067113590792198824411146) (lf 9372026976508780085344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165199) (lf 11006148628) (lf 13893165199) (lf 13893165199)) (lf 16980549845) (lf 131954482479128)) (node (node (lf 1080969475564880040) (lf 16577232932) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 137453853434066) (lf 96768029491236) (lf 137453853434066) (lf 137453853434066)) (lf 70927023808609) (lf 864790093830291508))) (node (node (node (lf 11275387012) (lf 1117015865977405536) (lf 11275387012) (lf 11275387012)) (node (lf 8523341855) (lf 130849265844236) (lf 8523341855) (lf 8523341855)) (node (lf 15906726115) (lf 122058944790596) (lf 15906726115) (lf 15906726115)) (lf 3391797)) (node (node (lf 15033958558) (lf 8855337969871575646252) (lf 15033958558) (lf 15033958558)) (node (lf 876635) (lf 936826793187508238) (lf 876635) (lf 876635)) (lf 141303419363537) (lf 3309933)) (node (node (lf 130304007577765) (lf 107764152565772) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 13288128532) (lf 5839167571) (lf 5839167571)) (lf 17249018101) (lf 1116999920575774750)) (node (node (lf 16443154597) (lf 98418102599728) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862871) (lf 122056797306916) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002337) (lf 900827140340645946))) (node (node (node (lf 783713206178758790) (lf 1135039056821846128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1581247) (lf 1071946878649925644) (lf 1581247) (lf 1581247)) (node (lf 139104127639781) (lf 1062963868517236816) (lf 139104127639781) (lf 139104127639781)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 9372062976718496792620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634058124478226382986) (lf 9529802766) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 111830139851395718072385586) (lf 3473785)) (node (node (lf 131404458745999) (lf 882803942785318926) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470535) (lf 1062939679260966938) (lf 52232641470535) (lf 52232641470535)) (lf 70926889492573) (lf 878297596391964716)) (node (node (lf 1564839) (lf 13288128563) (lf 1564839) (lf 1564839)) (node (lf 1585337444088922192) (lf 114355383959594) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 9482761497348356702400) (lf 1008911878976176192)))) (node (node (node (node (lf 1204363) (lf 1117002671837872200) (lf 1204363) (lf 1204363)) (node (lf 16711622825) (lf 14898937907) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418382426148) (lf 8191246178216592326704) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277077)) (node (node (lf 5838725143) (lf 8264916051025648255006) (lf 5838725143) (lf 5838725143)) (node (lf 97926681079912863791333380) (lf 13153894412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110620845065368920025317422) (lf 3342675)) (node (node (lf 1333091880732508196) (lf 9298239982621621616704) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 8781587005880947834894) (lf 6375989319) (lf 6375989319)) (lf 8121131061) (lf 107214061027352)) (node (node (lf 97318524526761) (lf 114361222430746) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950537) (lf 792723697592254500) (lf 16711950537) (lf 16711950537)) (lf 140204578824383) (lf 878307492130979886))) (node (node (node (lf 1105927) (lf 1080981571400237142) (lf 1105927) (lf 1105927)) (node (lf 2072749) (lf 999877188910170124) (lf 2072749) (lf 2072749)) (node (lf 13208400242012121219110) (lf 891820484533469252) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326245)) (node (node (lf 52228882915343) (lf 7822230229749414133804) (lf 52228882915343) (lf 52228882915343)) (node (lf 180325276262468) (lf 122052099670028) (lf 180325276262468) (lf 180325276262468)) (lf 62129856946225) (lf 3440993)) (node (node (lf 1417261) (lf 9298276037806919712880) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 344084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 991351) (lf 139647305891864)) (node (node (lf 483379) (lf 114361222430762) (lf 483379) (lf 483379)) (node (lf 12839492374438441861196) (lf 107763145932836) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 70927023611969) (lf 1008905281906409524))) (node (node (node (lf 13423149190) (lf 1035953271707844708) (lf 13423149190) (lf 13423149190)) (node (lf 17114341567) (lf 114354578210828) (lf 17114341567) (lf 17114341567)) (node (lf 68726792478821) (lf 8781713136357328388164) (lf 68726792478821) (lf 68726792478821)) (lf 3522869)) (node (node (lf 1017911383462019235) (lf 9371900847131911159852) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794253) (lf 882783596853805070) (lf 1794253) (lf 1794253)) (lf 141303419347121) (lf 3285391)) (node (node (lf 1433647) (lf 114361222430732) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1062963868517138452) (lf 14698602707) (lf 14698602707)) (lf 8523849851) (lf 878297596123529256)) (node (node (lf 466967) (lf 11811577904) (lf 466967) (lf 466967)) (node (lf 140202699579551) (lf 882802288551657514) (lf 140202699579551) (lf 140202699579551)) (lf 141304358904001) (lf 1026927929907249210))) (node (node (node (lf 7600842271574514024582) (lf 1144046255204073539) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1581241) (lf 114354578341900) (lf 1581241) (lf 1581241)) (node (lf 139104396091565) (lf 8781650092559614853200) (lf 139104396091565) (lf 139104396091565)) (lf 3260741)) (node (node (lf 1368103) (lf 9298023799943902789678) (lf 1368103) (lf 1368103)) (node (lf 7315529805) (lf 792711605917188110) (lf 7315529805) (lf 7315529805)) (lf 2007251) (lf 3219847)) (node (node (lf 1071961176731410574) (lf 1112511163281424398) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038163) (lf 130849266024474) (lf 14967038163) (lf 14967038163)) (lf 16980599021) (lf 878307491996762156)) (node (node (lf 2023591) (lf 114361222529104) (lf 2023591) (lf 2023591)) (node (lf 15101321425) (lf 1071971067906097194) (lf 15101321425) (lf 15101321425)) (lf 3318163) (lf 1035933476740448320))))) (node (node (node (node (node (lf 548899) (lf 1116999922857476160) (lf 548899) (lf 548899)) (node (lf 8120639541) (lf 13960110160) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 15972810794) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 1812111379) (lf 1144050657881211000) (lf 1812111379) (lf 1812111379)) (node (lf 17248559281) (lf 130849266024460) (lf 17248559281) (lf 17248559281)) (node (lf 9298240007368016167084) (lf 14898937948) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162443)) (node (node (lf 11745435815) (lf 9371972905825460846638) (lf 11745435815) (lf 11745435815)) (node (lf 7315628109) (lf 7674728318260832927758) (lf 7315628109) (lf 7315628109)) (lf 2023603) (lf 3359103)) (node (node (lf 3288719405) (lf 3422896148) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 11811553306) (lf 14430036119) (lf 14430036119)) (lf 2089087) (lf 1026927928967725100))) (node (node (node (lf 7158066364012550996100) (lf 1026937276360065108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16845889723) (lf 15973376110) (lf 16845889723) (lf 16845889723)) (node (lf 134706081079493) (lf 8707800048277673082928) (lf 134706081079493) (lf 134706081079493)) (lf 3522841)) (node (node (lf 153933305790484) (lf 9372026940224896368670) (lf 153933305790484) (lf 153933305790484)) (node (lf 8412670172895966150788) (lf 108857825738764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735727) (lf 3424599)) (node (node (lf 11879653543) (lf 9298239987019668127816) (lf 11879653543) (lf 11879653543)) (node (lf 7449731087) (lf 129751902421006) (lf 7449731087) (lf 7449731087)) (lf 7852564533) (lf 107215269134360)) (node (node (lf 106114751766697) (lf 2023450) (lf 106114751766697) (lf 106114751766697)) (node (lf 136354475966664) (lf 1062939679261016100) (lf 136354475966664) (lf 136354475966664)) (lf 9408965512754617893054) (lf 1035935128356700206))) (node (node (node (lf 1368199) (lf 1026943869671735392) (lf 1368199) (lf 1368199)) (node (lf 4362592287) (lf 1744994316) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 114362363281476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195179)) (node (node (lf 14966579343) (lf 8265006130714777223212) (lf 14966579343) (lf 14966579343)) (node (lf 14027399365) (lf 1071978764487606284) (lf 14027399365) (lf 14027399365)) (lf 70926084186161) (lf 3539301)) (node (node (lf 59926403964965) (lf 98415820259340) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901350691461298487368) (lf 11811553300) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 2089207) (lf 878307491057238046)) (node (node (lf 1466531) (lf 2023466) (lf 1466531) (lf 1466531)) (node (lf 69825498701855) (lf 114360215797796) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525313) (lf 1080971125033140276))) (node (node (node (lf 352267) (lf 1144039662764933220) (lf 352267) (lf 352267)) (node (lf 17114325167) (lf 792723697592205324) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 13288308806) (lf 68727060930605) (lf 68727060930605)) (lf 3359035)) (node (node (lf 55528894341157) (lf 8855464070661142249516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925327) (lf 7231862345302922264590) (lf 1925327) (lf 1925327)) (lf 1085498367919390896) (lf 3359091)) (node (node (lf 91277957943850287122137102) (lf 2023436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 15972810772) (lf 51132995510293) (lf 51132995510293)) (lf 16980599003) (lf 1008913530189774888)) (node (node (lf 1515699) (lf 1112503470323793988) (lf 1515699) (lf 1515699)) (node (lf 9371954918370892693662) (lf 1062946276330831914) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303956119745) (lf 1144021520219095098)))) (node (node (node (node (lf 1204357) (lf 1144021520621748288) (lf 1204357) (lf 1204357)) (node (lf 3825541145) (lf 1071971067906097203) (lf 3825541145) (lf 3825541145)) (node (lf 15772442787) (lf 882802290162434096) (lf 15772442787) (lf 15772442787)) (lf 3244301)) (node (node (lf 115460667523219) (lf 1008900880973791256) (lf 115460667523219) (lf 115460667523219)) (node (lf 1614019) (lf 96763197653004) (lf 1614019) (lf 1614019)) (node (lf 9298240007367613317292) (lf 129757271130206) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293515)) (node (node (lf 15503515811) (lf 8855464075059188760628) (lf 15503515811) (lf 15503515811)) (node (lf 15906513101) (lf 7674737325460087685134) (lf 15906513101) (lf 15906513101)) (lf 1859795) (lf 3506559)) (node (node (lf 7583703087) (lf 108856349188116) (lf 7583703087) (lf 7583703087)) (node (lf 16711868629) (lf 999913472794427418) (lf 16711868629) (lf 16711868629)) (lf 115457138711704186634747998) (lf 1116999921515298860))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 2072763) (lf 78066667864076) (lf 2072763) (lf 2072763)) (node (lf 1099008066820260036) (lf 122057602613296) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293467)) (node (node (lf 153935386189844) (lf 6862972516317008347180) (lf 153935386189844) (lf 153935386189844)) (node (lf 127008023060679) (lf 1071965570347876364) (lf 127008023060679) (lf 127008023060679)) (lf 8855513644349823500462) (lf 3277149)) (node (node (lf 12416589993) (lf 8855464099248444571744) (lf 12416589993) (lf 12416589993)) (node (lf 14027448463) (lf 792723697592205332) (lf 14027448463) (lf 14027448463)) (lf 16712114389) (lf 125357412614168)) (node (node (lf 864788446912544936) (lf 936847139790258212) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 7674638258362913259556) (lf 6376087579) (lf 6376087579)) (lf 70927023841377) (lf 1135014320159031342))) (node (node (node (lf 13355835527) (lf 1080987065200279648) (lf 13355835527) (lf 13355835527)) (node (lf 8523341883) (lf 6174179340) (lf 8523341883) (lf 8523341883)) (node (lf 8255299691) (lf 999906875724759108) (lf 8255299691) (lf 8255299691)) (lf 3326251)) (node (node (lf 1843359) (lf 8265042159511796252716) (lf 1843359) (lf 1843359)) (node (lf 876621) (lf 1071986461069115404) (lf 876621) (lf 876621)) (lf 141303419363565) (lf 3178861)) (node (node (lf 59926672416781) (lf 12012830732) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080987069898670284) (lf 13153894420) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1693423836756623476) (lf 1080950781316562974)) (node (node (lf 11363716797751741530132) (lf 1112497971423395888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 105785658228184424664121374) (lf 11006607396) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926620958785) (lf 1144021519816441908))) (node (node (node (lf 3154370575) (lf 1144040762276560998) (lf 3154370575) (lf 3154370575)) (node (lf 1441187619047669808) (lf 90166127788044) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 110016824881924623630434348) (lf 130855172161606) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408193)) (node (node (lf 125905692598437) (lf 9150666019036560490540) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925339) (lf 792711602964348942) (lf 1925339) (lf 1925339)) (lf 958547) (lf 3408249)) (node (node (lf 131404458762415) (lf 135799215833102) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416773) (lf 936838887815544858) (lf 16443416773) (lf 16443416773)) (lf 17114816699) (lf 1116999921246863400)) (node (node (lf 2023609) (lf 1071964475467087940) (lf 2023609) (lf 2023609)) (node (lf 70925010329681) (lf 1062957271447273514) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506747171569856) (lf 954870336271843392)))) (node (node (node (node (lf 1204359) (lf 1035937878545055816) (lf 1204359) (lf 1204359)) (node (lf 16711622837) (lf 122052099670067) (lf 16711622837) (lf 16711622837)) (node (lf 59930162274341) (lf 8781532981377116962864) (lf 59930162274341) (lf 59930162274341)) (lf 3211535)) (node (node (lf 1237015) (lf 1144046255204073496) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 936856480001851404) (lf 1613893) (lf 1613893)) (lf 69826572574767) (lf 3244369)) (node (node (lf 1384489) (lf 9371954901322555981888) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 8191291195521168441358) (lf 6376005711) (lf 6376005711)) (lf 8389599349) (lf 94567328481304)) (node (node (lf 62126769446953) (lf 3422896154) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101239497) (lf 14898937882) (lf 15101239497) (lf 15101239497)) (lf 141304358985919) (lf 878300895061114926))) (node (node (node (lf 1351813) (lf 1008923977362178134) (lf 1351813) (lf 1351813)) (node (lf 2072769) (lf 891790796242665484) (lf 2072769) (lf 2072769)) (node (lf 9003074083391570215076) (lf 140749300564016) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789)) (node (node (lf 85232590957989897410068490) (lf 8855220876281263800364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466157489704943750) (lf 1062963868517138444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1974385) (lf 3318163)) (node (node (lf 90068884478223274941366282) (lf 9372063005305799114848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1062939679260966932) (lf 16040845519) (lf 16040845519)) (lf 16980549813) (lf 136348770959384)) (node (node (lf 1080969475564863656) (lf 1062947929356861476) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725987057749) (lf 8707655926492527198244) (lf 68725987057749) (lf 68725987057749)) (lf 70927023808577) (lf 878307492533633076))) (node (node (node (lf 13422870660) (lf 1135030264486920288) (lf 13422870660) (lf 13422870660)) (node (lf 12953575611) (lf 90162369609740) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 129755526299716) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 2885984291) (lf 9371846803936382615596) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855844362) (lf 78071499751438) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 141303419363505) (lf 3342701)) (node (node (lf 15906250925) (lf 135802839924748) (lf 15906250925) (lf 15906250925)) (node (lf 102157552558725185994768402) (lf 114355383959572) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17249018041) (lf 1135014319085289502)) (node (node (lf 1098979476296319140) (lf 135801497944112) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862863) (lf 129753378816036) (lf 140202833862863) (lf 140202833862863)) (lf 141304358969585) (lf 954870335869190202))) (node (node (node (lf 927828394254614662) (lf 1135039060579942512) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953575601) (lf 96760244813836) (lf 12953575601) (lf 12953575601)) (node (lf 139104396091621) (lf 1071971067906195536) (lf 139104396091621) (lf 139104396091621)) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 9372080991117006307372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 7231916388498450808846) (lf 1679437) (lf 1679437)) (lf 2023669) (lf 3506553)) (node (node (lf 855780697969049742) (lf 936847138313863182) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12618104422856248672278) (lf 1071946878649925658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14020102025499227619436) (lf 878300894926897196)) (node (node (lf 1564823) (lf 13289021510) (lf 1564823) (lf 1564823)) (node (lf 15101321425) (lf 999913472794427434) (lf 15101321425) (lf 15101321425)) (lf 3162371) (lf 1008913531800387648)))) (node (node (node (node (lf 1335435) (lf 1135017070347386952) (lf 1335435) (lf 1335435)) (node (lf 1116998273120764072) (lf 14899634270) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 13134604253569890156580) (lf 108863462883376) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375385)) (node (node (lf 10671546515) (lf 8412490003615593103390) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943859833552900) (lf 1062957271447273484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 110621361578709332567638062) (lf 3391829)) (node (node (lf 1333096279248805926) (lf 9372026958916594040896) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 7449731143) (lf 9445669792535699652622) (lf 7449731143) (lf 7449731143)) (lf 8389566565) (lf 107214463729688)) (node (node (lf 132503030849709) (lf 135803645329434) (lf 132503030849709) (lf 132503030849709)) (node (lf 123159665344712) (lf 882795691481841700) (lf 123159665344712) (lf 123159665344712)) (lf 9445881521099734106334) (lf 954870335063883822))) (node (node (node (lf 2617368583) (lf 1117010364661170262) (lf 2617368583) (lf 2617368583)) (node (lf 1135012671697354924) (lf 9529573388) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1108016365720846534) (lf 108864805060676) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375401)) (node (node (lf 10551960982613777367054) (lf 8264952087519248678956) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512069) (lf 753676) (lf 13490512069) (lf 13490512069)) (lf 70926084202577) (lf 3490145)) (node (node (lf 26941055131685) (lf 9372063014101892137072) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 129749620178964) (lf 1712209) (lf 1712209)) (lf 1040503) (lf 139651063988248)) (node (node (lf 417827) (lf 135803645329450) (lf 417827) (lf 417827)) (node (lf 12839492372788973043788) (lf 8707745998485074772004) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 70926889590897) (lf 1008913530995081268))) (node (node (node (lf 13423149188) (lf 1080989267981631588) (lf 13423149188) (lf 13423149188)) (node (lf 12819325103) (lf 213004) (lf 12819325103) (lf 12819325103)) (node (lf 59930565189677) (lf 8191291226307494019142) (lf 59930565189677) (lf 59930565189677)) (lf 3359031)) (node (node (lf 1351717) (lf 8855446056262632734764) (lf 1351717) (lf 1351717)) (node (lf 1925325) (lf 936826793187557390) (lf 1925325) (lf 1925325)) (lf 132507057660081) (lf 3309935)) (node (node (lf 26941189349391) (lf 135803645329420) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 1153035862406725652) (lf 14698569875) (lf 14698569875)) (lf 8389615675) (lf 878300894658461736)) (node (node (lf 417831) (lf 12013928496) (lf 417831) (lf 417831)) (node (lf 9371954918371161194702) (lf 891809487940616234) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358772929) (lf 1035935129162006586))) (node (node (node (lf 3288457229) (lf 1144046259834699888) (lf 3288457229) (lf 3288457229)) (node (lf 1581233) (lf 6174359564) (lf 1581233) (lf 1581233)) (node (lf 139104127590605) (lf 129756331606096) (lf 139104127590605) (lf 139104127590605)) (lf 3293509)) (node (node (lf 3154452519) (lf 9371810776238875213870) (lf 3154452519) (lf 3154452519)) (node (lf 5436448781) (lf 8191147080333092323342) (lf 5436448781) (lf 5436448781)) (lf 2007219) (lf 3375485)) (node (node (lf 8781505959783715618958) (lf 9529876494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134471) (lf 882802288551657498) (lf 14430134471) (lf 14430134471)) (lf 17249050869) (lf 954870334929666092)) (node (node (lf 9076653869361316282518) (lf 135803645427792) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821471) (lf 753706) (lf 17248821471) (lf 17248821471)) (lf 3326211) (lf 1035935129564659776))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135012668542779456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362543145) (lf 13959618640) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 17180917802) (lf 15504023779) (lf 15504023779)) (lf 3383707)) (node (node (lf 5570207763) (lf 1144052856904466556) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 882802288551657484) (lf 1597507) (lf 1597507)) (node (lf 8855504637150434525356) (lf 15838576732) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195211)) (node (node (lf 11342766215) (lf 9298239972726016966702) (lf 11342766215) (lf 11342766215)) (node (lf 6241755149) (lf 882783598464761870) (lf 6241755149) (lf 6241755149)) (lf 2056419) (lf 3383707)) (node (node (lf 35737416622121) (lf 96760446189588) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 936856480001851418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023824991) (lf 1035935128222482476))) (node (node (node (lf 1089541) (lf 1035944475614822484) (lf 1089541) (lf 1089541)) (node (lf 137451705688242) (lf 16577839214) (lf 137451705688242) (lf 137451705688242)) (node (lf 134706081079461) (lf 8781587024572645507120) (lf 134706081079461) (lf 134706081079461)) (lf 3162395)) (node (node (lf 1261038683667218452) (lf 8412490009113151242280) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1630279) (lf 999907975236206604) (lf 1630279) (lf 1630279)) (lf 140203773452463) (lf 3490135)) (node (node (lf 101716705222821) (lf 9372026963314640552008) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027448519) (lf 130851414065166) (lf 14027448519) (lf 14027448519)) (lf 7852433461) (lf 116561319460888)) (node (node (lf 132503030833321) (lf 130849266098202) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376104027) (lf 1071946878649974820) (lf 6376104027) (lf 6376104027)) (lf 2105473) (lf 1080971124630487086))) (node (node (node (lf 1630343) (lf 1026943873429831776) (lf 1630343) (lf 1630343)) (node (lf 8523358271) (lf 96760244633612) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 8707800059272789360708) (lf 7449976939) (lf 7449976939)) (lf 3244331)) (node (node (lf 14966841503) (lf 8412580083304722071596) (lf 14966841503) (lf 14966841503)) (node (lf 1646789) (lf 15838576652) (lf 1646789) (lf 1646789)) (lf 62129722499121) (lf 3359079)) (node (node (lf 59926403964941) (lf 135799215603724) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353737) (lf 936856480001851412) (lf 132506252353737) (lf 132506252353737)) (lf 2023655) (lf 963857191004717086)) (node (node (lf 1466515) (lf 129754385449002) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 8707800041680603316260) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241) (lf 1116991672963498036))) (node (node (node (lf 1171595) (lf 1080990367493259366) (lf 1171595) (lf 1171595)) (node (lf 17114325151) (lf 882795691481792524) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 122059079008326) (lf 68726792429613) (lf 68726792429613)) (lf 3440955)) (node (node (lf 88255274378863047984037892) (lf 9150611975841031946284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695883) (lf 7674584203072756809742) (lf 1695883) (lf 1695883)) (lf 1153054011731607728) (lf 3391859)) (node (node (lf 97318524477583) (lf 129754385448972) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 1071986461069115412) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980598971) (lf 1026927928699289640)) (node (node (lf 1564857) (lf 13154803780) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 936856480001851434) (lf 1843297) (lf 1843297)) (lf 141303419248833) (lf 900825487919087680)))) (node (node (node (node (lf 1335429) (lf 954873085252239432) (lf 1335429) (lf 1335429)) (node (lf 8120639529) (lf 1071971072536854608) (lf 8120639529) (lf 8120639529)) (node (lf 8634112179769926238370) (lf 8191237171017337569328) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260685)) (node (node (lf 46732801155093) (lf 1026915279751708696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630403) (lf 11811553292) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 130857722298476) (lf 1957999) (lf 1957999)) (lf 3342667)) (node (node (lf 11745419399) (lf 8855337980866691924032) (lf 11745419399) (lf 11745419399)) (node (lf 15906480325) (lf 8191246159524894654478) (lf 15906480325) (lf 15906480325)) (lf 1859763) (lf 86870746972184)) (node (node (lf 4362477613) (lf 114361222430740) (lf 4362477613) (lf 4362477613)) (node (lf 15101255881) (lf 13959299098) (lf 15101255881) (lf 15101255881)) (lf 115457138711704186634747966) (lf 1135014320024813612))) (node (node (node (lf 2483200005) (lf 1117009268907638868) (lf 2483200005) (lf 2483200005)) (node (lf 1581237) (lf 78067070517260) (lf 1581237) (lf 1581237)) (node (lf 1099008066820260004) (lf 8781650074967428808752) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326235)) (node (node (lf 10404224882845061103626) (lf 7084333445201925619756) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8486466157489772093634) (lf 114355383959564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9372026984762365821102) (lf 3342685)) (node (node (lf 828759099802173604) (lf 9150666047623862812768) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972615) (lf 882795691481792532) (lf 14966972615) (lf 14966972615)) (lf 16712114357) (lf 126456924258328)) (node (node (lf 1080961229026328744) (lf 1112503468176310308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967070931) (lf 792723700545093668) (lf 14967070931) (lf 14967070931)) (lf 70927023841345) (lf 1144009971319988270))) (node (node (node (lf 13490266247) (lf 1080987068958376032) (lf 13490266247) (lf 13490266247)) (node (lf 4228243487) (lf 163852) (lf 4228243487) (lf 4228243487)) (node (lf 7449960491) (lf 13154091076) (lf 7449960491) (lf 7449960491)) (lf 3440943)) (node (node (lf 15101075615) (lf 8412616112101741101100) (lf 15101075615) (lf 15101075615)) (node (lf 647235) (lf 792711602964168718) (lf 647235) (lf 647235)) (lf 132507192107217) (lf 3244397)) (node (node (lf 59926403915789) (lf 98418102239244) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898670280) (lf 936857579513495572) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 13872528070710259515448) (lf 1080971123556745246)) (node (node (lf 93091568007182266614972436) (lf 936847140595564592) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 105785658228184424395685918) (lf 1062939679261425700) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926084087873) (lf 864793392365174842))) (node (node (node (lf 81605370723245044522893318) (lf 1117024658312331376) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1441222253865320504) (lf 11006148620) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 110016824868412175078228012) (lf 999913472794525776) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3440961)) (node (node (lf 125906229469349) (lf 9298239971626505338924) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794187) (lf 882783596853936142) (lf 1794187) (lf 1794187)) (lf 958515) (lf 3424633)) (node (node (lf 131403519221903) (lf 806241099852414990) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154714497220) (lf 90166127788058) (lf 134154714497220) (lf 134154714497220)) (lf 9372081034554964132026) (lf 1135014319756378152)) (node (node (lf 1564851) (lf 936857586157355078) (lf 1564851) (lf 1564851)) (node (lf 70925010313297) (lf 1071964470836232234) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506746634698944) (lf 963875882702389312)))) (node (node (node (node (lf 1335431) (lf 1080973874818842696) (lf 1335431) (lf 1335431)) (node (lf 12953526441) (lf 753715) (lf 12953526441) (lf 12953526441)) (node (lf 64328208785445) (lf 7674737344151785357360) (lf 64328208785445) (lf 64328208785445)) (lf 3326223)) (node (node (lf 2080579607) (lf 7379472335485979164702) (lf 2080579607) (lf 2080579607)) (node (lf 55531042054213) (lf 107758314094604) (lf 55531042054213) (lf 55531042054213)) (lf 69826438291503) (lf 3293521)) (node (node (lf 10920724719606218145828) (lf 8855464081656258527296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449747535) (lf 114358739402766) (lf 7449747535) (lf 7449747535)) (lf 8121131109) (lf 107213926793240)) (node (node (lf 7583703081) (lf 98418102239258) (lf 7583703081) (lf 7583703081)) (node (lf 16711950549) (lf 15838576666) (lf 16711950549) (lf 16711950549)) (lf 141304358887615) (lf 878304193596047406))) (node (node (node (lf 1613957) (lf 1026938375871692886) (lf 1613957) (lf 1613957)) (node (lf 1482925) (lf 936826793187459084) (lf 1482925) (lf 1482925)) (node (lf 1099008066820014244) (lf 8781713125362212110384) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227941)) (node (node (lf 1302559) (lf 9150368781461153497132) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1071971067906097164) (lf 1646665) (lf 1646665)) (lf 70926084202605) (lf 3342687)) (node (node (lf 90068884532266470469812234) (lf 9150666049822886068324) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14966972559) (lf 107756703268884) (lf 14966972559) (lf 14966972559)) (lf 16443547861) (lf 136352529055768)) (node (node (lf 1466419) (lf 98418102239274) (lf 1466419) (lf 1466419)) (node (lf 105181121531399715726983244) (lf 7674728330355460833316) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70927023743073) (lf 954870335466537012))) (node (node (node (lf 109962438164612) (lf 1144037459983581280) (lf 109962438164612) (lf 109962438164612)) (node (lf 12953575599) (lf 2818785292) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 130855037943876) (lf 16846282987) (lf 16846282987)) (lf 3473717)) (node (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 1695949) (lf 9529622542) (lf 1695949) (lf 1695949)) (lf 132507191877809) (lf 3211631)) (node (node (lf 15906218149) (lf 108856349188108) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 999913472794427412) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664) (lf 1144001176099864606)) (node (node (lf 516153) (lf 999897535378866224) (lf 516153) (lf 516153)) (node (lf 140202833862815) (lf 130852890460196) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969569) (lf 1008908580441292858))) (node (node (node (lf 927837190347636870) (lf 1144046255204073483) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 17248559295) (lf 107756703268876) (lf 17248559295) (lf 17248559295)) (node (lf 132507057823917) (lf 122059750096976) (lf 132507057823917) (lf 132507057823917)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 8412580084404233699374) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436448837) (lf 7305703364793423233038) (lf 5436448837) (lf 5436448837)) (lf 2056437) (lf 3539321)) (node (node (lf 1071961176731410598) (lf 1112503466699915278) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104419007622332438) (lf 344090) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14020102025499227619420) (lf 878304193461829676)) (node (node (lf 2023615) (lf 16577511494) (lf 2023615) (lf 2023615)) (node (lf 17248821471) (lf 13959299114) (lf 17248821471) (lf 17248821471)) (lf 3227907) (lf 1026926277485690944)))) (node (node (node (node (lf 1597579) (lf 1144024269602144328) (lf 1597579) (lf 1597579)) (node (lf 34638576050203) (lf 16577708126) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497681093) (lf 936845485690978352) (lf 130307497681093) (lf 130307497681093)) (lf 3408153)) (node (node (lf 10671546503) (lf 8855211861385427648542) (lf 10671546503) (lf 10671546503)) (node (lf 7822338331541218279556) (lf 1071964470836232204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 110621361578709332299202606) (lf 3490133)) (node (node (lf 1333096279248805924) (lf 9298276011418640646208) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 5302181903) (lf 999877188910809102) (lf 5302181903) (lf 5302181903)) (lf 8389566549) (lf 102263909990424)) (node (node (lf 106114751783081) (lf 6174433306) (lf 106114751783081) (lf 106114751783081)) (node (lf 136354475983060) (lf 936838887815594020) (lf 136354475983060) (lf 136354475983060)) (lf 9445881521099734106302) (lf 963877534318641198))) (node (node (node (lf 4764852231) (lf 1117010368419266646) (lf 4764852231) (lf 4764852231)) (node (lf 1564735) (lf 1062927584632881164) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 8707755023276515573828) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424553)) (node (node (lf 10671546511) (lf 8412526040109193527340) (lf 10671546511) (lf 10671546511)) (node (lf 14027399367) (lf 129749620588556) (lf 14027399367) (lf 14027399367)) (lf 70926084202545) (lf 3514795)) (node (node (lf 26941055131661) (lf 9372081028500401651824) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223433) (lf 882802288551657492) (lf 6510223433) (lf 6510223433)) (lf 974951) (lf 878296495940796446)) (node (node (lf 417811) (lf 6174433322) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 108862657576996) (lf 1826911) (lf 1826911)) (lf 70926889590881) (lf 1026927929504596020))) (node (node (node (lf 106507) (lf 1117018061242564708) (lf 106507) (lf 106507)) (node (lf 12819325087) (lf 129749620047884) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478765) (lf 114362497499206) (lf 68726792478765) (lf 68726792478765)) (lf 3424567)) (node (node (lf 29140078370853) (lf 9150593961442522431532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679499) (lf 9529671694) (lf 1679499) (lf 1679499)) (lf 141303419117745) (lf 3342703)) (node (node (lf 61026184060971) (lf 417804) (lf 61026184060971) (lf 61026184060971)) (node (lf 8043744303020015894674) (lf 753684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523833403) (lf 878307491728326696)) (node (node (lf 516135) (lf 16577331248) (lf 516135) (lf 516135)) (node (lf 8265145767599913156766) (lf 936845484885409834) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751857) (lf 1116994971498381370))) (node (node (node (lf 5435940877) (lf 1135043454868357240) (lf 5435940877) (lf 5435940877)) (node (lf 2105537) (lf 122052099260428) (lf 2105537) (lf 2105537)) (node (lf 139104127590573) (lf 130855843250256) (lf 139104127590573) (lf 139104127590573)) (lf 3342661)) (node (node (lf 6912548903) (lf 8855446057362144362542) (lf 6912548903) (lf 6912548903)) (node (lf 6241755205) (lf 96766553096206) (lf 6241755205) (lf 6241755205)) (lf 2056439) (lf 3391869)) (node (node (lf 1071961176664227982) (lf 12013649934) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134423) (lf 891809487940616218) (lf 14430134423) (lf 14430134423)) (lf 17249050861) (lf 963877534184423468)) (node (node (lf 1515577) (lf 999913478498795600) (lf 1515577) (lf 1515577)) (node (lf 17248821457) (lf 129749620588586) (lf 17248821457) (lf 17248821457)) (lf 3416479) (lf 1080969473014235200))))))
set_option maxRecDepth 524288 in
private def p20194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c11046018e6a063c3a380ab0c421804337826d048e09143ab47b3820a05d43c8c1e7025d1cee13181748d531aa43c847358e6a16d439d478b959e2d0c03f8a468ef301b465080bd0fae1a923a8ca9b161201fc622474d85e2007c00e81c10a6a1f1c2c142218b6a1aa43d987cf0f3207342af81310caa088430086668e63308c60e82b91821181e30384ea8d531de42da878a85bf0424220418b89d60bc416f818b01a21ffc35483970a660e5443785b510f215842c1823b090e0fe42b085450b4221440f781f310bd1aa60c5882909d603443ff80cd04721d3439887c30412025c293808f11051a86336826c8c0f0e54699437784ae215a0c5c18b01a213aa0c5c18b09d6337416f801f001634bc401853b0b62202c2a28561193e1d0c35484f90a2614cc29a85310fd61ecc15287f7040a154437586070d421d442d0885103e6110415383770fde0e3c3f38723052e1ea60478b4c86ef026c1a983768ea30efc1e98d170fdd1aa62b085450d52079c1fc85a08d5315842a282f105be1aa41fc85a110a207bc0f98cec8d530fe41ca801f00360bbc1c7835f0ac2151417882df0b422064428418b89d63374177801f0036172c3f985450ac2196c66987df04821d441ca838f105a1cd441e835f041202642a0835307f2168442881f304ca1ea4651818b09f2110415386a906ed328e2a2856105e20b7c2d0885103ce20660f781f30a22101c2b08ce10b051d462a28cd30ac20bc416f8ca302120fe42d081e703de099c3a8881919db160c42f8ce1890e055c670812e90bf0b9c00f8013080e33dc288837d0561206640c82df00ce007c00585330a6220b414f885f052e2e2458480bb18a533a611d848699470fe4428c5610a8a0bc41738850910733b40e647f38b72172c66e8d2f110513ae66e84eb046a34bc3f94857820a067c0ba48458a8633a2275c23509d51f5e37886328f030b9c16f85ff85920d22275ccdd1a5e215c2b0865b0fae06ec27582390f0234d42ff47c78a2211d420747bb825210c2329c101037614ec3d987990e461d0c102806d0492025c0b245ff8ca617343fb85ff0f65194e3dd88450bff146c0728d2a89d708e466e8d2f046a019c42b8d310f521f1c40182010486215c2b0823b045a1e2c3eb818304da19ac33686070bfe19943298ca309d6325c42f8d358a6211d42c14d2b9a56343e29d82051a1d34ce009800b00a934c613284a5020a05fa3ebc7df0f9e17343eb4d2f8a86334e10d8ce890a31684694884d84ca12b23f9c7f3109a21bc2e687fe8fe7214466985c90fe5334e2e585cd1099215e42b8cd28aaf150c10d85569a5b150c2ab4d2b8f7617343d948738a761464650855110e61a8268bc09b1941215e68b88568cb7098469046058c0a196a0e6c1b9039934a62a285610b39349e380869c9a4b34640544d23811e08e43d9465d83c6154432e88738e0e1baa403c8070b8216f43ff480790e6172c40346418dc61902690c1c30ada089a3a3c099012e1d1a42bc80b0b9a215a68fc66f0ddf1bc43774d1d80da05923c0c23504761e0268dc0ab1a33180c37a4d178b6616d43f94d15894a05e2689c6410dc61bca3c0c7790b9a1e02688c20f0a7606e428d80df1a1f15440e58d0d99e61bb2685c53108ea10b428385828d531aa41368d098c0a19c2683c2b700ad33ae1368ceb0155341637886209a07078c32e86071a031874055452f8a8614ac67b81e90aad08562a1852f042a155a67fc08f015133f6380861e8dcb181c37284f299f7186c30e4cf999e6187a67bc407088133d63368cf38e02194a678c56d0b4133be303865d03c518fe33786f10c7d1b1e38386c699db194c2ff861f014d32ce0f18cb30c3933ae31086f10cdd33a6294855699cf142c0fe4ce586f603040514ce387360162670c56102aa160a428c8030b9e2142311c0a303f9180e301862299bf070c2a2856d0a2107560e081d497cb304c2b98c0c94eb337c5f2814f14e9337e0a1814515212ed62ae822183760882532cbb514ca2e6e0a38b9a99bb004c00580528c371c1c350417b8ac2167a0bcc17903e605ea21bc6db0c35102e121827103c632cc335410d8a8e0434205843e886310c427c8436995b0b540348cad0d09336e48a89330b9624d266cc919127616bc49e4cd78a6e10b266ac5dd04b616821c0c381056119e6367864f8dd219e21bcc54106f105960b281e30c9e1bc432f42b3851e0aca669c88310a216ec4014cd1842e034a667c109088533360338076826b019409a4ccb8df2190a664c3bb198f183c662c6db0d59330e14484150535192e1448301082a00cc14d45fb8bf6192a660c45105e518e635a8638997f0ebc28846458df6191265ec42f099e10fa65dc44f02be04d2340c6f90d0132e625d846a996f11242354cb583c61944659c7070cb932c60948056995f190c656c6f90c1132ae18684cf06560d2a64fc2670ac2327a654c6f90c4d329e36986b50c2118de3748636994b0cb403b435185ba0b941a4434f869e0b5c1a84577876a147c2bb46bd8d7e1af2651c241037604c41104ca186a60dd264fc54507ae174c2d04c9d8a8e04240fe40f1867201ea074c0e901e20092253c545094e326e08884449933042421f441b880a106a64bc201037203940e54c95880a10ea2a6c53b0a99224e1008209112523ae29d853f11d5) (ReplayFast.packedGroup 6 0x33b600b80f68c7b33bc31e811c99c304140bb4cdd84ba05f266ac0bb09d5334e10b812e999f031419b871e99970ce4025870f0e3d1bee19c86fa997b0bc414d4cbb88aa114c2884ca7810a181a3fdc143089e03543fd4ca5889e1a12651c28d061e0bca64cc2ff193132861998ccc99370b1c02a42bd806e0af264cc365053105c60a98170992f100c2f94c9585ae0b942434c6980ea01240fe4acf88a213442434a478af20b52382c0350e09217e1d6885e91271154229888386d60db428846f1875202ca0b8c03509a204a40b886f1036921fe15b8054854b03d400b805285430c3c212848b0a660a9201cc30f007210a416382a0905b20b44284879882a03542378723026919e6018867890df0214180828900c6112442fc2d50af202c242bc09d013e0092428c085016120f61828573098a11c222dc45b0779117e1b28031060a117c22e83bd0d5a0d52416c62706a9005600a80549053035409a48198752197a15ec2bd1017011c02a40058c8a0184224815d0d0a001409a4807889203542fe868e8fff1ffc09a480380ee014a33cc46b0cf20d523ffc64d0d1d1fee0b181348fef0af402a470580821c12215c28509aa06ca211c2c700b50dce014806886c7108c215851086ab0d9414e408786c60dcc043835489371ad424d47f3806e011c15e80568ef30ea404280b28eaf00d43824707825206d2382c12900a51c0614280d28dff09d43bc46fb82de333237cc3ad09d51bc63bc80528dd30cc415846e782de0ce403c46e3824a04b40fe46c38666013403a40f180ce03c2360c04100a9101e2038cbc89d700a427546bf8a36343a303c0630c0d0e0629f8704865f0cbc1c0413380ca04ca09bc065026d10ee29f843a85330a2414c413980ca04e2358c06519750a76144829c85370a2414d43758a820dd22c8c5411941153e29d854e8aa314ec2a8453d8a7a16422c6c53d0b19163e29e858e816b018c05a40af80c602ba059c063016502c603180b0839706e40e541cf8372073a037c06100dd0aae14582aa80d3017c03446738dce19a618987568c4b19cc31245f98de217e22fec6690bf91936334864c8c7719a431d462f8cd218ba30bc6690c2d1a1637d86848d4f1afc353469f8d7e1a7a34dc6e30d8513ce38084f28d1b1c0437f468b8e021b02318c7070c6117de37485f68cbf1be432f45f58df217d2344c6f90d610d5634d835485ab1a2c16a46878d120b52342c68705a9198634682d48cbf1a1416a41e38cc2078a2fcc65f03c5001e2fc80068bfb17f400345f78bee001a2fac5f5000d1fbe01b82a085bf151c16f417b8a8a05ea3f5c54719ed1f9e2a28cd48fbf151c66742b5851e0ad2157c28f055d01ce033807280f7019c03d459d8a8a1672113c20b1125070e0e182268b4b15142d2459f8a8a167a14fc28d053d168e2a285a2811b071c04644418a8e11023ebc547193511162a38444887b151c21e47cf8a4a325a3e3c547193110fe2a3843e8887151c22142b1851e0ac2207c293081d0a9614682a485470a3415142a1851a0a8206dc1c501b501d603380748c57019c65243878a920e1a025c33900951416282862a8f870cb438f46dd8bbe34ba005c5a700151b6e24e83cd0db21ace36d86b289d7017c04284eb00d11ad635a86dc8da7017c22481470da51e062c4849c8ef30a0403bc04300ed05c613a816d036501de02281fc80bb19e4235405b80b6002402e404b80ce012c0b880768dcf1de418d831d18f518b62fd862c8cc7078c33986628c170a34185829e85a31bec30542cf8fea20342d98804859700c416882cf05960d941de82990d5b1ab436d867a8c871e0432146cb8de21b2a279c6e709e51ece00b80f48f33005c07946198dd21862313c6270f031be433a46a58de21a9203cc06700f11de63ab8c61064231723abc317062a31a234eccfd0d391d36164834e8e8f2a8c03e8b0c8e8700d4095805c8e6b0a4c288472399961b32309c6690c2509de13b80d28e3f019c02080748c5707c4287843e8af31b6c31542838af215f4288427784ee0a0c0fe4719838e07140124715994e11b2078c0f10e1f02fc06181fc8e0b03fc64a46d3861200a40348ca708d50f9635a86d287c30f9417183e08e0715141308cf08b4315142d046a9900e200c43f85c510dd1a3e34782d48cff1804349467788021e02338ccf5039919961d1839d0baa195629685568ca7085c02942238376088a310c7070e09181e1d680bb0161180637d867689d702c41afcca90c110bc630986690cfd0bbe35886f90d2108fe29f8c94844319c4339870283171bc432a401f811e073200ec7070cc9002e6998cdd09d6062c30380d107f234bc177801f00360e3c1af800b0342069c00e86a9019a088439a82090c01088640187230e861fbc3f5880b0f3214ec3a38253078e1de200ec1a70342060469785450ac2196c64f8d2909421684247874d047e088400e88030f321f3c32987fa8443019c38787190e3e1c54036813115e50076104874719d5002e303801f00360bbc275838f06be062c66e840107f2007400584e709d211d423d82210a8a158425085a10e9a079c0f980f9025d088627580cd0316337420084e908f611d4273838f0c0e034469786a905e20b9c033801d001608e411680f90f6612cc084812f03fe180440187230e861fac40585191a46)) (q (ReplayFast.packedGroup 6 0x343469343df87060f7a6f4c5250399379e0808493047d236610888d89bcb02640554de3880617b26f0c0a10191377e38586ef0a99157604c80a68443082c28a855d04de08842ba4ddd8a36072a570c14715c1376e1d484ea9bb3053c0a38b9e9baf09942d14dd58b5e374e2ad853c9ba3180c2b2458f8c42163a403c02f100d355e28a8d569b9f157c29e4dcd842614e407781d49b97136c2bf84889b93051c6e3c30900d11a1e32786869b8b166406383e29aff0d1c3604cc3806a074409580f28d6b035435840898112025c0584697809a009224cc2eb09650f26026869707921ad416984988f670be46bf46df99860d12004c0090f65193632686de9b870c9c15f8047056537061f380d28c5701043154dbf808204b409286db8e1e01ca344c427084214421e6c075199a02dc0ad86da87930ccc34b86910d6a1a241e683c9016e0dc403d82b502b610e424f4dbd84fe09f42734dbb806e0a8a6dcc4470e29352618b82f7193219fc6a44117841a045a331c1bb0496198a6d1c40101a50fd61fa8da29b6f059c38780d29b6b0ffc1a74db388020d226d8ccb51ac136be16d834899ff15fc16e427984f2049c0da41db840633fa056c09b0b21029605681db014936b62ad858c9b570c9c19483869b531bdc2a84d1398fa0ae463541198232344c2a84da7809a0ccc1584da58d161bb2676c00919d9368e194834885570c7c1554da189fa13d438787c291b314642a748cd8a66160a460c3d704ce168a45dcaeb16121054592447186060bf44f1435f86be01a219fc33f11ba0d04466433f867e0d0c46943c38786236429088ba8787149c28f88c086cf0f0c1b3416582020592234c469059a11c24bbc977128e02044ae497780fa020c4bb494f928a253a68cc4151535273e2a985f292df3464055494f939e25bc03f894e928b251403e808312e925164ad80811289367e54a80811465367630880689b3715242a1839e984b2c045488a3f01022ad2580cd9b184a01fc5804d9b810601f458c409d813a00926ccca6f082a2b1a6cbc081151d36560418afe9b27364455982f71535364618182fd1889363e1e085909b1b01f45824d278a36349a6c5c5470a8a12a202cc07700b13626006800901450ab61c382ad0749361e22383170cbd36161d480b09b070ea41dd4d7f874e0c543424d3980ca34e26bcc44f061212dc0a3849d00d2184c36f471586121c540344d6d84fa06c2203cd6d178a29bc4d989b11af22bac03e8bb3080e0fec164805b069e06ac06980c701821b8a155c03f0555101e5e9840716e135be371805a880f35e4575832314de01f45d98407006e2eec1818d6d178a35bc599805f194e0eb42bc82d5059235fc6c0c401069d35fe26e84d717aa111c5eb4d7994de101c01b8bbb060635b45e28b330052333c3e1832d17a602dc5b883ad09d6214465486ab05922f341b2882d077a119c2008bd5061a0d22203cd6d178a0b246b68bc5080229bc2038bbb060635b45e28b33136626c41a7805500b60104575807d176635e426e81ab17a62f5406980b717462dc40a386f8880f35b45e28a6f136626c4162830b0fde0a7c29b840700aa016c020804315d601f45d98d79025a10041b5834f070e137c69683a2880f0b1418584069adf26cc144828b17762efc162830b006e101e19380470fde0acc14f8057069614dc08484069adb29bc03f8aeb1b0229bc0418bb300fe2bac6b68bd71afe333c5e98bcd07d20e9c18b804105fa017c59982d50d0e331432783b906ca35bc01b8bba9b030a241458bbb177e1fde01b87f69aff113c5d14d7d87522142655c2c9195535be5998055056e0b1c6b74d7b8d5a0ef2357c62f0d5d35e61fd805b00aa0d3c09681ab00ee35de06380d29aeb18240344d738592016a6b8c2990d5a0ee26b7cc991775116e22d829c823b03fc08e4d6d80fe2bac246c0410df5121610a80f285bb121416e848c887f128c088843e9ad70414097463f8132080c053861d0c3e186c679837509da0732085c0250e32042c0fe411d823a18fc1384565812e02aa2b1c5630aca0bca128c2510b1d35a6004801701f105ce0b980c300f1359e1d382f90cc1174e2b085d30b05359628d85508447157c1114ca1809a32826b1c55b0b1d358628f8209003d346668c854e9abf091c1374d5d86161fba6adc09719fd356603f80ab017a18c430e42ef862a0d1417783c89aaf17041058d558a9e347c1374d5388a212226a8c5610b41353e2688339095935361f483449a97099c2d24d4987de12f41a24d478c82195a278c4f106e9351602f814301aa01a42fb860c9a870cdc06280748d330a140da46178c2e1a62661c65f0d21201e04283a9100d18ee31d86d481cf0354073485f810a217a373c0c50dcd190e01986430602330a6a0c451095d126e24d86609a57018c224868f0c5e19346954ca5863a3292695cd2b01610ebe1d883af1a1d34fe0198415053934f6224865e9a770adc02d46fd8dca1bf269cc4490d0934de16086c0865f011c14782c1065d34ae00181349a4f08142a74d2383f205da68bc56d04c2167a64cc03119311fde02087f69a1f107c212851099fb331416a40078af2001a65cc447197133de190865e997b32f40344cb1806a010465846fd8dfa15d267ac44f026933c619c80748d4732ec179436786a60dd41b38d270d45) (ReplayFast.packedGroup 6 0xadc39183030512010443789c106660cbc15984391942056c6188c2d133230cc5c28447093521be6f88339186227041978c2d062a1c7c5a280b717c621bc5c249c19be2233c15c8c1c937f0d5c1c348cf8e4637c46fc89c10582353c14a8431137e05644ef88ce9bff13d4281854306de0e826fec9d7132e1be44c44dfb860600b465e49c18e4637c46fc89c113be0c0c01689bf19792e6e309806893bf053c5cd49c19bf237c439189dd13be010405a8dfb006a014c0918ccf138200b43878073185a30cc0ad89f317c609dc61a8d798b1235e26fdc9dd13be332a6fccc311be3020c3914ba5829204fc5d2482d875220b224dc063075a126a4bec04d06660acc650811112f9361e15b8d4f806a1b0209bc321026d03160628a0113fe1c3a6a6c04100e51c8e3918ab28d5f33dc3578d7c93b712e44ed4687888e1a1a69ec3e91a6f32643568cf69a4702dc361486f875a21ba67bc3a919eb0d941dc4277880609da65bc15b0c850f862a4854507c129160af844f01aa1ffa391ca45158e2a3c17b82b9098e1c8a4a1c3ad0d0b1a1436b4723856e2aa4650894302b61c8c5404c6980ca34f2522ca45151d1a1e343864a94df0c546a6467f8cfe326205ac035016929165228ac7098e333c17b8a6f157a2b0432583e9062a19fa526cc99149d29165638c69062a25944b08041006a014c0958123098e0bdc144870f199601cc65b83e7068a1a4c3488601148a326455e4a45949a29144fc8a52996f2fc40694c9d8a860e8a634cccf15812fc612b81769767111c18e865e9453111c18e86849447096c2d140d981b2103a50dc449028211b2099c065026527e603189f88d93111c236438189e61b241c04a17897631fa321c643134d28565ac810d171d28364dc8052940708dc07b49f98752361a4c2c985068927ce0fa8d2290bf018c42f49db882a267a4e0c313062a306a4dfc415176526e6095812303f9269e22481451051267e223805c933312e4619425d84ba05da4cac3db0bd9264e01a8d36930f050465b446f8892039c31d846e8e47052c2248722930b361c3484723930a1c8c414413780c604da4c2c415029611aa4bec6c31be232824a1c6c1006a29ba485c6c1006a0562176c067008200d438c42db85b60bb424446fb891a31b4378c2c10c5119865f88143177d19260b580c300e518a6028805a821b32643138d7c813f2f341b28b3280f305bc03c817308a20ce426884af013e06c428582850b41027664c82f106e50146650816b0d860ccc2468041025a027402882b3056214140508c9c813b04b4650816b02ce1b0c199828f091a010403387190d8204e415a8547021a027219bc0d519e90b5616b8992837f2f140a18bf6837b0c5409bc3ad0cbd04ce1d3844f19ed02ce1d483a7171902be16a80af027606fc0dd81bd060600b4144805f138201a430886090bf632a42fa81370266261c01d82d302b602cc6668339134d02be05782d585aa25f205ac12b00a502be05a80af13b6020c324862b02b618a40dd81bd060600b419b4629932a1bc431486191bf2261205ac0af13b6020c32481bf0376267c66787c3142a02dc1d680b50af2183c181802d00d204fc4df4649860600b44fc89990de215e43078069027e26e219bc13f1b3a04ca03cc337018a01e2322c2d705ca122a0e1c1c304790c4627b8507086506de3878c68813f05bc19c84511a9e1bec25781af036201e404f8267042e327209cc549014207f2057c2d512fa242c26d84dd096a02bc501830314462704227827d066e0ccc18881b7037606f44a18a1b145227cc1f682b9068a1a4c322813902b636fc0d640af921613742468041037e06ec0de8075199a02dc0ad86611372283422781390c9215e405789988f030c843c04661808233340ad81bb037a0c0c144805f14460c5c66789c1089e04e42fd8661142e0e9c50d409d8082019c3718051013936762fd8d9c9bef14c4219490b921617dc092812d1bee1f0c5014df7836e250c3874dc585923772485ca23008206dc0dd81b90bee049409689430e1e01d416b82e5090e12246e6857f045a37144854a23891a288a6e2c4bd145135160158d44905b00c44164879828a21e2002c141000919e61828678844317041104cd5875a33526c3c2fb1b0d356e1018d5a90170b044054d67862a359a652c0651949117e169845e810f0a2c0434d0d840a34321fec3fd1b89375628b85509a9f05bc6a7435580620d5235fc1b90d7d373e1238dd4849b09346e74d3f860234fa6b2c2051ac9088e126822282e70ce40b94373860e0dca02ec30100ba0a6a4d0c52b0aad264e1728488931b1b5c24e42d585aa285a4c3c1bb037a113c09b45f784fa06d21e5c25702f90c9e1d383ca85ab268403e8dfb1bfa288c192802d06060a2403081bf037a0ea437886290af218642fb82d51bee00fc2238987131a264c19382bf1bb937e61b28df89bfb37ec164807d1bf637cc4ed46f1837e06ec3784dfb80fe280a426c84d095137e60df81b90052024a6fbc1bf03720d940494d5d858a357233fc67f068937d602a80431add37761868ddc9be7135c6c04df184c605da6f7c3270561191e0218dab074518de31b864689370c8424d473585221cd218dc28b074e0c6c32f4ded87ae16826f5c3a70779377626e834a89630ca41a644ab89620b942554d0d9bba))) (q (q (ReplayFast.packedGroup 6 0x368c05b8d7d172d042e085810f03f91b262ab83a483f707ec0bf44b782aa33fa235c1431805116e575844382862bca142cbff02862f3a107cb7902862dca038c16900e104760e081c501e501c60b681fc80bb0a5402e84b7056e01c465080410c56192403980bf09c2016c37185491bfd01c625b82b7041e017422c829502ce05bc0b58ccf196218a4218844300e2277c367846b0b4636040c0819d0342068c46388e911c6229c1038247023901c602e84b7056e18a40b5816708b60a1402d84030e0204b40d0850100e206dc270ca05057227d222dc459052a017425b82b7196210c40b7820f0d9e11ac2708c9308b623940cd805a8c6f10544d3863701cd19f601a8052896f01743828ae088d7053c5d44469940a28240db445d87660bca22dc4b919790a6e14284031b6d083e107829b056e37cc02e820f05360adc181862b1962056c22d8bd7180a3224224857310f1116e144830300ba083c14d82b71962333c315815b08b61f0c05f80410c9218a4016805f08d61b242b98a191add0a6e107805d05360b24658429b841e0174315815b091a333c01683030512116c22e89bf053619f42fd8bd7134e301222dc05f029e051c22d8ba116d2111c25b84688d9312dc22389f7143e26943c083ad14521b5a235c4b71b7111a619089430f0111760168b33133d083e2d3805d08b20a54234820f08d60adc0208ccf091a32c432484e108ba10c446785a311ca24e463f8a0500b61624092812d0336280436d446b841e11a402e848d0e0a00b4467899f18fd11a62d3805d08b20a542618469056e0ae40208ccf091a1bc465886fb0c9213846338431173632e2234c4c30b4e017422c802d06060a541078041199e1234378864909c21c1433985a308622ccc14d89390cfa193c1f2869508d216b41a2420f80ba053c0a3870517450466107811888b7053c0a38ba685970fb41a2405d85960adc22d8df305960adc2f8845b05961b244e0805d0d9e0adc200834f096a324c2238303198611aa367c41517b10bc6181837305e20d52364c2cb056e17c422d82cb056e10041a784d7096a270401683031a7e15cc36486d508d11b261818297137e1b3c3644d3f85960adc4e0845b08020d3c26b84b5005a0c0c034861107ca32245e68447082a11aa350ccf30d41330e01683030da926fe20a8bd68d9f1b3c3278d3f080d11be191865e88b70b2c15b85f100ba116c64089c108b6330c5e28115119e00b418189bf08de2fda661cd3b059526fe2b98c7088b701fc22c82951382017445d89bf15ae116c5904cbd896e3202007c017001d32e62c485a31271003e0078054938327041654c1d998a0ef2523c05f075a291c6534bbf88021d3240cc1291ae5117625b8c7e85972b840a882cb005a0c0c034860d0c9e0a6c2088bbe8597051c02e802d0606017c1448b3b180e117414d867517fa2ddc2b9845f0596206222ec147167611742338bfd0606017c14482cb193219d432f83a916ed2efe09480090ead2ea60a38ba895c300b41818ae1197a2cce20a840695c3053c20349bf89862ca2364c4b70d91267e25b899e8cf309f433c405d80ba26fc4e0c14f056e016c0948406937f01744df82b713be2704016830300b6045403486110c722b840168b9b00fe2ccc5e24b9b882a233c5b8c2b9177d2b8608a802d06060cbc570841500fe2cce0738bf695c32ccc5e98cd516e126fe02e82b713be116414a89c111762b8426a802d06062c5c59386d5137d2b8622c829500ba270445d8ae1056e277c58b840300b6066c19f4ae1850a06cc08a89c1005a0c0c57580690c2218e40738af293830adc2f8c12900b514062a185450be1017602e82c913bd017657084b509aa14044e08cb9005a01fc467805c938314044e0802d060611645cd850188b20a5460e8d55027604a414281ad006a1d5c00b800901e6330c0e08539080610b4380850104c601da02ec05d088e11245fd4d5580fe32b6638809d16b1307650b814715e52b865708cad183a32e60a7814700fe2e7a60ec07f183932b657089c1005a0c0c22c8ae117370a5445d8cbc95c30a140a88706942f2b5c04e8b2093bf137c6da49c1829e2b824dfc447097211aa49bc3a9195919e60a881b4869b0b8416c834c88b700b41b2867906e60b4c3078cc50c1a193c180845a922f12e44cf4137826e35d2486cb59171e1be463b4723808202d4665449b89361c8c611490b828e2f7a38ac5730e291c8e39183030936333c4df82c11a9e1b0c05b89c10186016c19980410566042414a8431025e07fc10d82170426242c27287c70a0e16944678a17127224dc48b890d0b6a091c28d8d5492170a5421886c3016e3284199804105661c8c18184a3121627040a688cf11ca066446349c198f22d6c5c88ba50df126fe4e0849b0e4626fc5cd8a09140a277a5cdc49b138226fc391814d060600b44678c7f19721b565cd86d493bf333c3398041006a02d402981230e1e01cc0ad802d13e609dc63b8c7f17ee35e464049bf8936282450287231382053414a849b13be10c4467815906721c7c05f8ccf1996362415b805b0436085c463819911ca13a420183a5137e0e8a6c4c723029a126c4ef8c1d919e37ea4efc04106721c7c05f8173006a014c5028a091371270624d8c7c919f10545e243ab889a0eac32f486f8706362224dcdf1119e) (ReplayFast.packedGroup 6 0x291237dc051021d1bc604b86631b511ade2e08d0c839f080c04781ce870314fc20283808d2f1a5c35b89130b7224d235bc5b70b9e248234bc5cb0b9216c448a43d5999a098c03a43d187aa0f44179468780fe25fa0e2c96100fe25fc35b869712c200b404182f70512014466789d7132e0714378868713c2233c4db46f1808207c40f782ed02ee13861708ccc838b01444b08083132e333c35b869705ee0cf419c871f016e37f43438035038a13844e9810d13111b56026833305651ade35b862912fd1ade03f89608d2f1a5c4e4808312a51a5e028895300fe25ca0e3c9dd027e270a0e2c067038a071c14786968d33014424d46878d0e26ac0a189b68d0f052409f89a88c53019c314466188fe10d2325c2b9021d19260a9811d82520472321c16f0672114426884ac8c53010431446379a8e072a19fc301067d083e181820e8c5f0be43d9869314dd0a7614e860c8c5b02146a245a5860a019440340518e0a0144246c037058e1b020dec2c70fdd01460de805113d10b360a186fa837b0144020848d00ce06f4166862913d90b362d280410c920cda04fc3ad0df22144166809e8b4b06f4246805118ad06f60de806700821694314c28d006e1c622d2c05113cd06f60208649037a1f0c05f86e31ae5116e0a186f8867f0c2417d8a94837b010432480510de20cdc0de8a9b1776364c61e828b199e01446298beb089e050c09b8b88866f00dc1638df4865b18bc35b41bf837e299c0a38b9c837f053c0df432595362d346278b890612376a14cc77501c61e120dfc14514ed06f60de8a49005e299a0dec02b00522cba073c14501cd05ee5b88bc480a31c140288406824f0bdc69e4073857231b2028c05100e612340938acd037a18ac0ad832d02f506f6039848d156e06f415b8629053106f62468073199e2b140288acd06020a24325867514c2018c0de8449150905ee65b8a84824f0144039812706020bfc55f4127824e05ec315815b066d05ee09380730de20a12093cccf00a201cc14481bf0c56056c0bd81270642018c1d68687158d06fe6678073064a2acc325864f0d2a12e40df814514fe29bc53e4337864a0cb615b807300b604545408033028a18da192c05100e62b1a0dfc03313b505ee561864314fd049e52f864314ad01460bd8073091a2b24039820f064a01cc028848d199e19cc0208649037e1c0405f8126864b333c039848d0de20a6c5648673052a364c0dfc285156606fc52e8ac100c60a241d683250cbe113c54043258d220b2c565411d806a047214ec64f05390a6655b82b915590a1655982b91551083e17b82ff155d06fe25e8aca824f25844b286e2813f18b441440738e0a01cc107845b037d01ce10780730c56056c22d805d091a049c04f828510320c92142c337060600b46ce420f80e605ee1968dc480e701cc22d870502f606fe02e830312720a1413e86db041d05ee02e8073091a333c181802d00d20a2436a8608813f2d9c04e8c8a80e71c140bd81bf02f61c14246845b04fa01cc5b282990286027a14cc3030b49027e1818c010db62dea039c48d052a01cc66780410c921c1413e833f02f61bc422d8303005a198414c88790286027a330c6750606017c33088790286113c5e6831b17a505ee22d8cad091a1a645b287051676055413e844f199e017c144840716be2d840bd85fb1acd1a66382848d199e01cc020864908b60a5404e827d02aa0cfc644845b091a21e422d809d0e0a333c181802d0512113c34c80690c2217ec0bd433f89b60cfa380c4030e0105ee181802d05120cdc0ad817b03591a665b78137179516965e886db16e911a64e3814313690cfe2bf84b7062216942f7839b0bd50a6e0aa869880e701cc2348cb1037e0cfc658845b00b6250c096848d053621e40a1840690f3301459d8c071a922ff2234c07300b632c44a18dbf067f270c0a189b082f7333c246899f1b7e271450f89a5119e289a039c0410c92333c22d805d091a016c096812500e6016c0cd819f118618a424687df11a2068446980410c92333c0bd833f0806168c46a84910b72324a0bdc629091a016c3ef819b11a206844698125025a0104324846918fe31f45048a0509220b5414d817b11a901ce181802d052a0a240398879133f270c4d18a25119e28724a1c9c5028626ca34cc4db0d3124e659e81431669233e22781368df701a46578336890f13fc673445b88b60adc65886f1090e18e60df82b90cc1121e22d82b70082192402e8cb1060600b414a86fb02aa18a4270805b022a04b4092887900ea01cc16b82e50342121c03484110c22183431c864f053a027c07388a796760d945fe48798e1e04e46ff46fb856e18a468946d5991e323464381331805116e15b8ccf00ba32c418187c3065a377405b845b08d732345b18b97190e0e9c275445b88d62f52192cb35013a2f3a093cb3d013a2ffa090c127024207f2087c10f064a1bec03f845b013a1b5222dc07f08b51bee087832500fe2efc09d827d0e0e06fa36acbbf18e1116e5df8b58864b09f450b813b021e1c1c22d410f821e137426884db0daa01fc6388b59064a31fa36dcc990cf633140868cf7016e3702192cc990cea0c9403f83030512017c5fb844f0cbe0ea45c746d595ae2c8458b8b271a922ca215fc047057e37ba087c05d164a01fc63e8b63190e326433a8ca904fa)) (q (ReplayFast.packedGroup 6 0xcf41df830b06520cbc1fe837b0fbe26e4218840f03aa14442ac856f0456075c13bc97313462b1a0ebc3c304ee0f8c1f986bb0d723414310853d03ae078412380ab11150f8e44688bd118a235c047866c84ef238446d88f504ee0ed461542c58592100405083a506ae36ac3e1836e84ef22e40c488ca83ef1004164805b058a155c1d2835706dd07d620082e303e607bc0fb81f501a609dc12d865507c613ec1ab86c887c70e1c6d583e28cab0e7432a83a284ab095412f8da28a93152464e494b806a04ba171c2e31b5d1b5e25085ec8a8f1b5c3c042af8a92151c157494589a2354a491c21b074511ce239847d05e524161f7899e920723a424440578022006402b48f787361fa2474c57b0b021cd2473c3a708dd238e0ce8ccc918f0b1c09cc3f90271189e3bc862706a922ce1ea817688df01842374829841614646ad874d99f2007a386c2191a5913ce28c835309e51a9e1a9808f06d11a3e0e78cf903b51a1e353870c8c571a6c32b40a999f602a2314c5691a521222303cca90c0d143e15b834a863b0194227831d0d1d141615b810e896334ec08741c7838e2922234c9dd085f01440f8868703e2071c00a803b006e202c16385f11336263c4fd89ad13de0214183828b1a8a26ea161c3fb096107c60e2895b058607144ad80c51b01071e20080c50e99047646889151245031608e80c5038e258208ec0c503e2137408e842f12ce05144a6442f818a07c426e811d01ba053c234411d83e21374062813b085e04744da442f818a04ec08e842e83e303140f881c5137626b40a1895a885f252c0a389a883e3031409d811c818b07c4028862b03e20314287850b09fa07bc0f2894509ba137c282859f1a5a20a408e842f1aba2884515862911c623a447384970b6a22cc0d188c6905325140f884dd144220a4315897f02c6270a414c1f1035206744a280c503de142c26f859f09ba054428784fd085e357431481e509fa34b447b8903120a16d4515462b818a28920f8c0c5149207bc41481f102ee18aa4a9c27f09c524062d485ad12010ab61b782ac818b031426b8989105118a659989e6818b0314238c4710c5225164a28a04929f04a421149458d0e2582314c051139111c64a289530106278a062c1f103ca134426781c5129e256c19c80410c5211c403a80b7018a266c37c898e9493071450249e38d3218a44f149a785160c7c4d349c98d3218a44e44a4786561f0a4a9c6990c52254a522c3db04ce02842d08509070d093e127809719dd0cb6212832c947328e45ed8147150d28e60a0814d14ed28a614682d9091210d22a6c6eb0a99289e12d85a086c715bc1b14a19957e2a5c20a8a6c9347268c0a58a18943b126c6124a198282298a50bc285153525ce4b989a2914f229c5f546af81761aba505c323148d282618685fe94070b64175848a8c7318e414243c5878a094c6e9449985c212624fbc9c7155d1bee0ba8cf102ed1b2e62c86fb159510ee365843a93eb014451e89f38df62c2208cc0fd023102b61e380ac93db366454d49e18ade14424edc28d13af11d421649d398e22af4632864b189d271e5468081147127064e089c59b3e020c6c649c1950e302c03f8af4897712ec60a84b9181512ee26384bb1891041e1828309152d040e0838102930b0bec4c249bf8cca0f724dbc9f304ed26c61d383e9136126ce252817693630bf401482b906ca35c24d5c2ff0db5040e0818024930f145c2a745698ad2167214ec415053921be14482ff02651bfe082817c87c3019c19c8cc08273016c096812507c2031c0608139193a1b8a1f0c05b07c2034c37f827500aa21bc3714409882a313a06dc40901b51a8e28685070765191e108855c88bb13dc2838434881b008c06d850d0a0e103422e463b81c6101a1d7c0e70c76261a196c28d075e1a8a162c2c50c8e3572193cd7d065a0c9a14ec14f0539269e01f85a48c8f00dc305836b08021f0c02d80151342191a370c6cb0dc11b3e64886cf18b120660828818934b092c5da46718baa24e2336c2010ce2357a2bbc66d0d1a15da4d1ca7514c921464688cd910a22472357c2ff0d5d23462c288d0853b0c0c14e499f85fe34da4ccc4c71331265e17c8a6e84f3054413c422184820882416c28b19491ad617f882c810f0e9c0434527827a1ad20e7c527039d12de26d84b686ab0bfc1aa47ff838a282a1e6c3210799185604b8d58879301943ff400586420f22000c15d064602ec0028d2b0c2a0004037471985162eca185c30b0e3126260f5862a85cb0b9424147c386161f0a00ac03719350036006801492e705345d2494399920dca4a0ca0301e924fe5be807d15b524e625282650b3d24d6606807d160d247e583807d152d098e12b826301a524564288cd911ab214446a48d1922a336442888d0922b16c42dc85ab123d244e131817c91ab17144a048518b9616d442848d18b6216a448d48518b8224fa40cc263027107ae164840100b60d3c42881eb04360e941d183571b560d241858819199e01041c382b306de13e421f481988020b2402d834f0342041440c8174919f2a4c01f8a32853b00b414e8068918701f45924879829e05345d548518592016c200834f0342041440c87ef1a9e05d2414c97f13ba01f44b0481984ae098c6d1480780fa2c223f7c1a11ad51f0e1618db28e330b141fa4705827a) (q (ReplayFast.packedGroup 6 0x966196828d0b5a16243b283f918a501ee3b4828d00320b8412b825b04b21d6c3b8849900f6125c1bd46758b7a1db2088c293051e0b7c22081110eb60a341ed801905c2031c6668b08887b128421e466d85260a3c3fe82df0ebd199600c80528cab1dbc2d7877086af0bac14982e1051e0d5a327c21b09b919162a285610e6918de0478b2e864b023c19246318eda16fc3b2462b869e1e6a27dc4fb0edd189e66684fc8c170a4c1468023002212142fac52b086516c60118011042a15764d080f289fb315c5f581631611137617582d9108a34b4295848283cb079427e8d2c87b70a344f4828d00320b841ed84dd0aba0684666875089c7138c435455d8022006468383db09ba14361468c45153601fc4fa44fb8ebe17043b644e390d217043fe44d98fd2206c2e0881c87b7071c1ed44d78ac210da207c40f10ea21c42e0880089a7134c42988550b7a213a269c4d310ea172444044d38b8616fc43844cb8ac210dc43e85b510e110de21b85b90b962212235c46b0b721714443446b90fa16bc43a4437901a16c4402440f881e20242de8804881f172c2e2888087fb172c42943f58022006402a43f3821211121f1c53501ed0ede00c82e111c50cb61db832d186a0a3436543db85d60b640aa890287870efc1c343b78022006443f436380fa2c72196cacb0002020c640430d998e0ef210fc30f0659035e26184bd186d00f601e8ac108522a6c1448411149e2af41aa867505fe2a040998ac906ca19ec662821f0c9e1a541d3815701ae0c3455983e90771087e1d385710afe0edc1f58aca81af354c25a84cf1566265c50b8089806a202a01ec3bf08522a6c52780310512258c4af80dd08222a040328a5d010a2af41b283550c4e1ad41d486750cf6087c1b18ca9086e02440498089040614840e586510c6233bc05e803d01ae17d202cc9b900b10b2e18a82ca875f2d741f58b5686c70bfc6bd835486bf0d7c1b188e10b62237a1c6cc1506f7003c585436993e62bfa1b1c5b70b9223ca1afc8ed11e216cc46e435783e6110442641dd83ba08fa106c3c10c42186c6e981e11b1d045e106852101be18dc08b4351840a261a1a7c7ad0b821eaa1a4c5151aae153c0f08d1a8657084469283298a321542192c3530aba1a741b4430b8a2a16fc2a742f5839618ac20d42e38132076a164cd0905390b1618b8984857f14940e5429d8312090c1384255841609c468f8986849f124c6f386e1099507de68d855083eb14fc080824e83d7025c33141d79a4a35920aec051151d051e187829e820f090c07e82070c79040e62884091771031e608815d17d5009e32f83a91705003e0ae816117dd000600782c900b610040008cd1069e034c0d58549018a009c0fa807700aa00d409781f9002a0c3450484d907ea19541c38231046a13ec28684330c89003e164805b080200041a780d30356003c4c48c3111862b1a007c4010592152402d800119a20d3c062802703ea01dc00a8055006a034c0d58459058a003a013c40105920d3c02d800101a606ac6688dc3101604244a5400f88b2100400082c9069e016c06981ab19a2031408a854903d626240fa807700aa009c01a8159018e0cac26983490caa04bc17a8229045e08d407d810902060e341ab800f0a260dba081c4b508b210c40ac8407028e040c0eb88b100da041a0ebc40708b210c40ac88a70892075c44783af011e2d120ebc40708b21b3c68c87150811051e44c8897113a0a5c192400f88b210c41d288eb06c2003c44d88a3113a22842df86ce801f101c083806d116e22b40078888820f28f414e8b08820710c445f88ab00da22ea063c40105920d3c000805b01a606ac4a9400f84221bc2000c00f0206031c164805b08020d3c32a89df05c607dc15f84d309b202dc4c48147000229745c2807d15bd000600081d707850006083830b14b229dc54c8a87000228ca081c2c90802016c1a7865513be0e8c2ef866512460e74062835105c600342a48677051a00dc6ae801506d6040c03b812f04aa0d8a063c4010592016c1a7800f05c6031c0fbc329137d031e20082c9069e016c007865509b23154563830313be02dc0a3846a801f1004164834f06a2016c0f580a1001e13ec27c8dab14120f8c063838705be0f6c25984e30aa60e9429981f6818f0b2402d80a108020d3c0628549001e13ec06384f907c60d7c1bd43e388020b241a780c500b604e426b83870f8e370a1bdc989065e37821afc1f30f21031e05080351372202c0638386858b25cc4d141f7819617b2000c3ad0001003e007840103ee0b241a782c5071a15544ef84d909a6028405b805b131203240f9812f006a202c305814706be2b1c52e83c3153229dc54b8a33150e041c1bd43c386022a3c5408abd147a2b041bdc3a900010d7e1fe830903ae0c2c01680690c120dec5ca8b9910de2dda0ebc30900be075c185802d00d218241e1837a83af0c241f981d7005a0d7c1f143fd98aa0c0c23543f398c61be45a843e39afa2d4a1e1cca905160ea46be8bb316c90dee5908c85172633545af430b861224fc0eb8c4d0df22d220ebc309075213ac59b8b4b167e00045684147828e2b1c54781411501051e0eb8147029a2f8a0ebcc03027e30c2007c40103ee0b241a782c50bc617542ef838d0aaa277c26c84d30b4e0284062835105c6003c02d854903d6) (ReplayFast.packedGroup 6 0xb8462a857317d22a5c5a489350da6333420880f70436155c0828da109d1044607a828d065a01ec2e085710432133c2078c550ae604445f283b7033a2c1c1a7806d030703343a94111865a01ec14685710432103c62a85730b820c9426781bf123d040e146832d00f60a6408885c70b8a0a4c14782230206213c42e87c5072220ec071876b0736205c16f818285332ef42b98bb883070aa44334111851a0a3c61f85731875040e03d8223065a171c1468c550ae60444081884700220064671411180f6069c31840f5865a01ec14680f50222088c62a8573177210243c2814517d1044619685c100f60a343c68c550ae62fa40a28bb881eb01ec011801101ea0a644a040f58046004407a89a108d903d619685c10ae2086403d828d081e1e3419283db069e060c0948be4803b086403d832d051a008c008801d01ea08e411d811101f214c468584cb0b05044603d823b04720cb4146860b0f1a1dd42e685b50f061e4c64f85d30e7e14cc3be88290e2d03d600e8219065a044407a84dd01ba2204149828f01d603b416f87cb10c6138c28d840506f6107207ac07b051a1e3c07a81290d150f6e13284a503a7068467040f580f60a4c14680230022074c07a411180f60a34088860b0f1d044619688810b6a221c1ed88550432103c00c82e109ba069c0888265094a0414460807502f904461968219081e13740d383db10aa0a3400c82e1069e03346668755031204420dfc01905c201d466684a51181007600e81bf046e12143e585670aae0a3429688310f521ce22b3c7cb00f6088c431876f01c60a3414885670b6314b41b745678e720a3431b883084470a4c1468222890b01ec149828d090a1496295842c890b0374011801110c608543e580f70a4a121442a839710621ce40e786590d3e0e443538840890b0cb42e785bb10ea221c2ab81a709ee14b433887ad10621f2c1468739011e062459f41bf804600440df85b108db085407c42238a5610d20dfc01d0f1e01ec34e401d80f60cb41468023002214a42c18567047208ec242869501f206fc00e860b0f09007611c823b00460044294869501f20a3400e860b0ee900762dc82390476008c00885290d2a03e414682010a4a19dc34e87890eee1b743ac80e117722e740e5830508921944236801d0da2088c6628d828d3b0a343054677851a31520dfc07b047208ec01180110a521a5407c85830ac20a343c987cd037e219423186768d2b0a4c146842c837f14a403d85830ac208ec3c98023051a00440df44858a5201ec2c1802304761584196828d0022173c2dd8793037f21f462a86dd090a06fa0ebc08f03ad1a2e51c8c1317da04fc54e43e38046004429883e28cf7039435f467781ca2ef233ac4610f0919560d58052843301ec196828d0432195462a46658ae6313a32ac27d051a08c411a80d114721e343c785bf0f05194e06884d287af0f5c381421984620862318c00109d10866386852b042a01ec1468023002203e410c860b837e315210cc2150e1a14ac011801101f20864422878f0c161e12313c39b0695182e03d832d051a31542b9810280ab0e6c02a443d85260a3c21e46058ede218c31d87ca89472174233887485330a4c1468023002210c40e9c42d03a603ca0ecc1d9053221642d48854853316cc2df888683b3220444285ad10a5047e149828f09461f5a08dc11f03b2046a070c29901be03843df407b80f6138608a84dd802219921fdc3fb110e16ec42a43fb8b8e16bc42c43db8b8e1734440438d899e22042e68854817b01ac05e4325910a16bc4404259865a202440285a90b7e203446087f4801f0e3412c800f02c62f6a12ccaef02be2bd2089c79b03321e9a088c06d15e903c61fc8d5080f70cb403d80f1022609641358219042e044433a876e84b30cb4207864f0ed61d7c2e2876e82270a344f389e911d104463b58217100103c614689e713d223a407881111406044c0ffc9a10c15044e19683db051a304403d8113140607fc149829109f6084c20c8259100a1ed428a85a90b7e20343fa823d0e06337c1e985370fe20c943f642598b82063c3c641139012063c3c7411181e201ec0888459065a11dc089821b0426138c12c888110c61f2c28d840507f5096603d80f108ee044c10d832d04b2133c40285bf0fe9133e2e085c710a5106639b85c10e49096619680f1022201ec23b81130436138c10983db051a304422c8a9b00fa2c2412c87f9080a1ed4402852107f710641bdc68b0dda359212cc3db065a004400c82e10b8216bc4428d7f199a1294273411380f607fc0888459065a1da427d875f0ede1d9c10a85c7080a14743ae87130eca10641cb86c50ec6181400f40f180f6004400c865280f70a344f389e911d20cb403d84dd09a6103c1ed828d1822006417080cf00ea03c203dc113099e01ec252828d07b6304462282590032138203dc28d00f6044c2678c4502220f6c4f389e909321fbc391828d182209660408b0882270f6c00084e681e3201c54d40c784ca338203dc11107b60a34196801905c21dbc03d84fb0ebe34b432a84f70ce21d6c063862680f704441ed828d065a0064170807b099e031c25287710b5a1d9406780751381031e14689e713d2008c00c875b022603c40638b0880f70f6c1468c11022201ec19684e718ae09643b8859f144613dc1fd8d2d0c61))))) (q (q (q (ReplayFast.packedGroup 6 0xba417080c107bd03d610a81be803f007c1968653003203d400f80110ca9007e196801f0b7e015c3fa80cd00ae007c19685bf0fea1c9407e87d103760844054880d01ea060429d8745012e092c09881d30496025c0dd82110a76078c30181168263103c24784a5094218ac271806d02c903f605480570262203207ac32d003e16fc054805701ea20343fa80fd02630fe4381411f8a760844055861d0c3613c467740fd865a007c02b80f501522034207853b051e1f440dd80fd04b2291425284a10fe21c9431584e30132084412481011a0503f602b80f50fa2007c3a280fd0e49045e10880aa81fb025c108853b1a02025c12581bb0152015c406832d081e33bc0e984a5094218ac0fa84e281eb0cb400f85bf00320b8411480d103b2134c065874900ea34543ec87a100da03f4576813101e903f60c280f584621e0a00fc057100a08bc02b8805065a1f2400f818101a2134c39b81a9034606ac3c687ab0eda03f408b401f80ae20143e4852101ea1cdc101801f039620bc06e82eb05b20a3414882310f1a0dbc13b8537091503de12d8d2081eb1cdc0548885051e03d404b80990ea6291441f40f58cb2180c3e48203015502a60548057065a03d42d488050b0a03440ec40f5865a02a42c281d900ae034440440a9865a03dc05480d101ea16ac2d6884e81eb21d42db88548153047c07a839b07321ce41c98855042a20c442087cb0782026404782030152164207ac1ff023e03d440e411f865a16b407b858505d20b841fa839b07321cac1c98215104620d41ee87bd011e2d841e380ff81961d2207bc58500ae00741968809064a16ac1cb88010fda02f60ff839b0ff20a5c3f44057803a0cb413580570b0a16bc192822308d60e6c1cb81ff103a20c414b886280af02f4443832d01ee09ac440820b00ae218c28b80ff023e1b1c375855081ff02f4443832d01ee0e3413588810416015c431819509b20e3c420840f068e145c29d88c11a2e1d543f182450376026c32e832d081e0a4c14780fb01fe111427d84e30202139c0d0862a832b220400e832d052e20c46ea86eb0dee1b1c30d811f11821d5468b87e3032a0e2442041958a76026c331832d05260a3c07d844509c60404154862b06f20efc6eb411f881e123c25284a10c56138c080823e80af0cb413580f7017a221c1c68881041606540ed805681ff103c07f80fd09c6047c31541db865a103c149828f05be138c0ed810107b618aa0edc8810a761ce40ed883106521bdc1d0828f07a62914381875503d61f8a0edc293051a14dc21980dd01de1afc3e54195817a03dc440820b065a0e341c783950e7221044188107813214640fb40f7817a221c196829305220a3c07b89a10a5614bc0ff876f19be21ac14c8875040e065407f87e30a7e0e440dd824110821ce404c863c81ef02f400e832d10c603dc14c839b103a0a5c1cb883081ef02f4443843d10d614fc10a87cb0372080407a881d073220c407b8557072613dc42087390ce202643d681db0486040465940f78f96218c01180110ede03dc31d40f5842a218c00e802300220a5c418852d0aae03dc30240bd865a171c05e810701ea0fec14c893909ee155c10c437b869e0eda083c0bd065a00741fe8409072e1074083846b073607fc20c4107865a171400e82eb05c20a3c1c883d711820dec2ac839b020e14bc0ff84ac820f123c08388170ec2203c40988110fa6128428f835303760e0440a4107869e128423682970f461d9c42d872d106e041c3ed446d8f3a1d8c413872710421f54083c1870a7e0264083441d803a26841cd841906f613dc2ab4419903e219414b883288130cb42e38293051e0fec3d08a45048620d42a08409042a155c16f87bd0a5a21240dc82011046040439580991b611026196821905310ff605e832d0b8e03d414c87a10e920ff410cc409108e07fe10c81fe820f06ec083440988221d940118011042a03dc31d87bc87fb090c19685c705260a3c10a855705be1ef4296884903720804411853f02021cac6b0809719690ede1cd8816843311dc10c40f581ea02f619685c1017a1f8432d8222817b0cb41358419037609ac19685c1071a088c1fe83b70ea609142078209012e02f42fc81d30942129427181010c55074e07d832d081e0a4c147844509c6040407f862b09f609940e943fd865a103c149828f0a7e1504271883f094211141e981f30b4502f619685c1076e1d4c04b8209048a088c135840f0c6619bc136818107fa12946eb8179077e02f21fec26b031218aa1dbc32d019a0e321bdc2671bd90d3e42e829710550c961fd880d101216b43fa42cf820620342db880085330a6443a85cf10a90a662e285c7109d08de29a8644822304441674223864a17042da888684330a4c14685248207040c2e785b910b106fe01180110aba03e20a8c15107fa213a0a8c5cf0b9a21c2088c11110b216d442941118b9a16ec442410390fa16ec42740f587360fd203dc8470b9a218200ec21900f60cb414680230022007407a8809047208ec08180f301f214c468589a10b06135c4004103843203d4404807b04761a743bd40f5865a01ec146866518a9007603d832d05b20a3400c82e1003a17142e380f5046e0444081815117ca06fc42780cd00ea189c4e241bf851a0cb403d801d01ea08dc088810302a2171401180110032) (ReplayFast.packedGroup 6 0x1d52050c0ab07ea1ce41c9888104220e2c418817d0b4e176c46c80a10dea37443aa417d81560fd41c98739071620c40be87cb045e015a0bec8810a32084404780a50c3e33cc0e640ab803e02ac1ff817c83c308442a741df84220824402417d81560b6417085fe8157007c149828f05be031401982eb05d20a44170820d0b0a02ac1fa817d080617b4069821b0732154c1c9851107ba15bc12f81f5012a07e409780dd0ab6007c2d381df0e5220d43f888210412091c34787b90aee03ac138818f0efd077e0ef81e11b9e1c2c68286a50b221c9c1048de483eb006417084870192041466641e1803e169c3fa87ed076a07d435c83f083bf156c00f85a707821fd4424872b048e08246f2861d0c4209446b187a1091e0b3a0bec0ab041a161400f85431bc502ae1fa8217003e178c2f3801905c205f40628ccd00ea20640ef82e9041a16141ee8105015620fc1e08a1f0e1d02ae0198217003e178c2f3801905c205f41ea80c5199a01d440c81df041a04142d3851501561ca41e0854d003e169c310824d1b5a1c84247825c8157007c2d3821106161bac37a86210c0602ac0f08d63091e05da0efc01f0b4e214c39588350a2a0c720e9c6f50c0637920bec28d051e007c2f385e3042e08342ad85a705260b7c062803303a62124429872b0a2a08442a786eb0d8e188412887a1020a095c0be848f099a358c0ef8253047e1d24423881919ae0e7a0e9c28f003e178c106855b0b4e0a4c16f829103a621a4397821106161bac37a86210c0602ac6f2809503c220e41e1853c83a7007c2f18217041a156c2d380c500660b8c19481d304a21d4c3d582231032123c192883e8653007c2f18737042e08342ad858500660d1c19485130a4207543e4434780660bac16c80dd068e1f246e680eb10c21e34245846718490d1e3858d050e1233cc0e78203105e37941c5883e86530a3c00f87090d1a085c2d3829305be0bac17087ef0966139422c857485c7085c1718515003e169c6ef855b003e169c0e9871104a21c6c1118819091e1ca4192c3c10b19094624b825085c7156c00f85a705220a3c108830b0dd61bd431086030156379404a81e10a7a358c1df848f092e0e1c3cf81050795083600f85a705220a3c10685e30bce176c442885907ea1cf4108830b0dea180c35e80ab1bca0254421838b070e20cc1df83b507e108361068033064a20341718105003e00cc201873b01a50b8e146828f0f6206241718731103d0b8e3d8801f0b4e1cf410482e3053a221433783931a0a37944214325803e169c2ea8d31064a201439285150422153c37a86031bca15943f880a10e890c9600f85a705c61eac39b818904860824138866f1a0a37942b2883f01421d4a171c01f0b4e082c28a854f0dee342414e83490e3508361fa8033064a0b8400c8ccd020a083400f85a7101a1cf410483290bc20e3c44288430a2a0b8a194c2e10032333408283d5003e03142f68543043606da192c2e10032333403a801f0b4e031410b85e30bb6206444288430a2a1cf418ec21105c702644b742cf820a0972155c8b302f10a6610582090e6d088e082891283572bd415c8af88143015c148828f01420e1c1fb8994833f218c3fc88610d6e1efa019c4dd0252067c26e81ab00ae136c26f84d503420b8400c8ccd051a101c1fa82b70a1a043c0198ab3159227b45638a81028a245a02bc057003e202210cc01f0152221a0d2c2eb05b20a4c14682230a5603b4244842c833f0bac16c82990906069426e82ab0532067c42e819b0f4e0a3c14982df05c20bac2568019199a0a3410c84fc849f315c10cc1291665067e17082eb051e0a4c26e82df0556066c2568019199a0a640cf85a705b20a34127885b0f46124c62b8219159214141a5424f851e0a4c26e82df0302118443587ad049e0cf410c42ab85320bac16c8483034a0aa6154878f0cea1e22154c4a308ca118c43141a5958e01441478c6b051a315416c82e10c96043c2878c7c833f0a3c14982df05d60b6424182e100ae007c43a880910c621ac0d2819f0f1e1eb425684630926323a14cc4dd05d60b64149828d05c20a3c14c85a700ae007c0548809110e06940cf825b09120b7c21684ad09ee167a14cc32d09ba0bac16c828d053212243dd429989ba03b40d28223192d09ae2308c8284b30ffc1a6424b988201fc583422385260a342fa4219851a0064170828f02b6124c6668c5700e6043c564420d84ca26ca103c3e7059d07d62d6820c81af132406b41eb842215420f1c1551b95076e145831c834709ac0d141958b72065207ec3f901f9074e2d683c4803f15c400f4137805204da0dfc0650e0906ee17f8d70835300a438a41a391a224520cac4b511a905c6183894282cb0c841d5407380e631fa098c64902e1045e149828f05bd03d61cd841881c303843b3875d01ca1d6205ec3970fda02f400e401f803e085402b801f01ea04c43fa87b50e4a045c3f683b5011e2d7a098c05701ea007c1c887f1072e1fb4392851f042a1ed4101874d05c503d606880f50462007c13e81ff1406007400c82e1019608bc03a81bf04ee1e0c3ba87850e2e1cfc2908097022e1df404783b5052e0a341478a19060600b403486090d020d9c56a82ab16a1045e14682910b6103d613e801f04620cb408b82eb05b2122407a8276822f1e0c2e1878881fb)) (q (ReplayFast.packedGroup 6 0xb84076811701d612a40078021003e041401980eb0b26028401080570156025400f80f708b202a414982910aa611c428840eb80320b8415540ab8042007c13f80aa819f01f44ad40ab819e025c11e805708b202aa067c0a100ae1164146822b08620aa204bc057001e041405080330426025c075812e812f0bac14982a901de14e45144057801e0284010801f012e0bac16c8057090606942f582650be604140198019019a1bea055c03302b1015e0508021003e025c02b821b0be602a4019801905c203340554057801e04140198057025d025e02b800f020a00cc66940578152003c08280a100660bac16c805701da122404b8217051a044c612409785b20284175805701da12240548021003e003c082803301ee309409580ce80af0284010801f01fe03dc17582d909060374054800f020a00cc1708057023e03ac04b8117043621340678174812f007c149828f0bd6129c04b40f78a8615142f5405781ba0414146811f01d605e424d80cf18b6311c07b821b00ad03de26080f6823f008c00880f9184a084c06740ff85d6028416c84830152003c0828033051a085c07f83cb0227126c4f580ce81ff085c17580a105b2120c054800f020a0b846c58377019f1ffc00c82e10e1e01d2055c075184902a6010801f0142096204bc19f0a3a007c2d380970ffa20143da841b1b4a0d4204bc51d044e025c43482f50f91025e28e801f0b4e153c35b86f30f821a6c20d409581ba0aa4075805708c2067a02bc80110e21adc3e24021801e028417582d905c221d40548d8b00ae06644048257019e0fd404a834d071e1774010850b05861f9a04ac0a110ea003c06780330152015c0cc880907ea03fc4408739012a07043e5851b0422032c3aa809703ed0256440873904220a4c12b821705c20bac6c58105052207f405580950b26144428981f681ff085c17082eb1b161764327832d03ca332c2628c24819f003c05082e105d602a408280cf0951015e05480a1001e0414175829305c20a3c02b8441095102ae132832d09a60e3c0104057801e099407f8033038e028417082eb0152362c43a81050156015c10b81b702e902ae0558c2281ff071c05082e105d602a46c5800f020a0b641a6834b019e21341c782590041033e149828f0881008608280190042015c10b80cf0c4503de24d84bb1825031e24d8c46815300cc0078293051e1f5c43580a110ea02a424880c7110d02a60508875001e041401980a903322fc440440a9806630ca007c0a100660bac170800f095e02a443a87ad110e063424a8c3281530bac05082d90152069424182e1001e12bc089803301fe03ec07b887d10da1ec40e6886481ef028400782e105d612bc08980a9034a03fc07d82d9090608642d380330ab603dc08f886710ba040424b8251080a10ec385411f8066028417082eb001e12bc08980a9034a0b6424180ff01f603dc10c8495186e266412c8c2681ef1e9c3d287a3092203da07fc2eb05b2120c10c82e1095e006466680330bca0d3408f80ff0f4e1e843d287a309220d0c13540ff869a0b8400c8ccd006603fc433849702f9047e17082eb095e21f442c811f0f6102a600780a90431073624980f788c230da054c0a1080617a2007c0a904b6015c07b85d707ce16642cb826104ce0b8400c8ccd014200cc07d81cd001e1e6c3d387ad0f561e5c4cc8220801f0a3c3348113051a0a1c00782f703b201b457e8b0315da2bdc56c8065089e0ae41d686df092612e443587fd10d208843ee41d982261d3c3a584931865073607d82e10032333412c8b81184e2be461080bb01fa1d0207bc545015207bc149829104b6015c2ca85110142273a054c0a9039a03da0e9c07d1565073613f801e81fb03f457c815f15e103f60b080fc82fb07340be8b1a839b05f45818083148105f603680cb0e9d03fe1708019199a00cc0c6811f1092124c581806d01fd047e0c68343184e03f457c411385260a3c1f940f7814203ec07b40fd82c62f7a07dc1130312063440040f7806602841708019199a02a400f8259184600cc06bcaff00fe2a3a054c0a1006621d40548057015609643d68875031a0bac1708117095a21ac2498c2681570d0c201885481531eb40508875031a0b8400c8ccd006602a42ee834d10aa0d0c57c806d02f902a63d680a110ea0634170803305d60b6419680a91102045c4d084ad10d6120c2d180d709260b0c61340a9865a152c32940a181561ce405583f50142210405481cd11020a4c14782df10d600cc04c80f700ae20242d380fb0f5a129404c80fb018e1eb207dc2110a7e04040c4829d081619bc27786ef03c103de06880a904b6085c05583f5014221040e68881013215140628019073e074c1df80fd1a8603dc0fe8d310fc603ec3d68249023d074e2ed828d0522289c27b836e839b0e642ea88310e72015c10a870d0f9613dc0478a27077e18fa054c0ab014221041fa80c505260a4444380a90b4e0734404824703a622042a1839b0732154c42a88310e7214441e080990ab21644343853c83a7202444380a90b4e152c10585ed072a20c439c81d311b1073605588870152028442085e70bc621544408739078202a42d382111bca026430e86250c361bdc1ba84ed03c102861fa80ab07260e3c1c58739110220c410880a103b20cb446c85ed0dea180c2b2817d8196) (q (ReplayFast.packedGroup 6 0x8ec2a887170dda33cc3e740558a46003c02a82390f910156008801f018a01ec196800f0b6a154437a860300aa379442182370f71015600f80c5001e1c7411b873c803b148c00f80c5001e007402a85510dea180c03686450a6a1ee4323871c80db01ec19680110b6a210c323873c80ab007c0628033001e1f2441f87370a6a026432280a7110a187430d80ad0305007600f807b001e072400e883f0e6e026434780e5012a1e343b6847b034e13a200ec5230aa21bb46798de88023007c03d801d006602ac00780bd100a004429985310a6a1fb43fc87b5052e08143f4838f0fe21c9400cc09903ad0046055801f018a003c322880d00461fe402a80ab003e01ec01980bd100a145c29d832d002200641ca87ed071e1fc4392805306a602640ef81eb022a21cc375866d0b12161c363840503ba1b9202ac0ab00461fe403d801d051a0a443f4829706de1fb2011c01f001e0a4c4ed401f80f6007401980ab0142008c3fc801f072e1fb414b88f6803f02ac02a80230f6a02843fc801f00f600741968033001e10dc4028561193e081404b87450fda0a5c3f4838f0fe2026c43983bf1a520d5c2d040238142007c02a807b003a0cb4019800f0b9606640e380a90ac2327c32280970a5220bc3e488610ea60a5c0dc8201048a206c1c7883f0a82026c06e811710d2038c3d58265004601b4072823b0f19008e0828023002203e40cd80190df501b6007807b003a071c322852910c20a5c17080190066327c03a806d021e037a071c1010926347206fc861001e158403d82d904ca066c2cf878d159e118c538406d801e00cc64f807b038e1914294875305c2006403a8ae300da1eac13280f081bb007c03d832d0b96003c02a80a10152071c322852910c21f241f1863b0ed902a603d832d0b72007401980ab086e0e5c07a40a1803e01ec19680ab001e004400c8531038e191421b89a100a5007e03d832d0156003c400801f10e216d443e80a10a62071c32240a181562004007803300f60cb400f88710b6a21f464f874f048a158402a87c50402007404b882b069e205c1c7883b013621cc6b283bf0dee1684684826501f609b204bc07b001e0bac16c8ce91199007e03d801d00660e5c1bd800f00661ccc03d8397105614a42a180550f8a02ac149828d0522268400f876b038e025c28880dd014211fc22e405580f60cb4055800f038214d43228055100221f42da821510e1015600785350382191403d832d006602ac008801900aa10da03dc4030067138406f80a9002200640198053018a003c32280ab05260a3400c82e1051e069c0d086dd05be33340888499065a137c26d842d025201ec3c287730f0e1e4c24b824f191d01ee24c828d051e182c31c810f1b32219442d87a3092e2b22019c0df015202ac0078023002214c429a80330ff21d7c3da81a70ef603e407284068067003c29a85290a2600cc06f80a900f61f243ae85cd0416153c0d086f705921e5203dc0110032014c1008033001e14a429880df015206040d381a102260cb42e6807b0f1a1eac3e782430d4100ce05587f501be02a400780ff0f7a03dc28985310a52211c075876501c600ca075c1a703421e0c3d0824301d500ce42981811a2200cc0ce878281ef02ac3fa8201018a0604007864510b2091c136866f0316040c07b832d02221b740ff8765108e038c15f410388f611d43c187cf108d03fe06f80c5015202ac00785350c8a040c26d80fe8207037c062800f0a6a191405587f5015203dc07fc32d042a044207bc0c50c8a2164123818105260a342d385df085a214c12a884681d708040c08293051a09b4337818b0f9e072c42380dd1bed037e00781c701be0cb405582910526140414140df8156003c07b80df020502a605580ff065a02a4280800f05260a440e38282815303fc196800f05260a3414880c50bbe174408c811b09ba05440758177023e05f43c6857f050602a434589d513160d94417417d841609c433786ef0152349c2a785190f6d05de116800e81d7003c116811f031e06243c687930eee1dcc2af8105041609bc075866b091e163a0a8c239001d047e12382410fc9046e11d800e8233003c11d80ff065a003c149828d0226275c055877b01fe0cb40078023002208e42bf80f904ed044e2be800e81ff02ac00780230022169c07f81110ac208e408180c5047634d432280f90232044c3bd4119801e02ac0888103018a191408c85cd02261e3208cc00f0f06044e2c08276820705443fa88050b92200207fc5a70156003c17582d90a52137436e89a101ee1584674858281ef081c08187f481c3126c54a40df8a521912055c235001d02a6299828d05220dba050c115004600440798293051a0384298843508ea1f1406f8788812f073c32b86410235025606e8293051a1f2407180df10c21e34298866080af25dc4b8895100fe2742019c85302321e82010ca1d1825007e00f876b0326200200fc19703321d7a007c4dd00660bac17080a1001e0414010801f00ae025c05580dd012a095c05480ed01ee045c2ec84a902ed03de00f85a701ee11844308d0d0f7d02a6055809700ae008405082a9034a037400f85a70151025605580dd012e015c010801f0b4e028404a82a9034a02a6054846501ef1f1468688708153007c2d387751a1a1e3204ac0ab001e0414050803305d6) (ReplayFast.packedGroup 6 0x624464417383320634457416f8102020c51e4149955e05dc55840ad949e2b0455e80ad1535047634b8cdb125e16d4488409f91a2047442881950b7a2482046cc35120a2e1203cc04d0daa0e3c15a405585f20152025c04b003a014419c8079175a29ac5e08ccf0e3e0c1c5b68bc302a202dc37c8b3080f30234025801d00f2027c1078ab302920ce4667871f016e243204fc01d0096023403c816f0292010419c8ccf0e3e1fdc66680b702b6027a0b7c7f7152901e60288339199e1c7c3fb80b700f10236025801b18bd012e203804b065e0234041808d003a0ce417e80510e3e02dc6168be3170a116c5a2408d80960cbc025801d157a010419c871f016e0b04374837115822974527831507d20c9a025c01d00a2006c06d804b05ee023404183390e3e02dc667805118362dfc37c8b40811b006c554404b9552020c02083390e3e02fc0258ccf00a2019c2288c09061e00dc0468ca2827b0bfc0b740db81b62a2409e8a788203006c00c40eb858e029c2118015008a010c09783871245011e03e8ad2803b03ac02382c10dd20e1419882af020200740d2416f86aa1ab467a401d838e13440aa801d0bed05a658982f115a5045e03e8b16820b2c5c63b8b8f0176243200ec01d0dc504060e28105022e04046ca411780fe04160de81c5020303ac198804708a213446c581550bee007437182c1070a1ba2075c01b18be006c554807f1621036e0a1814917b9006600c8747182d006600c8a3501022a2200cc083003102ae18a8319161d01e603c8bac814f00dc163836b028d00760b682750361006e00d801d014e02ac19c8051199e026c38f8723016e2794500899d12ba27444de8303027e1be44c840ab814e2c5c00d81170156029c0ce40ad87d60e9c01240ab9566029e00e801b014e07143918ccf00a2259404189cb13b227544d8898a814f007400d8035014e020c03f80eb06d1029e019801b022e2a3a019c081147900961b280310375007601c801b8036009400e8339199e010438f8ccd016e056c01980a7175a29ac5988bb716da2f0c0a883030df1029e19c871f016e333c03c8ab30292027c181890c813f2f9c5c38c43013e2d1a03ccc0b15162f7c5c08c2116860c0c22d40338036007401283390e3e02dc03580a7006602ac0418a4f00f229540868a6c815702f45968b6b032e2eba053c2b90222020c6084033803600cc0418a4f00f20ce438f80b714ba043455e4079804a01c60418a9a806700745f1801b06721c7c05b8ccf004a00740198b45170a01c40a18a8e80e30bdc54786f9185900ce5438b3f16fa303c17e845a804b123400d401d8036012c0b98339054e1144268816f0c8601e437381c71b16350422081b70a0e1a8c14085a1014e06cc240821b0806007200dc1b9038e0a9c268845102020c3c01b815501f2078c05585f705422b3c4a2816d02d204b4019857101b6006c2d084a905ce0094038895d135e27f44de89911402284c1d3814307d605c2038c1b9038e040426880f9061e02ac0aa8acf0bee04b4153816901b61144019816d03c600dc150801b0b4212a41738025128a15c4082807112d625e44a3896d12f60e9c1f4814302e101c60e384d101f20c3c0558155159e17dc09682a702d2036c228803302da078c01b82a10036168425482e7004a01fc4b2402582da00dc012401b883e0c3c2688451066a02b46c5801b002601c46728d0e804b01c4687807701160092082c1c100fe25a408241c19292041601b830f09a20b1c211810b01f60a7c019841f110605b40824101820206e408d8b16820306e413e803f038201fc5278a9b14ba040455e41c185162d64559840717ee364c3168b8e837306940dc81bd9b2e28f20dcc07f1b290696559819f962e067603e8c2282030be415c86da80db01b40418ad915f6065c3c5406d85720bdc4fb8a2d145e1b6c036827f0201066e5aa8b8b0df231ba0cbc2f705721b6c036827f07de30d20c9c07d14d5062e03e8c2119aa2e020c1c36515a505f61838dea81bf00ac0148b30815b037c056417787d62ae20a8c149027e2e7a046c40d004a0d74046411f9822126c57f40eb856e0ae4075411b80a227d415c8b0882331c8c27f8723014e333c28183b2822f134409486788227333c51e4111867a0a9c50b40d988a60362085c30f037904162cd84aa8207100c565410187de290a07fc05115d103ee0c08469066d03e60aa8d6c81ef2ca425e8b2681eb030c6a640f1891a28ea075c6c1161103a63608ad681cb014459040e38bfa076a06fc3350762115c04740dd95e601445f140bd95ca01445d540ad866a362c65f808e815713440aa857b1aa5003e00784728153003c42b40a7801e0f82050c00f07a1026e00782ec812f003c2b14095801e03a2047c00f05e50096007802480f7056446e407581161a22036c2b9133d01561d383e9077500ce08487ea8047003c132810a803f14ac1b68dba803b1b5c2f9401980fe2bda008c07f15fd003e008801f018a01ec1968033001e00641fa839b072a20bc2da88330c8a14c429a88250f6e08ec33d877c803300cc20083f5002200cc1cd838f0532003c00e80230a620154430872d003220da011c011003e01ec196800f05260a3401185b513ae218202ac5310a6a1efa011c01f018a003c322802310c900762918011001e007402a808f0e6e)))) (q (q (ReplayFast.packedGroup 6 0x13404b800500ce364c5578a95074e0a2453d806500f101360338097000a003c6c8804d0512017c04a807917e612fc2c485a700360fac056893301a22ce448e818f00e901e625f8321089e057c03c404d9b22001462081bb000a003c0338097074e2f9c0268c39097e113c0af882d0a8d0136199804d097e162422783cc812f01540028c22812b02cc1d68b8a80f31a143c04005801e169c00d80ad012e025403384bd0b12003c44a8005097a0fb42c489330572249c1cd8395071e24f4494892b0422041a002c4bd0b12020c1f68933112a0bdc002887705120c844ab8aa5074e01e449381cf1a9218bc1cd8395014a112c226893d125202a430f407985120adc6a78a69037e29e2002c321009a0ccc03c8005199a10e41a2815b056e127c36182b10db202dc1b886b3079d025e038809580aa025404b8067001e006c54782f7051212f41f6809901460b2c3488c2b02662f8a051c2b91832036c5a083a700e90266160897c812f019c25e83ed0b12003c2d3801b00a202b44998895019a03445be88a5123a091405c8096800b001421c8078812b0254203805500ce003c2d3801b015a12f41f685891266028c6a7839b072a0e3c44a893d125224ac04c832a815b168c6eb80f48147353c15b8d4918550256007807780a23042033c06700ed01d61b98cc701b1019e027801b01062b22024c0f902d6059c0aa827d036a019c13c8121036e012464a82d5012a15ec03a405580a2003a027c00f00360144619400f8146013c55880a3009e003c610807d1629013e051800f015a16241908055097e02f406480fd009e2bc2064c0a3015a015405e84bf064216240b0807d14f6013e227804f0a4d02f62d380bd12ea002c57340bd8326033c0054055815a028c00785a7038e002c5d68a8b15f20c842c4801b17be06bc02a40ad8146003c00d8119184d028e0b7800f151e003c0084097841233aa03bc01b18fd015622781630ff6013e326849c801f169c0c081c70016006c13e80f91bae003c027857100a901b63d9898c80ab364c02a840715662fdc0a1810480ab04741f38d9300aa0a24203806d01ba2c9c51e8ad715be2c8c0a1844f026d01b603f8ac1157a29743578a4e80ab01b46c98077012e29dc51e8a9715322a7c2278055074e1624355887b08dd025e125807f15de2b6c5688143011b0ea40b84077817a01fc533406d868203dc03f80ac809f05540078d2f0bed003e00d800f009e01b413d827300ae01dc00a408b803e1c32036c01b001e013c005803700da0f9c039c80b01d501b601b801b00da01cc04f85a303e6079c097842280e7006c06581b3072e0e6c0a3406d81de0664611404f861e055413e82dd0c521224212809f08aa34b410a81e70339003e00d800b001e013c0368a2301a2006c0d7819502f2025a036c00f1382364c00d809f0b4616740f981e7062204bc16e813b00b60adc16080ad0032041403f806c809f002c007804f0462006c0bc80cb138206bc046808b03660e6c02d89a1043604bc0518109008a063400c80c900e60ae407e40c9924a243c2d78926812f06440eb80fd120e2404484408d920e24242d788f8811706bc0bc819103ae03f448385c70395013e10a82dd062214ac696870d03ce070a007c01b02aa09f416e83110b3a027c29581bc801704040c2808d046a023411c801b011a34a4098811d0202015c005800f006a202c3ef80c9024604ac0bc80cd02ae16042bd822d1ad21444134808b03f9003e0ab81d0801703cc046847d026200d4080801b00ae002c405833b001e025c344835b06ba0d641d0804f012903ce046847f006a014c00b823901e504c60988d2f03b104c601a847f1342211410a8130823b1a5c08e81db0b9a16ec49e41db823a1a5c48e85b3123106be07781a4833312fc63f410182a600d400d819904ea04a408081fb035d040613a82810201075e63a83eb18f506660a9870682631e6405a4119956e01f458d41018252200a077c4c9097a30ca065c5a30b3a079c27b8d2c81470b5c172408d811a028c02b408d82ae0b74213842105b6006c0468a2304e603bc4dc827b04e601dc0658229011632ec4f040ef811a09ec13980770cf902360ab80a305ba109c00d808d0aae03bc091823d1a2e027c66e8100811b055c051801b05ba10a40bc89c102e61e2c69d8c23011a30aa080c1731869028e0ab827d0e0d022e04580a281b30bfc67a409b81361c8a03cc33300f1007e163801e8193108406c40ab89720b12054c53b09e5012e0558c5d06462c3200ec0a90191006e025801b033204c4080801d02320ce40eb411988f204620ebc45103ad076601a821519da014a0ebcd8b0e4504c60e289ee81470dfc0514101809604c40cc801b02021c8c4ac89cd010627c20e8c0350549073e5538aa3154a0e9c17741018262066408041cd810630d2098c04b08a213440a982d51b1604c20dec70d0379061661a818506c62ae20e5c8fb0b5a23f20e4c57b044a08f20e0c12b03a209ec10e4195925e065449841bd934206d20ddcc4107d6310a0dcc1b907d60fbc61041b998520fb460f41b3926624c42d78910836309f411e82610ada067613e81c28333022402541958b5224ca0c8c3ef07da2aec03f8b1e831b0ad41c782b2830b30d40408083148505de08b8ab282e705cc0c8818f030a23e20b9c173116a) (ReplayFast.packedGroup 6 0x340028018801b1234006800f000600646678005800a035a00ccc23000b0064246800d003200e4006801f038a006c00785a700320c3c01b82c70216029c0a384251a66005421180450aae334c09781ed03ce224c37f817308fe027c00280a1043e0f641d1401f83a600642468b16803300640408083001e00340898002803300340078003199e0692006c00d00ca009a006c027091a003406b8c23001b009c246816f00c6003c2628027006e169c24682c71016108c00685711a5e0124010805907f2011c00c8a37156229ec145831f074e023a006c027002a010c02282c7001a00b43a184231a6600dc246800f098a012401081c70ae6007c4778057126203b402a82a3123602341cb80230345011e027804680b3169c1d2836d0b0615841af82330239007e024802d004e1234163800f098a00dc2d38021038e01c402c808b1236007c2ab8d2d115207a40f3818702ea241a02cc3e70a9207041d1893b0706173448d827300b101c62d38149009e0eba016c071005a2a3a038c027091a01c4016801080e3308c016c071004e00b4246803280e3020c016404f860a1314049837306c218446dd83e5082220f2016c02d001e131401382c7009e0564469404f804e12340278027057a003c01680270ae6018c2468071012e0f9c1fc80b302e20eec51b8a5b15621aac0428606812f009c00a80450846003c2d382c7025e334410d892304f6291408e4071801e13140168027052a0aec3418625014a05644484027812e2a3c0388026812f026c04b8a9a8137020c0134097804e1a640b740938ae60dcc0d4860f05a63072013c0271845023648d8189120d009e0e98027018e2c62013c1d30126053419f800f004e126c66781bb18822d1c5c385730119009e5828b1315a62b74013857307520c341b9409381c228da047cc690d9a286a026cc0918322dfc5a0827f0db5003e0478a8f001e333c026807f011e2bfa048c3a9010a35f43bc83bd0122024c4d282030cce34142b2408f801e0134667816e80e301fc08f405584f609cc0fe404d98462acc0078ccf022d0086557804d183d003e0108055091a0614201800e80ab0154010808f151e01c400d80990065023e0108055011e01c400d80990021023e0108055010601c6160801b00e2309c6058a8b18420a241818b4317be25f42278af914162e02038cab30036026408b405580e201540e68aca80e3015404780711821023e02a808f0e62025460d8b411832049c5bf4095970a30ac0cb8b44811f100c13f8083050a034c03dc0b700f32af452e810d149d019e56089970d2618045264055804232042018d9304fe15fc2f985ef0aa601546058a9518862e1c5a3809501a602dc275813f17cd01566c9806700aa308a033c285155e296c36d8a4a80ab364c08b801b01a602dc05f8d4b0a120e1c1b7839d056e28540cd813f17e5009e0c18b1280430154013802115221234580402780ce009c02a8c35151e01e4246801080f30bec03c807b09361b0c4c98b3f016e21e437c8b7c80f701fc02f82fb062a270457d878b05120e9c1f4836500ea0ee422f8cfc80f301fc13f82fb038e100c28080d3016e01e424d8041017e030c59f8b7d0df221e401a8a0c80f3270400c8afb03561e2c0868ad880cf0154545802700ce0c242468af91686242c0c540679816126c57c8c0b183e0a241848b431702062c22f8a0a80ab01540338c5500f2126c0338081164901e60338c7c80e706fc5f3406780e6131c0338055004e01e40418aa1152e255454983e9074e0a2c4e0840300f6212c04d811101562a7a03dca670296131c201807a80f301cc2638027062a019c02a833f0512126c0418081003227dc15c83a7132e1a4c69c8a3080e72acc039849b022d01ce0338055067e009c54a8c411872017c0a683a7138201cc5db802b00f201f63048dc680f30c6c2248be680e730e40a6805f13ca026c62487190c120dcc5a3406780aa009c03384c7010601e424d89c707d2202c01a807280f3020c26389c11326299c0a584311a320564472407388622ccc081892c80cf0154044802d188a126c559807d15ce10540b4405580aa12340b74065891a3092031c309060a2aba02ac48d02ed013e557804d80fa2c4a024c14d028229ea016c14b029a29aa013cc2d18ee02040138b230936314a013cc770102020c078400f806e00e4039400b814e343c085400580060c3c2d3801b013e1aa42d18005015a07cc0f3833b001604bc3f940058ad216742b5808e800700140078027188631bc5c680b318de0bfc1448ab1005a2fd400d8c7b156201246108063027e113c03486110c1217ec654865f0d6219cc0018d231b090126558801b18f628044ff80f900922fd40ad82cd1785009e0028ac10106003c002802700a22f82013c04f062e01340078d93000a01ac2d3801b089e01540328289005a025c0aa827d01f2009c6eb807911e2050c0334079889e0c5c2c58078812f017c6148bb11706050c49b40798b7600b4035806701aa050c034861105a217ec3498135068a01e40ad82b902aa328460d407991ba0334448889f04121852013c02d0512017c0338143119201a40aa8609004e30a2033c0ff176101960288c0e80ab013c18b804d00be003c6c9800500aa30a460781b917060a241d48d870dbd0136002800f003612f40288c2e800b)) (q (ReplayFast.packedGroup 6 0x403d40038022291c00880210036000c02f80350022016403b8ca70af20074307805500ca00c41b9401f803e018c01540038022000c010c00f085e231a001c039000601040408011057a008c0218021008a0eb4031402380fe0c2466a804f002e008c0164041802200764a7800e8007003c00881f1118e004415e804b00060104039804d003a02ec145805710bd018e184828b063e003202dc001001d012e035831f0095015e224807080230044655801a80230044000804680230004007805700d6043c008805d1a25015e000800680230004023801100cd00c60a180608023003c02e80010112011c033806f06022ccc144803105820cbc02d81150022013403880570892039c47386348047269c0114019828600643fd40038006018a040c00301bd01fe0018dd880fb000c641407b800631fa03cc00313f901de0018ab480eb000c50740738006296a038c00314f501be0018b5880db000c5084067800631f2032c003178d01860018bf880bf000c63c405980062d6a02bc003155d01560018c7280a7000c638404f800631ba026c003156101260018c46808f000c622404580062ce2021c00316ad01060018a4a807f000c624403d800631ea01dc00318e900e60018b8e806f000c4de403580062e42019c00316d900be0018c76805b000c5fa402b80062fda013c00317f500960018c608047000c62e402180062d3a00fc00318bd00760018aa2802f000c5e1401580062f22009c003178100460018a6a8013000c4d7400780062aca002cb1700070014041833d004600240028003000e2bfc1b482b70be2101c0018005000e046c588832f164603941d383e915ae110c03a40098006001c03b8b08800b0cf4016815d147a000e03f833d001e000c00980350252054c029803d0011000e03f8025002a0c64030806b00220b0402d800305122b040028017157a2b2c5408589089e058c0364017867a004c00d8ac8800b001c19e8005024a004c00d84db0806008407c4003800e0cf400280110582016c092812d00260c64030806b00362a5c54f8a9907d229dc2278163002e2a840018589034e068403687af0b3a34a40d884f703a9005e003833d000a004c00d84db0806008447f4011867a0044142831915822af41f48017149d00561978013000e0cf400281c502720fe415b815504fa009c069801f016e0304371829b035a056c03c833d000e364c03588cf152e00ac5504013802a0cf434c801d002601fc592402787f235da00ec013158d005e17b867e802b004c0038c548027004c00a8007067a01740024015867a008c0038b0900fe004e19e800f006604a401a833d00221a6400a87570026005c01784b9004e2b24380842b02da0072017c0330be20adc01a880b067a004434c8289000e00bc51e89d300c218bc2248a80804b2af400a8ac107d20e9c0088341004a293a019c015002236645608abd074e0fa409e8a4e805f0054560402d8302003a00ac33d002a003a015c3ef005900560e383f904fa034c09c82b700f6004654d8007867a003c0288015067a004400d8007164900564a782bd00560144003840716220c4c145800700a22bcc01b82c7002a2b7c074803b0b4900ae0288b21000f01fc15e833d0022006c028802b147e018455f82c7085e2aac145803f0be204e45388ac3074e297c5418a51010a02ec05880d5005e001a015c2bd058e01442f88abd147a2aa42038a81149e269c52e402789862b2a008c33d0022008e028800e80230044590807f157900460118011038a0cf400780271306002a013c02300fe2b22011c01100460cf400781c51302002e0aa827d058e042c005805b004e03ea011c011004601fc527807f007e018401580330072101a019c28b05f200bc06a8a5d07520214071402b80fe2a02013cdcd039100460088027165601fc566402780220cf415e800f164e01fc5568027129e29ca013ca6114a6269c542401180222c9403f8ac680230cf4007894f057a009c5888a3d080e0a2c0088ade804f008c19e800f129e01fc1458407088e0c5c17c8a8101aa05140b183c907522972011c07f057a2aa2010c26302fd0046015814f13f201f2007c011151e001424680110066003a008c005091a009c041800f95660014246819e801b31a43048dc8800b0034608801100460bdc0068005001e1cc404a804c8023004401080110d320034608402d863201bc30b8344802300340088a8e804f035c6114011804600340084023801a308a010c01b01310036006802715350036006802101062af2010c0230936006c0108027050a00140118ccf001a12d4033402781060032011c16f001b001400685a7001d00666578372801f13a400d84e6801b364c00280c5001a006c0078c4b13ca31044e280410042006400d8c4918720a2c6678c43074e19cc0398bb6801f003400d81770042003c5594019806a02d402981230031008666780050582264c6508da70daa016c3f7843f06fa0e14273855509f2100c156400f82ee0104006801b000a03142738403001e00d405a8053024636f4069870f003f13d4281836f1b35006638789b71a99003e006801b015e05dc22c8d9302a2333c63f8c71001e05ec04e8b30801f017c1448c7718be281c5ac836505e20dcc20b84130c12183c3098165198a021c37e817c801b05dc24d8c44800b) (q (ReplayFast.packedGroup 3 0x1c000806f0002000c00d8011001e071c004806d001600fa004c0030022011c00781c7003a002c03c8009003200da001c003000200440238053004200bc15e8029074e007a001c00100060044024801d00ca015400c806080070004006800300f9003600080110052000c184800f00ea00fc46382bd007a0094025803b074e0a2c00680268023016c03584b1000201740098011028600aa008c001002201740098303005201a430885fb0ff6014c014830300d2183c662860d0c3218246548365012200e2009c1290002019413e8001002600cc0e389ab056e04e400b86af01760fac35a8015082212da008c2950022) (ReplayFast.packedGroup 0 0x2003c02880050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20194 : (runProg 6 (evenMask 217) (s20194,get4 s20194 0) p20194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h68 h78 h80 h85 h94 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20194 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1395 27),Z6612,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z7621 u85 85) u110 110),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3333⟩,⟨⟨(R u8 Z363 8),Z4724,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u80 Z1649 80),(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2799,(R (R Z7814 u52 52) u116 116),Z2799,Z2799⟩,Z3642⟩,⟨⟨(R u27 Z954 27),Z5569,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1911 37),Z7115,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 Z2936 121),Z3875⟩,⟨⟨Z1201,(R (R Z6156 u52 52) u116 116),Z1201,Z1201⟩,⟨(R u108 Z2201 108),(R Z7335 u77 77),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u94 Z3202 94),Z4342⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4592,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1469 u30 30),(R (R Z6690 u52 52) u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2574,Z7662,Z2574,Z2574⟩,Z3434⟩,⟨⟨(R u91 Z557 91),Z5219,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1761,(R Z7000 u70 70),Z1761,Z1761⟩,Z2837,Z3716⟩,⟨⟨Z1016,Z5751,Z1016,Z1016⟩,⟨(R u37 Z1972 37),(R (R (R Z7159 u52 52) u110 110) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57),(R Z4076 u76 76)⟩,⟨⟨Z1234,(R (R (R Z6277 u52 52) u77 77) u116 116),Z1234,Z1234⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z7496 u85 85),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,Z3260,Z4396⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4644,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z1554 27),(R Z6899 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u116 116),(R Z7742 u110 110),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3512⟩,⟨⟨(R u80 Z757 80),Z5441,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2869,Z3776⟩,⟨⟨Z1099,Z5872,Z1099,Z1099⟩,⟨(R u8 Z2030 8),(R Z7229 u74 74),(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u57 (R u27 Z3015 27) 57),Z4200⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2388,(R Z7540 u110 110),Z2388,Z2388⟩,Z3277,Z4452⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4684,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1592 91),(R (R Z6930 u70 70) u77 77),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2764,Z7774,Z2764,Z2764⟩,Z3578⟩,⟨⟨Z896,Z5493,Z896,Z896⟩,⟨(R u101 Z1894 101),(R Z7082 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2906 u116 116),Z3828⟩,⟨⟨Z1158,(R (R (R Z6086 u52 52) u70 70) u116 116),Z1158,Z1158⟩,⟨Z2117,(R (R (R Z7283 u52 52) u74 74) u116 116),Z2117,Z2117⟩,(R u121 Z3132 121),Z4276⟩,⟨⟨(R u27 Z1372 27),Z6486,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2431,(R Z7573 u85 85),Z2431,Z2431⟩,Z3307,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4548,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1400 27),(R (R Z6616 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2523 121),Z7643,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3372⟩,⟨⟨(R u1 Z417 1),(R Z4952 u76 76),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6973 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2803,(R (R (R Z7838 u52 52) u110 110) u116 116),Z2803,Z2803⟩,Z3665⟩,⟨⟨(R u91 Z971 91),Z5583,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1915 37),(R (R Z7133 u52 52) u116 116),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2940 121),Z3882⟩,⟨⟨(R u8 Z1209 8),(R Z6186 u74 74),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2250 108),(R (R (R Z7358 u52 52) u77 77) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3219,Z4356⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4606,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R (R Z6697 u52 52) u116 116),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨Z2586,(R Z7673 u110 110),Z2586,Z2586⟩,Z3445⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5413,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1773,(R (R (R Z7005 u52 52) u70 70) u116 116),Z1773,Z1773⟩,Z2853,Z3724⟩,⟨⟨(R u68 Z1027 68),Z5813,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1986 101),(R (R Z7169 u52 52) u116 116),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2973 121),(R Z4092 u76 76)⟩,⟨⟨Z1242,(R Z6350 u85 85),Z1242,Z1242⟩,⟨(R u37 Z2285 37),(R Z7500 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3265,Z4410⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1564 27),(R (R Z6907 u70 70) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2710 37),Z7746,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3522⟩,⟨⟨(R Z776 u77 77),Z5460,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R (R (R Z7032 u52 52) u70 70) u116 116),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,Z2879,Z3786⟩,⟨⟨Z1107,(R (R Z6036 u70 70) u74 74),Z1107,Z1107⟩,⟨(R Z2059 u72 72),(R (R Z7251 u74 74) u110 110),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 (R u91 Z3041 91) 121),Z4228⟩,⟨⟨Z1307,Z6454,Z1307,Z1307⟩,⟨Z2403,Z7545,Z2403,Z2403⟩,Z3281,Z4460⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4700,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1603,(R Z6950 u70 70),Z1603,Z1603⟩,⟨Z2775,Z7789,Z2775,Z2775⟩,Z3613⟩,⟨⟨Z913,Z5498,Z913,Z913⟩,⟨(R u101 Z1898 101),Z7090,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2911 u116 116),Z3854⟩,⟨⟨Z1181,(R Z6104 u74 74),Z1181,Z1181⟩,⟨(R Z2141 u44 44),(R (R Z7307 u77 77) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3142 121),Z4296⟩,⟨⟨(R u91 Z1380 91),(R (R Z6556 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2437,(R (R Z7591 u85 85) u110 110),Z2437,Z2437⟩,Z3311,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1404 27),Z6624,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2541,(R (R Z7648 u52 52) u116 116),Z2541,Z2541⟩,Z3378⟩,⟨⟨(R Z481 u14 14),(R Z4962 u76 76),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6979 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2811,(R (R Z7850 u52 52) u116 116),Z2811,Z2811⟩,Z3689⟩,⟨⟨(R u91 Z980 91),Z5734,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,(R (R Z7141 u52 52) u116 116),Z1958,Z1958⟩,(R u121 Z2945 121),(R Z4056 u76 76)⟩,⟨⟨(R u8 Z1217 8),(R Z6204 u74 74),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2255 108),(R Z7374 u77 77),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3234,Z4366⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R (R Z6888 u70 70) u85 85),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨(R Z2590 u116 116),(R (R Z7682 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3460⟩,⟨⟨(R Z640 u14 14),Z5422,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1813,(R Z7011 u70 70),Z1813,Z1813⟩,Z2857,Z3750⟩,⟨⟨Z1044,Z5848,Z1044,Z1044⟩,⟨(R u101 Z1996 101),(R Z7207 u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2977 121),(R Z4106 u76 76)⟩,⟨⟨(R Z1251 u72 72),(R (R Z6386 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2316 101),Z7507,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3269,Z4420⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4662,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u27 Z1571 27),(R (R Z6914 u70 70) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2729 101),(R Z7756 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5468,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u37 Z1879 37),(R Z7043 u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2889,Z3814⟩,⟨⟨(R u94 Z1132 94),(R Z6056 u70 70),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2063 u72 72),(R (R Z7259 u74 74) u110 110),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R (R Z3076 u44 44) u52 52),Z4242⟩,⟨⟨(R u94 Z1344 94),Z6464,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2411,(R Z7555 u110 110),Z2411,Z2411⟩,Z3292,Z4472⟩⟩,⟨⟨⟨Z346,Z4712,Z346,Z346⟩,⟨(R Z1631 u16 16),(R Z6956 u70 70),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2779,(R (R (R Z7804 u52 52) u110 110) u116 116),Z2779,Z2779⟩,Z3619⟩,⟨⟨Z925,Z5505,Z925,Z925⟩,⟨(R u101 Z1903 101),(R Z7099 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2928 57),Z3861⟩,⟨⟨Z1193,Z6124,Z1193,Z1193⟩,⟨Z2170,(R (R (R Z7316 u52 52) u77 77) u116 116),Z2170,Z2170⟩,Z3158,Z4312⟩,⟨⟨(R u91 Z1384 91),Z6572,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R Z7601 u52 52) u85 85) u116 116),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3315,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2562 u52 52),(R Z7654 u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3415⟩,⟨⟨(R u27 Z522 27),Z5213,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1734,(R Z6996 u70 70),Z1734,Z1734⟩,Z2827,Z3696⟩,⟨⟨(R Z1011 u52 52),Z5747,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1962 37),Z7149,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57),(R Z4066 u76 76)⟩,⟨⟨(R u8 Z1221 8),(R Z6261 u77 77),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2263 108),(R (R (R Z7393 u52 52) u77 77) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3247,Z4378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R Z6895 u70 70) u110 110),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2594,Z7733,Z2594,Z2594⟩,Z3495⟩,⟨⟨Z737,Z5430,Z737,Z737⟩,⟨Z1819,(R Z7015 u70 70),Z1819,Z1819⟩,Z2862,Z3758⟩,⟨⟨Z1068,Z5859,Z1068,Z1068⟩,⟨(R u101 Z2000 101),(R (R Z7219 u74 74) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2981 121),(R Z4116 u76 76)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6417 u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u14 14),(R Z7525 u110 110),(R Z2351 u14 14),(R Z2351 u14 14)⟩,Z3273,Z4440⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z4672,(R (R u68 Z191 68) u76 76),(R (R u68 Z191 68) u76 76)⟩,⟨(R u91 Z1585 91),(R (R Z6922 u70 70) u77 77),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R (R Z7765 u52 52) u116 116),Z2753,Z2753⟩,Z3569⟩,⟨⟨(R u65 Z866 65),Z5479,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1890 101),(R Z7056 u77 77),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2899,Z3822⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R Z6068 u70 70),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u121 Z2096 121),(R (R (R Z7268 u52 52) u74 74) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3105,Z4256⟩,⟨⟨(R u27 Z1364 27),Z6476,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2425,(R (R Z7563 u52 52) u116 116),Z2425,Z2425⟩,Z3297,Z4488⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4718,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u94 Z1643 94),(R (R Z6962 u70 70) u85 85),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2793,Z7809,Z2793,Z2793⟩,Z3635⟩,⟨⟨Z934,Z5538,Z934,Z934⟩,⟨(R u37 Z1907 37),Z7110,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u121 Z2932 121),Z3866⟩,⟨⟨(R Z1197 u85 85),(R Z6148 u110 110),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2195 u44 44),(R (R Z7329 u77 77) u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u94 Z3188 94),Z4326⟩,⟨⟨(R u91 Z1390 91),(R Z6605 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7609 u85 85),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3323,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4542,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1397 27),(R (R Z6613 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3337⟩,⟨⟨(R u8 Z369 8),Z4726,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u80 Z1651 80),(R (R Z6968 u70 70) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2800,Z7815,Z2800,Z2800⟩,Z3660⟩,⟨⟨(R u91 Z964 91),Z5574,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1912 37),Z7116,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u121 Z2937 121),Z3879⟩,⟨⟨Z1203,Z6164,Z1203,Z1203⟩,⟨(R u108 Z2203 108),(R Z7338 u77 77),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3205 u110 110),Z4344⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1470 u30 30),(R (R Z6693 u52 52) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2577,(R (R Z7663 u52 52) u116 116),Z2577,Z2577⟩,Z3437⟩,⟨⟨(R Z560 u76 76),Z5220,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1762,(R Z7001 u70 70),Z1762,Z1762⟩,Z2839,Z3718⟩,⟨⟨(R u68 Z1018 68),Z5752,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1973 37),(R (R Z7163 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2954 57),(R Z4078 u76 76)⟩,⟨⟨Z1236,(R (R (R Z6278 u52 52) u77 77) u116 116),Z1236,Z1236⟩,⟨(R u108 (R Z2274 u76 76) 108),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,Z3262,Z4400⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4648,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z1558 27),(R Z6900 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2645 u116 116),Z7743,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3517⟩,⟨⟨(R u80 Z758 80),Z5454,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u108 Z1855 108),(R Z7028 u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2873,Z3780⟩,⟨⟨Z1101,(R (R Z5938 u52 52) u116 116),Z1101,Z1101⟩,⟨(R u8 Z2031 8),(R Z7230 u74 74),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 (R u91 Z3029 91) 121),Z4210⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2389,Z7541,Z2389,Z2389⟩,Z3278,Z4454⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4688,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1596 91),(R (R Z6946 u70 70) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2766,(R Z7782 u110 110),Z2766,Z2766⟩,Z3579⟩,⟨⟨Z898,Z5494,Z898,Z898⟩,⟨(R u101 Z1895 101),Z7083,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2907 u116 116),Z3830⟩,⟨⟨Z1164,(R (R (R Z6087 u52 52) u70 70) u116 116),Z1164,Z1164⟩,⟨Z2124,(R (R (R Z7287 u52 52) u74 74) u116 116),Z2124,Z2124⟩,(R u121 Z3136 121),Z4280⟩,⟨⟨(R u27 Z1377 27),Z6538,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2432,(R (R (R Z7574 u52 52) u85 85) u116 116),Z2432,Z2432⟩,Z3308,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1401 27),Z6618,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2529 121),Z7644,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3373⟩,⟨⟨(R u65 Z447 65),(R Z4955 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6974 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2804,(R Z7840 u110 110),Z2804,Z2804⟩,Z3666⟩,⟨⟨(R u91 Z973 91),Z5594,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1932 101),Z7135,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2941 121),Z3883⟩,⟨⟨Z1210,(R Z6188 u74 74),Z1210,Z1210⟩,⟨(R u108 Z2251 108),(R (R Z7371 u77 77) u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3220,Z4358⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4608,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R Z6698 u52 52) u116 116),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2587,(R (R (R Z7674 u52 52) u110 110) u116 116),Z2587,Z2587⟩,Z3446⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z5418,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1787,(R Z7006 u70 70),Z1787,Z1787⟩,Z2854,Z3742⟩,⟨⟨(R u68 Z1029 68),Z5834,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1987 101),Z7170,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2974 121),(R Z4096 u76 76)⟩,⟨⟨Z1245,Z6354,Z1245,Z1245⟩,⟨(R u37 Z2290 37),Z7502,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3266,Z4412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4657,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1565 27),(R (R Z6909 u70 70) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2712 37),Z7747,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3524⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5463,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u37 Z1873 37),(R (R (R Z7033 u52 52) u70 70) u116 116),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2884 u52 52),Z3787⟩,⟨⟨Z1108,(R Z6046 u70 70),Z1108,Z1108⟩,⟨(R Z2060 u72 72),(R Z7252 u74 74),(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3052,Z4236⟩,⟨⟨(R Z1329 u30 30),Z6456,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2404,(R Z7552 u110 110),Z2404,Z2404⟩,Z3282,Z4464⟩⟩,⟨⟨⟨Z300,Z4704,Z300,Z300⟩,⟨Z1606,(R Z6951 u70 70),Z1606,Z1606⟩,⟨Z2776,(R (R Z7791 u52 52) u116 116),Z2776,Z2776⟩,Z3614⟩,⟨⟨Z920,Z5500,Z920,Z920⟩,⟨(R u101 Z1899 101),(R (R Z7091 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2915 57),Z3858⟩,⟨⟨Z1182,Z6116,Z1182,Z1182⟩,⟨(R u108 Z2145 108),(R Z7308 u77 77),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3143 121),Z4300⟩,⟨⟨(R u91 Z1381 91),Z6560,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,(R (R (R Z7593 u52 52) u85 85) u116 116),Z2438,Z2438⟩,Z3312,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4568,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1422 91),Z6628,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2551,Z7649,Z2551,Z2551⟩,Z3380⟩,⟨⟨(R Z484 u14 14),(R Z4988 u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6992 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2813,(R (R Z7851 u52 52) u116 116),Z2813,Z2813⟩,Z3690⟩,⟨⟨Z985,Z5735,Z985,Z985⟩,⟨(R u37 Z1959 37),(R Z7146 u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2946,(R Z4060 u76 76)⟩,⟨⟨(R u8 Z1218 8),(R Z6221 u74 74),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2257 108),(R (R (R (R Z7384 u52 52) u77 77) u110 110) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3239,Z4368⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1541 94),(R Z6891 u70 70),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2591 u116 116),(R (R Z7683 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3463⟩,⟨⟨(R Z643 u14 14),Z5425,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1814,(R (R (R Z7012 u52 52) u70 70) u116 116),Z1814,Z1814⟩,Z2858,Z3754⟩,⟨⟨Z1063,Z5849,Z1063,Z1063⟩,⟨(R u101 Z1997 101),(R (R (R Z7211 u52 52) u74 74) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2978 121),(R Z4108 u76 76)⟩,⟨⟨(R Z1252 u72 72),(R (R Z6388 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z7508 u52 52) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3270,Z4426⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z4664,(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨(R u27 Z1572 27),(R (R Z6915 u70 70) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2732 101),(R (R Z7759 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5469,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u37 Z1885 37),(R Z7045 u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2893,Z3816⟩,⟨⟨Z1134,(R Z6062 u70 70),Z1134,Z1134⟩,⟨(R u57 Z2067 57),(R (R (R Z7261 u52 52) u74 74) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u108 Z3090 108),Z4244⟩,⟨⟨(R u94 Z1351 94),(R Z6470 u110 110),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2414,(R (R Z7557 u52 52) u116 116),Z2414,Z2414⟩,Z3293,Z4476⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4714,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u94 (R u80 Z1635 80) 94),(R Z6957 u70 70),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨Z2784,(R Z7805 u110 110),Z2784,Z2784⟩,Z3620⟩,⟨⟨Z930,Z5507,Z930,Z930⟩,⟨(R u101 Z1904 101),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2929 57),Z3862⟩,⟨⟨Z1194,Z6130,Z1194,Z1194⟩,⟨Z2181,(R Z7317 u77 77),Z2181,Z2181⟩,Z3172,Z4316⟩,⟨⟨(R u91 Z1387 91),(R (R Z6585 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7606 u85 85) u110 110),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3316,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4580,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1429 91),(R (R Z6673 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2563 u52 52),Z7655,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3417⟩,⟨⟨(R u27 Z531 27),Z5215,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1735,(R (R (R Z6997 u52 52) u70 70) u116 116),Z1735,Z1735⟩,Z2829,Z3706⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z5748,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u37 Z1969 37),Z7150,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57),(R Z4068 u76 76)⟩,⟨⟨Z1228,(R Z6262 u77 77),Z1228,Z1228⟩,⟨(R u108 Z2266 108),(R Z7489 u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3252,Z4380⟩⟩,⟨⟨⟨Z88,Z4636,Z88,Z88⟩,⟨(R u94 (R u78 Z1546 78) 94),(R Z6896 u70 70),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨(R Z2616 u52 52),(R Z7735 u110 110),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3496⟩,⟨⟨Z739,Z5434,Z739,Z739⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R Z7022 u70 70) u110 110),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,Z2863,Z3760⟩,⟨⟨Z1095,Z5869,Z1095,Z1095⟩,⟨Z2009,(R (R (R (R Z7223 u52 52) u74 74) u85 85) u116 116),Z2009,Z2009⟩,(R u57 (R u27 Z3003 27) 57),(R Z4118 u76 76)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6418 u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u14 14),(R (R Z7527 u52 52) u116 116),(R Z2353 u14 14),(R Z2353 u14 14)⟩,Z3274,Z4442⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),Z4676,(R (R (R u68 Z192 68) u72 72) u76 76),(R (R (R u68 Z192 68) u72 72) u76 76)⟩,⟨(R u91 Z1586 91),(R (R Z6924 u70 70) u77 77),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2758,Z7766,Z2758,Z2758⟩,Z3570⟩,⟨⟨(R Z878 u85 85),Z5480,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1891 101),(R Z7058 u77 77),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2900,Z3823⟩,⟨⟨Z1148,(R Z6070 u70 70),Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R Z7269 u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3106 57),Z4260⟩,⟨⟨(R u27 Z1365 27),(R (R Z6477 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2427,(R Z7568 u85 85),Z2427,Z2427⟩,Z3299,Z4492⟩⟩,⟨⟨⟨Z352,Z4719,Z352,Z352⟩,⟨(R u94 (R u80 Z1644 80) 94),(R (R Z6963 u70 70) u85 85),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨Z2794,Z7810,Z2794,Z2794⟩,Z3637⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨(R u37 Z1908 37),(R Z7112 u110 110),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u121 Z2933 121),Z3868⟩,⟨⟨(R Z1198 u85 85),Z6152,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2197 108),(R (R Z7330 u77 77) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u94 Z3193 94),Z4328⟩,⟨⟨(R u91 Z1391 91),(R Z6606 u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u80 Z2470 80),(R Z7610 u85 85),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3326,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4544,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1398 27),(R (R Z6614 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3339⟩,⟨⟨(R u1 Z411 1),Z4728,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u80 Z1652 80),(R (R Z6969 u70 70) u85 85),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2801,(R (R (R Z7833 u52 52) u110 110) u116 116),Z2801,Z2801⟩,Z3661⟩,⟨⟨(R u91 Z967 91),Z5576,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1913 37),Z7129,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2938 121),Z3880⟩,⟨⟨(R u8 Z1204 8),(R (R Z6181 u74 74) u85 85),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2205 108),(R (R (R Z7339 u52 52) u77 77) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3211,Z4348⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4600,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1477 94),(R (R Z6694 u52 52) u116 116),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2584,Z7664,Z2584,Z2584⟩,Z3439⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z5309,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1763,(R (R Z7003 u70 70) u110 110),Z1763,Z1763⟩,Z2841,Z3719⟩,⟨⟨(R u68 Z1021 68),Z5784,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1974 37),(R (R Z7167 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2955 57),(R Z4080 u76 76)⟩,⟨⟨Z1238,(R (R (R Z6280 u52 52) u77 77) u116 116),Z1238,Z1238⟩,⟨(R u108 (R Z2275 u76 76) 108),(R Z7498 u85 85),(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,Z3263,Z4404⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4650,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1559 27),(R (R (R Z6901 u70 70) u74 74) u77 77),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,(R (R Z7744 u52 52) u116 116),Z2646,Z2646⟩,Z3519⟩,⟨⟨(R u80 Z759 80),Z5457,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u68 Z1857 68),(R Z7029 u70 70),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2874,Z3783⟩,⟨⟨Z1102,(R Z6030 u70 70),Z1102,Z1102⟩,⟨Z2032,(R (R (R Z7234 u52 52) u74 74) u116 116),Z2032,Z2032⟩,(R u121 (R u91 Z3038 91) 121),Z4212⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6436 u52 52) u85 85) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2392,(R (R Z7542 u52 52) u116 116),Z2392,Z2392⟩,Z3279,Z4456⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4692,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1597 91),(R Z6947 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2768,(R (R (R Z7783 u52 52) u110 110) u116 116),Z2768,Z2768⟩,Z3589⟩,⟨⟨Z901,Z5495,Z901,Z901⟩,⟨(R u101 Z1896 101),Z7085,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2908 u116 116),Z3833⟩,⟨⟨Z1173,(R (R (R Z6088 u52 52) u70 70) u116 116),Z1173,Z1173⟩,⟨Z2135,(R (R (R Z7288 u52 52) u74 74) u116 116),Z2135,Z2135⟩,(R u121 Z3137 121),Z4288⟩,⟨⟨(R u91 Z1378 91),Z6540,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2433,(R Z7575 u85 85),Z2433,Z2433⟩,Z3309,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4552,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1402 27),Z6621,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2532 121),(R Z7646 u110 110),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3375⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4959 u76 76),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6976 u70 70) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2805,(R (R Z7843 u52 52) u116 116),Z2805,Z2805⟩,Z3668⟩,⟨⟨(R u91 Z977 91),Z5639,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1934 101),Z7137,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2942 121),Z3885⟩,⟨⟨(R u8 Z1211 8),(R Z6197 u74 74),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2252 108),(R Z7372 u77 77),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3232,Z4360⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4610,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z6884 u70 70) u74 74),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R Z2588 u116 116),(R (R Z7678 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3447⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z5419,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1799,(R Z7007 u70 70),Z1799,Z1799⟩,Z2855,Z3746⟩,⟨⟨(R u68 Z1032 68),Z5839,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1988 101),(R Z7203 u74 74),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2975 121),(R Z4100 u76 76)⟩,⟨⟨(R Z1248 u72 72),Z6370,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),Z7504,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267,Z4416⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1566 27),(R (R (R Z6911 u70 70) u74 74) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2714 37),(R Z7754 u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3525⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5466,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u37 Z1876 37),(R Z7034 u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2887,Z3810⟩,⟨⟨Z1111,(R (R Z6050 u70 70) u85 85),Z1111,Z1111⟩,⟨(R Z2061 u72 72),(R (R (R Z7253 u52 52) u74 74) u116 116),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R (R Z3073 u44 44) u52 52),Z4238⟩,⟨⟨(R Z1330 u30 30),Z6460,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2406,(R (R (R Z7553 u52 52) u110 110) u116 116),Z2406,Z2406⟩,Z3283,Z4468⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4708,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z6953 u70 70) u110 110),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2777,(R (R Z7792 u52 52) u116 116),Z2777,Z2777⟩,Z3615⟩,⟨⟨Z922,Z5503,Z922,Z922⟩,⟨(R u101 Z1901 101),(R Z7095 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2917 57),Z3859⟩,⟨⟨Z1183,(R Z6120 u85 85),Z1183,Z1183⟩,⟨(R u108 Z2157 108),(R Z7312 u77 77),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3144 121),Z4304⟩,⟨⟨(R u91 Z1382 91),Z6562,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2443,(R Z7594 u85 85),Z2443,Z2443⟩,Z3313,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1424 91),(R Z6653 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2560,Z7650,Z2560,Z2560⟩,Z3384⟩,⟨⟨Z512,(R Z5053 u76 76),Z512,Z512⟩,⟨Z1712,(R Z6993 u70 70),Z1712,Z1712⟩,Z2815,Z3691⟩,⟨⟨Z989,Z5737,Z989,Z989⟩,⟨(R u37 Z1960 37),Z7147,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57),(R Z4062 u76 76)⟩,⟨⟨Z1219,(R (R Z6241 u77 77) u85 85),Z1219,Z1219⟩,⟨(R u108 Z2260 108),(R (R (R Z7388 u52 52) u77 77) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3241,Z4372⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4624,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R Z6892 u70 70),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2592,(R (R Z7684 u52 52) u116 116),Z2592,Z2592⟩,Z3488⟩,⟨⟨Z644,Z5427,Z644,Z644⟩,⟨Z1817,(R Z7013 u70 70),Z1817,Z1817⟩,Z2859,Z3756⟩,⟨⟨Z1065,Z5851,Z1065,Z1065⟩,⟨(R u101 Z1998 101),(R Z7212 u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121),(R Z4110 u76 76)⟩,⟨⟨(R Z1253 u72 72),Z6390,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2341,Z7509,Z2341,Z2341⟩,Z3271,Z4428⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z4668,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨(R u91 Z1580 91),(R (R Z6918 u70 70) u77 77),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),(R (R Z7763 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩,⟨⟨(R u1 Z836 1),Z5472,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1888 37),(R (R Z7047 u74 74) u110 110),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2894,Z3817⟩,⟨⟨(R u94 Z1136 94),(R Z6064 u70 70),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2086,(R (R Z7266 u74 74) u110 110),Z2086,Z2086⟩,(R u108 Z3097 108),Z4248⟩,⟨⟨(R Z1357 u74 74),(R Z6472 u110 110),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2416,(R (R Z7561 u52 52) u116 116),Z2416,Z2416⟩,Z3295,Z4480⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4716,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u80 Z1640 80),(R (R Z6959 u70 70) u85 85),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2790,(R Z7806 u110 110),Z2790,Z2790⟩,Z3632⟩,⟨⟨Z932,Z5508,Z932,Z932⟩,⟨Z1905,Z7108,Z1905,Z1905⟩,(R u121 Z2930 121),Z3863⟩,⟨⟨(R Z1195 u85 85),Z6138,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2193 u44 44),(R Z7318 u77 77),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3180 u30 30),Z4320⟩,⟨⟨(R u91 Z1388 91),(R (R Z6586 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2466 108),(R Z7607 u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3317,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4584,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1446 u76 76),(R (R Z6674 u52 52) u116 116),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R Z2565 u52 52),(R (R Z7656 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3432⟩,⟨⟨(R u91 Z550 91),Z5216,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1737,(R Z6998 u70 70),Z1737,Z1737⟩,Z2830,Z3708⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5749,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 Z1970 37),Z7151,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57),(R Z4072 u76 76)⟩,⟨⟨Z1231,(R Z6264 u77 77),Z1231,Z1231⟩,⟨(R u108 (R Z2271 u76 76) 108),(R Z7491 u85 85),(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,Z3258,Z4388⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4638,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1548 94),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2641 u116 116),(R (R Z7737 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3508⟩,⟨⟨(R Z749 u16 16),Z5436,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u68 Z1848 68),(R (R (R (R Z7023 u52 52) u70 70) u110 110) u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2867,Z3762⟩,⟨⟨Z1096,Z5870,Z1096,Z1096⟩,⟨Z2011,(R (R Z7224 u74 74) u85 85),Z2011,Z2011⟩,(R u57 (R u27 Z3012 27) 57),(R Z4120 u76 76)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6420 u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u14 14),Z7528,(R Z2354 u14 14),(R Z2354 u14 14)⟩,Z3275,Z4444⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),Z4680,(R (R (R u68 Z193 68) u72 72) u76 76),(R (R (R u68 Z193 68) u72 72) u76 76)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z6928 u52 52) u70 70) u77 77) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2760,Z7771,Z2760,Z2760⟩,Z3572⟩,⟨⟨Z883,Z5490,Z883,Z883⟩,⟨(R u101 Z1892 101),(R Z7060 u77 77),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2901,Z3824⟩,⟨⟨Z1151,(R Z6072 u70 70),Z1151,Z1151⟩,⟨(R u121 Z2109 121),(R Z7271 u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3112 57),Z4264⟩,⟨⟨(R u27 Z1368 27),(R (R Z6478 u52 52) u116 116),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2429,(R Z7569 u85 85),Z2429,Z2429⟩,Z3300,Z4496⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4720,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u94 (R u80 Z1646 80) 94),(R (R (R Z6965 u70 70) u85 85) u110 110),(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨Z2796,(R (R Z7812 u52 52) u116 116),Z2796,Z2796⟩,Z3639⟩,⟨⟨(R u27 Z941 27),Z5541,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1909 37),Z7113,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u121 Z2934 121),Z3873⟩,⟨⟨Z1199,(R (R Z6153 u52 52) u116 116),Z1199,Z1199⟩,⟨(R u108 Z2198 108),(R Z7333 u77 77),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u94 Z3197 94),Z4336⟩,⟨⟨(R u91 Z1393 91),(R Z6608 u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u80 Z2471 80),(R (R (R (R Z7619 u52 52) u85 85) u110 110) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3327,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1399 27),(R (R Z6615 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3341⟩,⟨⟨(R u1 Z415 1),Z4732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,(R Z6972 u70 70),Z1659,Z1659⟩,⟨Z2802,(R (R (R Z7837 u52 52) u110 110) u116 116),Z2802,Z2802⟩,Z3663⟩,⟨⟨(R u91 Z970 91),Z5582,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1914 37),(R Z7131 u110 110),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2939 121),Z3881⟩,⟨⟨Z1206,(R Z6185 u74 74),Z1206,Z1206⟩,⟨Z2222,(R Z7354 u77 77),Z2222,Z2222⟩,Z3214,Z4352⟩⟩,⟨⟨⟨Z35,Z4604,Z35,Z35⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z6696 u52 52) u116 116),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2585,Z7665,Z2585,Z2585⟩,Z3441⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5321,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1765,(R Z7004 u70 70),Z1765,Z1765⟩,Z2850,Z3722⟩,⟨⟨Z1026,Z5785,Z1026,Z1026⟩,⟨(R u101 Z1985 101),(R (R Z7168 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2956 57),(R Z4088 u76 76)⟩,⟨⟨Z1240,(R Z6285 u77 77),Z1240,Z1240⟩,⟨(R u37 Z2278 37),(R Z7499 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3264,Z4408⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4652,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1560 27),(R (R Z6905 u70 70) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),Z7745,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3521⟩,⟨⟨(R u80 Z760 80),Z5458,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R (R Z7031 u52 52) u70 70) u116 116),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,Z2875,Z3784⟩,⟨⟨Z1105,(R Z6032 u70 70),Z1105,Z1105⟩,⟨Z2054,(R Z7249 u74 74),Z2054,Z2054⟩,(R u121 (R u91 Z3040 91) 121),Z4222⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6438 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2401,Z7543,Z2401,Z2401⟩,Z3280,Z4458⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4696,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1598 91),(R Z6949 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,(R (R Z7787 u52 52) u116 116),Z2771,Z2771⟩,Z3593⟩,⟨⟨Z906,Z5496,Z906,Z906⟩,⟨(R u101 Z1897 101),Z7087,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2910 u116 116),Z3835⟩,⟨⟨Z1180,(R Z6090 u70 70),Z1180,Z1180⟩,⟨(R Z2140 u44 44),(R Z7290 u74 74),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3138 121),Z4292⟩,⟨⟨(R u91 Z1379 91),(R (R Z6554 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2435,(R Z7589 u85 85),Z2435,Z2435⟩,Z3310,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4556,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1403 27),Z6622,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2537,Z7647,Z2537,Z2537⟩,Z3376⟩,⟨⟨Z475,(R Z4960 u76 76),Z475,Z475⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6978 u52 52) u70 70) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2806,(R (R Z7849 u52 52) u116 116),Z2806,Z2806⟩,Z3670⟩,⟨⟨(R u91 Z979 91),Z5713,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1937 101),Z7140,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2943 121),(R Z4054 u76 76)⟩,⟨⟨(R u8 Z1215 8),(R Z6202 u74 74),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2254 108),(R (R (R Z7373 u52 52) u77 77) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3233,Z4364⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4612,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u78 Z1538 78) 94),(R (R Z6885 u70 70) u77 77),(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨(R Z2589 u116 116),Z7680,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3449⟩,⟨⟨(R Z639 u14 14),Z5420,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1812,(R (R Z7010 u70 70) u110 110),Z1812,Z1812⟩,Z2856,Z3749⟩,⟨⟨(R Z1037 u116 116),Z5847,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1995 101),(R Z7205 u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121),(R Z4104 u76 76)⟩,⟨⟨(R Z1250 u72 72),Z6372,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2313 101),(R Z7506 u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3268,Z4419⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4660,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6913 u52 52) u70 70) u74 74) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2716 37),(R (R (R Z7755 u52 52) u110 110) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3539⟩,⟨⟨(R u80 Z813 80),Z5467,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u37 Z1878 37),(R Z7041 u74 74),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2888,Z3813⟩,⟨⟨Z1114,(R Z6054 u70 70),Z1114,Z1114⟩,⟨(R Z2062 u72 72),(R Z7257 u74 74),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R Z3074 u52 52),Z4240⟩,⟨⟨Z1331,Z6462,Z1331,Z1331⟩,⟨Z2407,(R Z7554 u110 110),Z2407,Z2407⟩,Z3284,Z4470⟩⟩,⟨⟨⟨Z326,Z4710,Z326,Z326⟩,⟨(R (R Z1629 u16 16) u30 30),(R (R (R Z6955 u52 52) u70 70) u116 116),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨Z2778,(R Z7803 u110 110),Z2778,Z2778⟩,Z3616⟩,⟨⟨Z924,Z5504,Z924,Z924⟩,⟨(R u101 Z1902 101),(R Z7097 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2918 57),Z3860⟩,⟨⟨Z1184,Z6122,Z1184,Z1184⟩,⟨(R (R Z2168 u74 74) u110 110),(R (R Z7314 u77 77) u110 110),(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,Z3155,Z4308⟩,⟨⟨(R u91 Z1383 91),Z6570,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2449,(R Z7595 u85 85),Z2449,Z2449⟩,Z3314,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4576,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z6657 u52 52) u110 110) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2561,Z7652,Z2561,Z2561⟩,Z3390⟩,⟨⟨(R u27 Z518 27),Z5212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1726,(R (R Z6995 u70 70) u110 110),Z1726,Z1726⟩,Z2824,Z3694⟩,⟨⟨(R Z1010 u4 4),Z5739,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1961 37),(R (R Z7148 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2948 57),(R Z4064 u76 76)⟩,⟨⟨(R u8 Z1220 8),(R Z6246 u77 77),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2261 108),(R (R (R Z7392 u52 52) u77 77) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3246,Z4376⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4628,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R Z6893 u70 70),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨(R Z2593 u116 116),Z7685,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3491⟩,⟨⟨Z724,Z5428,Z724,Z724⟩,⟨Z1818,(R Z7014 u70 70),Z1818,Z1818⟩,Z2861,Z3757⟩,⟨⟨Z1067,Z5857,Z1067,Z1067⟩,⟨(R u101 Z1999 101),(R (R Z7217 u74 74) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121),(R Z4112 u76 76)⟩,⟨⟨Z1254,(R Z6402 u85 85),Z1254,Z1254⟩,⟨Z2350,Z7523,Z2350,Z2350⟩,Z3272,Z4436⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4670,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u91 Z1584 91),(R (R (R Z6919 u70 70) u77 77) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),(R (R Z7764 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3568⟩,⟨⟨(R u1 Z842 1),Z5474,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1889 101),(R (R (R Z7049 u52 52) u74 74) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2895,Z3820⟩,⟨⟨(R u94 Z1139 94),(R Z6065 u70 70),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2093 121),(R Z7267 u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3100 u116 116),Z4250⟩,⟨⟨(R u27 Z1363 27),Z6474,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2418,(R (R Z7562 u52 52) u116 116),Z2418,Z2418⟩,Z3296,Z4486⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4717,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u80 Z1642 80),(R (R Z6961 u70 70) u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2792,(R (R Z7808 u52 52) u116 116),Z2792,Z2792⟩,Z3633⟩,⟨⟨Z933,Z5536,Z933,Z933⟩,⟨(R u37 Z1906 37),Z7109,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u121 Z2931 121),Z3864⟩,⟨⟨(R Z1196 u85 85),Z6140,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2194 u44 44),(R (R (R (R Z7328 u52 52) u77 77) u85 85) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3181 u30 30),Z4324⟩,⟨⟨(R u91 Z1389 91),(R (R Z6588 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2467 108),(R (R (R Z7608 u52 52) u85 85) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3321,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4588,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1461,(R (R Z6676 u52 52) u116 116),Z1461,Z1461⟩,⟨Z2573,(R Z7661 u110 110),Z2573,Z2573⟩,Z3433⟩,⟨⟨(R u91 Z555 91),Z5218,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1760,(R Z6999 u70 70),Z1760,Z1760⟩,Z2831,Z3713⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z5750,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 Z1971 37),(R Z7158 u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57),(R Z4074 u76 76)⟩,⟨⟨Z1232,(R (R Z6269 u77 77) u110 110),Z1232,Z1232⟩,⟨(R u108 (R Z2272 u76 76) 108),(R Z7493 u85 85),(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,Z3259,Z4392⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4640,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1553,(R Z6898 u70 70),Z1553,Z1553⟩,⟨(R Z2642 u116 116),Z7738,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3510⟩,⟨⟨(R u80 Z755 80),Z5437,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u68 Z1851 68),(R (R Z7024 u70 70) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2868,Z3763⟩,⟨⟨Z1098,Z5871,Z1098,Z1098⟩,⟨(R u8 Z2029 8),(R Z7228 u74 74),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u57 (R u27 Z3014 27) 57),Z4196⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6425 u85 85) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2382,(R (R Z7535 u52 52) u116 116),Z2382,Z2382⟩,Z3276,Z4448⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4682,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1591 91),(R (R Z6929 u70 70) u77 77),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2762,(R (R Z7772 u52 52) u116 116),Z2762,Z2762⟩,Z3575⟩,⟨⟨Z894,Z5491,Z894,Z894⟩,⟨(R u101 Z1893 101),(R (R (R Z7064 u52 52) u77 77) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2905,Z3825⟩,⟨⟨Z1152,(R (R (R Z6085 u52 52) u70 70) u116 116),Z1152,Z1152⟩,⟨Z2112,(R (R (R (R Z7279 u52 52) u74 74) u110 110) u116 116),Z2112,Z2112⟩,(R u57 Z3118 57),Z4272⟩,⟨⟨(R u27 Z1371 27),(R (R Z6480 u52 52) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2430,(R Z7570 u85 85),Z2430,Z2430⟩,Z3301,Z4502⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4722,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u94 (R u80 Z1648 80) 94),(R (R Z6966 u70 70) u85 85),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨Z2797,(R (R Z7813 u52 52) u116 116),Z2797,Z2797⟩,Z3641⟩,⟨⟨(R u27 Z945 27),Z5568,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1910 37),(R (R Z7114 u52 52) u116 116),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u121 Z2935 121),Z3874⟩,⟨⟨(R Z1200 u85 85),(R (R Z6154 u52 52) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2200 108),(R Z7334 u77 77),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u94 Z3199 94),Z4340⟩,⟨⟨Z1394,Z6610,Z1394,Z1394⟩,⟨(R u108 Z2478 108),(R (R Z7620 u85 85) u110 110),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3331,Z4538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20194 ok20194)
